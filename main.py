import math
import os
import random
import tempfile
import wave

from direct.showbase.ShowBase import ShowBase
from direct.gui.OnscreenText import OnscreenText
from direct.task import Task

from panda3d.core import (
    AmbientLight,
    CardMaker,
    ClockObject,
    DirectionalLight,
    Filename,
    Fog,
    Geom,
    GeomNode,
    GeomTriangles,
    GeomVertexFormat,
    GeomVertexData,
    GeomVertexWriter,
    GeomLines,
    Material,
    PNMImage,
    PointLight,
    SamplerState,
    Texture,
    TransparencyAttrib,
    Vec3,
    Vec4,
    TextNode,
    WindowProperties
)


class DroneSimulator(ShowBase):
    """Simulador 3D de drone com entregas e sorteio aleatorio de clima e personagem."""

    def __init__(self):
        super().__init__()

        self.disableMouse()
        self.setBackgroundColor(0.46, 0.72, 0.98, 1)

        props = WindowProperties()
        props.setTitle("BetoSoftware - Drone Simulator 3D")
        props.setSize(1280, 720)
        self.win.requestProperties(props)

        self.clock = ClockObject.getGlobalClock()

        self.chao_topo_z = -0.20
        self.raio_gramado = 92.0
        self.raio_drone = 1.35
        self.meia_altura_drone = 0.45

        self.altitude_inicial = 5.0
        self.velocidade = 0.0
        self.velocidade_lateral = 0.0
        self.velocidade_vertical = 0.0
        self.direcao = 0.0
        self.pontuacao = 0.0

        self.pos_entrega = (0.0, 20.0)
        self.entrega_concluida = False

        # 9 combinacoes sincronizadas: (clima, personagem)
        self.estados_sincronizados = [
            ("DIA", "Masculino"),
            ("NOITE", "Masculino"),
            ("CHUVA", "Masculino"),
            ("DIA", "Feminino"),
            ("NOITE", "Feminino"),
            ("CHUVA", "Feminino"),
            ("DIA", "Infantil"),
            ("NOITE", "Infantil"),
            ("CHUVA", "Infantil"),
        ]
        self.indice_estado = 0
        self.perfis_personagem = ["Masculino", "Feminino", "Infantil"]
        self.modos_clima = ["DIA", "NOITE", "CHUVA"]

        self.indice_perfil_atual = 0
        self.tipo_personagem_atual = "Masculino"
        self.pessoa = None
        self.cabeca = None
        self.pacote_entregue = None
        self.caixa_personagem = None
        self._partes_pessoa = {}

        self.indice_clima = 0
        self.clima_atual = "DIA"
        self.gotas_chuva = []
        self.chuva_np = None

        self.caindo = False
        self.aguardando_reinicio = False
        self.tempo_reinicio = 0.0
        self.vel_helices = 2400.0
        self.tempo_anim = 0.0

        self.limite_altura = 35.0
        self.limite_cenario = 145.0
        self._rng = random.Random()

        self.musica_fundo = None
        self.som_quebra = None
        self.som_chuva = None
        self.tex_logo_betosoftware = None
        self.tex_grama = None
        self.tex_fachada = None
        self.mat_fosco = None
        self.mat_plastico = None
        self.mat_metal = None
        self.mat_vidro = None
        self.ambiente = None
        self.sol = None
        self.preenchimento = None
        self.luz_drone = None
        self.luz_drone_np = None
        self.nevoa = None
        self.grupo_entrega = None
        self.marcador_entrega = None
        self.anel_entrega = None
        self.drone = None
        self.pacote_drone = None
        self.painel_esq = None
        self.painel_dir = None
        self.painel_clima = None
        self.painel_rodape = None
        self.titulo = None
        self.clima_texto = None
        self.velocidade_texto = None
        self.altitude_texto = None
        self.pontos_texto = None
        self.entrega_texto = None
        self.alerta_texto = None
        self.controles_texto = None

        self.teclas = {
            "forward": False,
            "backward": False,
            "left": False,
            "right": False,
            "up": False,
            "down": False,
            "strafe_left": False,
            "strafe_right": False
        }

        controles = {
            "w": "forward",
            "s": "backward",
            "a": "left",
            "d": "right",
            "q": "up",
            "e": "down",
            "arrow_left": "strafe_left",
            "arrow_right": "strafe_right",
            "arrow_up": "forward",
            "arrow_down": "backward"
        }

        for tecla, acao in controles.items():
            self.accept(tecla, self.set_key, [acao, True])
            self.accept(tecla + "-up", self.set_key, [acao, False])

        self.accept("escape", self.userExit)
        self.accept("r", self.reiniciar)
        self.accept("t", self.alternar_clima)

        self.helices = []
        self.leds_drone = []
        self.arvores = []
        self.predios = []
        self.ilhas = []
        self.obstaculos = []

        self.configurar_audio()
        self.criar_texturas_procedurais()
        self.configurar_materiais()
        self.configurar_luz_e_nevoa()
        self.criar_cenario()
        self.criar_chuva()
        self.criar_estrutura_entrega()
        self.criar_drone()
        self.criar_hud()
        self.configurar_camera()

        self.render.setAntialias(1)
        self.render.setShaderAuto()

        self.sincronizar_clima_e_personagem(0, sortear_nova_posicao=False)
        self.pos_entrega = (0.0, 20.0)
        self.grupo_entrega.setPos(0.0, 20.0, 0)
        self.apoiar_em_z(self.grupo_entrega, self.chao_topo_z)
        self.atualizar_caixa_personagem()
        self.atualizar_hud_entrega()

        self.taskMgr.add(self.update, "update")

    # ==========================================
    # ÁUDIO PROCEDURAL (MÚSICA, QUEBRA E CHUVA)
    # ==========================================

    @staticmethod
    def _escrever_wav_mono(caminho, amostras, taxa_amostragem=22050):
        with wave.open(caminho, "wb") as wav_file:
            wav_file.setnchannels(1)
            wav_file.setsampwidth(2)
            wav_file.setframerate(taxa_amostragem)
            frames = bytearray()
            for s in amostras:
                val = max(-1.0, min(1.0, s))
                frames.extend(int(val * 32767).to_bytes(2, byteorder="little", signed=True))
            wav_file.writeframes(bytes(frames))

    def configurar_audio(self):
        self.musica_fundo = None
        self.som_quebra = None
        self.som_chuva = None

        try:
            pasta_temp = tempfile.gettempdir()
            caminho_musica = os.path.join(pasta_temp, "betosoftware_drone_musica.wav")
            caminho_quebra = os.path.join(pasta_temp, "betosoftware_drone_quebra.wav")
            caminho_chuva = os.path.join(pasta_temp, "betosoftware_drone_chuva.wav")

            sr = 22050

            duracao_musica = 8.0
            total_musica = int(sr * duracao_musica)
            acordes = [
                (174.61, 220.00, 261.63),
                (130.81, 196.00, 261.63),
                (220.00, 261.63, 329.63),
                (196.00, 246.94, 293.66),
            ]
            amostras_musica = []
            for i in range(total_musica):
                t = i / sr
                compasso = int(t / 2.0) % len(acordes)
                pos_compasso = (t % 2.0) / 2.0
                env = min(1.0, pos_compasso * 6.0) * min(1.0, (1.0 - pos_compasso) * 6.0)
                f1, f2, f3 = acordes[compasso]
                onda = (
                    0.45 * math.sin(2.0 * math.pi * f1 * t)
                    + 0.30 * math.sin(2.0 * math.pi * f2 * t)
                    + 0.25 * math.sin(2.0 * math.pi * f3 * t)
                )
                pulso = 0.14 * math.sin(2.0 * math.pi * 110.0 * t) * max(0.0, 1.0 - ((t % 0.5) * 8.0))
                amostras_musica.append((onda * 0.22 + pulso) * (0.65 + 0.35 * env))

            self._escrever_wav_mono(caminho_musica, amostras_musica, sr)

            duracao_quebra = 0.75
            total_quebra = int(sr * duracao_quebra)
            rng_som = random.Random(777)
            amostras_quebra = []
            ruido_anterior = 0.0

            for i in range(total_quebra):
                t = i / sr
                grave = math.sin(2.0 * math.pi * (95.0 * math.exp(-3.2 * t)) * t) * math.exp(-7.0 * t)
                branco = rng_som.uniform(-1.0, 1.0)
                ruido_anterior = 0.55 * ruido_anterior + 0.45 * branco
                estalo = rng_som.uniform(-1.0, 1.0) if rng_som.random() < (0.045 * math.exp(-2.5 * t)) else 0.0
                env_quebra = math.exp(-3.6 * t)
                sinal = grave * 0.65 + (ruido_anterior * 0.55 + estalo * 0.85) * env_quebra
                amostras_quebra.append(sinal)

            self._escrever_wav_mono(caminho_quebra, amostras_quebra, sr)

            duracao_chuva = 3.0
            total_chuva = int(sr * duracao_chuva)
            rng_chuva = random.Random(909)
            amostras_chuva = []
            filtro_chuva = 0.0
            for _ in range(total_chuva):
                ruido = rng_chuva.uniform(-1.0, 1.0)
                filtro_chuva = 0.72 * filtro_chuva + 0.28 * ruido
                amostras_chuva.append(filtro_chuva * 0.32)

            self._escrever_wav_mono(caminho_chuva, amostras_chuva, sr)

            self.musica_fundo = self.loader.loadSfx(Filename.fromOsSpecific(caminho_musica))
            if self.musica_fundo:
                self.musica_fundo.setLoop(True)
                self.musica_fundo.setVolume(0.22)
                self.musica_fundo.play()

            self.som_quebra = self.loader.loadSfx(Filename.fromOsSpecific(caminho_quebra))
            if self.som_quebra:
                self.som_quebra.setLoop(False)
                self.som_quebra.setVolume(0.85)

            self.som_chuva = self.loader.loadSfx(Filename.fromOsSpecific(caminho_chuva))
            if self.som_chuva:
                self.som_chuva.setLoop(True)
                self.som_chuva.setVolume(0.0)

        except (OSError, wave.Error, RuntimeError):
            self.musica_fundo = None
            self.som_quebra = None
            self.som_chuva = None

    def tocar_som_quebra(self):
        if self.som_quebra:
            self.som_quebra.stop()
            self.som_quebra.play()

    # ==========================================
    # CONTROLES E SINCRONIA CLIMA + PERSONAGEM
    # ==========================================

    def set_key(self, tecla, valor):
        self.teclas[tecla] = valor

    def sincronizar_clima_e_personagem(self, novo_indice, sortear_nova_posicao=False):
        """Aplica simultaneamente o clima e o personagem correspondentes ao indice."""
        total = len(self.estados_sincronizados)
        self.indice_estado = novo_indice % total

        clima, personagem = self.estados_sincronizados[self.indice_estado]
        self.indice_clima = self.modos_clima.index(clima)
        self.indice_perfil_atual = self.perfis_personagem.index(personagem)

        self.aplicar_clima(clima)
        self.construir_personagem_por_tipo(personagem)

        if sortear_nova_posicao:
            self._posicionar_entrega_livre()

        self.atualizar_hud_entrega()

    def _sortear_indice_estado_aleatorio(self):
        total = len(self.estados_sincronizados)
        if total <= 1:
            return 0
        candidatos = [i for i in range(total) if i != self.indice_estado]
        return self._rng.choice(candidatos)

    def alternar_clima(self):
        """Sorteia aleatoriamente uma combinacao sincronizada de clima e personagem."""
        proximo_indice = self._sortear_indice_estado_aleatorio()
        self.sincronizar_clima_e_personagem(proximo_indice, sortear_nova_posicao=False)

    def aplicar_clima(self, clima):
        self.clima_atual = clima

        if clima == "NOITE":
            self.setBackgroundColor(Vec4(0.04, 0.07, 0.16, 1))
            self.ambiente.setColor(Vec4(0.14, 0.18, 0.30, 1))
            self.sol.setColor(Vec4(0.32, 0.46, 0.78, 1))
            self.preenchimento.setColor(Vec4(0.09, 0.13, 0.24, 1))
            if self.luz_drone:
                self.luz_drone.setColor(Vec4(0.45, 0.82, 1.0, 1))
            self.nevoa.setColor(0.04, 0.07, 0.16)
            self.nevoa.setExpDensity(0.0045)
            if self.chuva_np:
                self.chuva_np.hide()
            if self.som_chuva:
                self.som_chuva.stop()
            if self.clima_texto:
                self.clima_texto.setText("CLIMA: NOITE")
                self.clima_texto.setFg((0.55, 0.78, 1.0, 1))

        elif clima == "CHUVA":
            self.setBackgroundColor(Vec4(0.30, 0.38, 0.46, 1))
            self.ambiente.setColor(Vec4(0.30, 0.34, 0.40, 1))
            self.sol.setColor(Vec4(0.58, 0.65, 0.74, 1))
            self.preenchimento.setColor(Vec4(0.20, 0.25, 0.32, 1))
            if self.luz_drone:
                self.luz_drone.setColor(Vec4(0.65, 0.88, 1.0, 1))
            self.nevoa.setColor(0.30, 0.38, 0.46)
            self.nevoa.setExpDensity(0.0085)
            if self.chuva_np:
                self.chuva_np.show()
            if self.som_chuva:
                self.som_chuva.setVolume(0.45)
                if self.som_chuva.status() != self.som_chuva.PLAYING:
                    self.som_chuva.play()
            if self.clima_texto:
                self.clima_texto.setText("CLIMA: CHUVA")
                self.clima_texto.setFg((0.55, 0.92, 1.0, 1))

        else:
            self.setBackgroundColor(Vec4(0.44, 0.72, 0.98, 1))
            self.ambiente.setColor(Vec4(0.48, 0.52, 0.60, 1))
            self.sol.setColor(Vec4(1.0, 0.96, 0.88, 1))
            self.preenchimento.setColor(Vec4(0.28, 0.34, 0.44, 1))
            if self.luz_drone:
                self.luz_drone.setColor(Vec4(0.95, 0.98, 1.0, 1))
            self.nevoa.setColor(0.44, 0.72, 0.98)
            self.nevoa.setExpDensity(0.0036)
            if self.chuva_np:
                self.chuva_np.hide()
            if self.som_chuva:
                self.som_chuva.stop()
            if self.clima_texto:
                self.clima_texto.setText("CLIMA: DIA")
                self.clima_texto.setFg((1.0, 0.92, 0.35, 1))

    # ==========================================
    # TEXTURAS PROCEDURAIS, LOGO E MATERIAIS
    # ==========================================

    def _carregar_logo_betosoftware(self):
        candidatos = [
            "icon.png",
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "icon.png")
        ]
        for caminho in candidatos:
            if os.path.exists(caminho):
                tex = self.loader.loadTexture(Filename.fromOsSpecific(caminho))
                if tex:
                    tex.setWrapU(SamplerState.WM_clamp)
                    tex.setWrapV(SamplerState.WM_clamp)
                    tex.setMinfilter(SamplerState.FT_linear_mipmap_linear)
                    tex.setMagfilter(SamplerState.FT_linear)
                    return tex

        img = PNMImage(128, 128)
        img.fill(0.04, 0.24, 0.58)
        tex = Texture("tex_logo_fallback")
        tex.load(img)
        return tex

    def criar_texturas_procedurais(self):
        self.tex_logo_betosoftware = self._carregar_logo_betosoftware()

        size = 256
        img_grama = PNMImage(size, size)
        rng = random.Random(101)
        for y in range(size):
            for x in range(size):
                onda = 0.025 * math.sin(x * 0.12) * math.cos(y * 0.12)
                ruido = rng.uniform(-0.03, 0.03)
                r = max(0.0, min(1.0, 0.15 + onda + ruido))
                g = max(0.0, min(1.0, 0.49 + onda * 1.3 + ruido * 1.2))
                b = max(0.0, min(1.0, 0.16 + ruido * 0.7))
                img_grama.setXel(x, y, r, g, b)

        self.tex_grama = Texture("tex_grama")
        self.tex_grama.load(img_grama)
        self.tex_grama.setWrapU(SamplerState.WM_repeat)
        self.tex_grama.setWrapV(SamplerState.WM_repeat)
        self.tex_grama.setMinfilter(SamplerState.FT_linear_mipmap_linear)
        self.tex_grama.setMagfilter(SamplerState.FT_linear)
        self.tex_grama.setAnisotropicDegree(4)

        img_fachada = PNMImage(size, size)
        for y in range(size):
            for x in range(size):
                r, g, b = 0.76, 0.80, 0.86
                cel_x = x % 64
                cel_y = y % 64
                if cel_x < 4 or cel_y < 4:
                    r, g, b = 0.58, 0.63, 0.70
                elif 12 <= cel_x <= 52 and 14 <= cel_y <= 50:
                    reflexo = 0.14 if abs((cel_x - 32) - (cel_y - 32)) < 9 else 0.0
                    r = min(1.0, 0.16 + reflexo)
                    g = min(1.0, 0.36 + reflexo)
                    b = min(1.0, 0.58 + reflexo)
                img_fachada.setXel(x, y, r, g, b)

        self.tex_fachada = Texture("tex_fachada")
        self.tex_fachada.load(img_fachada)
        self.tex_fachada.setWrapU(SamplerState.WM_repeat)
        self.tex_fachada.setWrapV(SamplerState.WM_repeat)
        self.tex_fachada.setMinfilter(SamplerState.FT_linear_mipmap_linear)
        self.tex_fachada.setMagfilter(SamplerState.FT_linear)
        self.tex_fachada.setAnisotropicDegree(4)

    def configurar_materiais(self):
        self.mat_fosco = Material()
        self.mat_fosco.setShininess(12)
        self.mat_fosco.setSpecular(Vec4(0.10, 0.10, 0.12, 1))

        self.mat_plastico = Material()
        self.mat_plastico.setShininess(88)
        self.mat_plastico.setSpecular(Vec4(0.80, 0.84, 0.90, 1))

        self.mat_metal = Material()
        self.mat_metal.setShininess(115)
        self.mat_metal.setSpecular(Vec4(0.95, 0.96, 1.0, 1))

        self.mat_vidro = Material()
        self.mat_vidro.setShininess(140)
        self.mat_vidro.setSpecular(Vec4(1.0, 1.0, 1.0, 1))

    @staticmethod
    def _criar_anel_geom(nome, raio_interno, raio_externo, segmentos=64, cor=(1.0, 0.75, 0.1, 0.7)):
        vdata = GeomVertexData(nome, GeomVertexFormat.getV3n3c4(), Geom.UHStatic)
        vw = GeomVertexWriter(vdata, "vertex")
        nw = GeomVertexWriter(vdata, "normal")
        cw = GeomVertexWriter(vdata, "color")

        for i in range(segmentos + 1):
            ang = (2.0 * math.pi * i) / segmentos
            ca = math.cos(ang)
            sa = math.sin(ang)

            vw.addData3(ca * raio_interno, sa * raio_interno, 0.0)
            nw.addData3(0.0, 0.0, 1.0)
            cw.addData4(*cor)

            vw.addData3(ca * raio_externo, sa * raio_externo, 0.0)
            nw.addData3(0.0, 0.0, 1.0)
            cw.addData4(*cor)

        tris = GeomTriangles(Geom.UHStatic)
        for i in range(segmentos):
            base = i * 2
            tris.addVertices(base, base + 1, base + 2)
            tris.addVertices(base + 1, base + 3, base + 2)
        tris.closePrimitive()

        geom = Geom(vdata)
        geom.addPrimitive(tris)
        node = GeomNode(nome)
        node.addGeom(geom)
        return node

    def anel(self, parent, nome, raio_interno, raio_externo, posicao, cor, alpha=0.75, segmentos=64):
        cor_rgba = (cor[0], cor[1], cor[2], alpha)
        gnode = self._criar_anel_geom(nome, raio_interno, raio_externo, segmentos=segmentos, cor=cor_rgba)
        np = parent.attachNewNode(gnode)
        np.setPos(*posicao)
        np.setTwoSided(True)
        np.setTransparency(TransparencyAttrib.MAlpha)
        np.setMaterial(self.mat_plastico, 1)
        return np

    def caixa(self, parent, nome, escala, posicao, cor, material=None, alpha=1.0, textura=None):
        obj = self.loader.loadModel("models/box")
        obj.setName(nome)
        obj.reparentTo(parent)
        obj.setScale(*escala)
        obj.setPos(*posicao)
        obj.setColor(cor[0], cor[1], cor[2], alpha)
        obj.setTwoSided(True)

        if textura:
            obj.setTexture(textura, 1)
        else:
            obj.setTextureOff(1)

        if alpha < 1.0:
            obj.setTransparency(TransparencyAttrib.MAlpha)

        obj.setMaterial(material if material else self.mat_fosco, 1)
        return obj

    def esfera(self, parent, nome, escala, posicao, cor, material=None, alpha=1.0):
        obj = self.loader.loadModel("models/misc/sphere")
        obj.setName(nome)
        obj.reparentTo(parent)
        obj.setScale(*escala)
        obj.setPos(*posicao)
        obj.setColor(cor[0], cor[1], cor[2], alpha)
        obj.setTextureOff(1)
        obj.setTwoSided(True)

        if alpha < 1.0:
            obj.setTransparency(TransparencyAttrib.MAlpha)

        obj.setMaterial(material if material else self.mat_fosco, 1)
        return obj

    @staticmethod
    def apoiar_em_z(node, z_alvo):
        p_min, _ = node.getTightBounds()
        node.setZ(node.getZ() + (z_alvo - p_min.z))

    def registrar_obstaculo_node(self, node, tipo, margem_xy=0.0):
        p_min, p_max = node.getTightBounds()
        self.obstaculos.append({
            "tipo": tipo,
            "min_x": float(p_min.x) - margem_xy,
            "max_x": float(p_max.x) + margem_xy,
            "min_y": float(p_min.y) - margem_xy,
            "max_y": float(p_max.y) + margem_xy,
            "min_z": float(p_min.z),
            "max_z": float(p_max.z)
        })

    def esta_no_gramado(self, x, y, margem=0.0):
        return math.hypot(x, y) <= (self.raio_gramado - margem)

    # ==========================================
    # ILUMINAÇÃO, SOMBRAS E NÉVOA
    # ==========================================

    def configurar_luz_e_nevoa(self):
        self.ambiente = AmbientLight("ambiente")
        self.ambiente.setColor(Vec4(0.48, 0.52, 0.60, 1))
        self.render.setLight(self.render.attachNewNode(self.ambiente))

        self.sol = DirectionalLight("sol")
        self.sol.setColor(Vec4(1.0, 0.96, 0.88, 1))
        self.sol.setShadowCaster(True, 2048, 2048)

        lens = self.sol.getLens()
        lens.setFilmSize(220, 220)
        lens.setNearFar(10, 280)

        sol_np = self.render.attachNewNode(self.sol)
        sol_np.setPos(55, -45, 82)
        sol_np.lookAt(0, 0, 0)
        self.render.setLight(sol_np)

        self.preenchimento = DirectionalLight("preenchimento")
        self.preenchimento.setColor(Vec4(0.28, 0.34, 0.44, 1))
        preenchimento_np = self.render.attachNewNode(self.preenchimento)
        preenchimento_np.setPos(-45, 45, 35)
        preenchimento_np.lookAt(0, 0, 0)
        self.render.setLight(preenchimento_np)

        self.luz_drone = PointLight("luz_drone")
        self.luz_drone.setColor(Vec4(0.95, 0.98, 1.0, 1))
        self.luz_drone.setAttenuation(Vec3(1.0, 0.04, 0.004))
        self.luz_drone_np = self.render.attachNewNode(self.luz_drone)
        self.luz_drone_np.setPos(0, -12, 7.5)
        self.render.setLight(self.luz_drone_np)

        self.nevoa = Fog("nevoa_cenario")
        self.nevoa.setColor(0.44, 0.72, 0.98)
        self.nevoa.setExpDensity(0.0036)
        self.render.setFog(self.nevoa)

    # ==========================================
    # CHUVA
    # ==========================================

    def criar_chuva(self):
        self.chuva_np = self.render.attachNewNode("Chuva_Grupo")
        self.chuva_np.setLightOff(1)
        self.chuva_np.setFogOff(1)
        self.chuva_np.setTransparency(TransparencyAttrib.MAlpha)
        self.gotas_chuva = []

        rng = random.Random(505)
        for i in range(160):
            vdata = GeomVertexData(f"gota_{i}", GeomVertexFormat.getV3c4(), Geom.UHStatic)
            vw = GeomVertexWriter(vdata, "vertex")
            cw = GeomVertexWriter(vdata, "color")

            vw.addData3(0.0, 0.0, 0.0)
            vw.addData3(-0.09, 0.0, -0.95)
            cw.addData4(0.78, 0.90, 1.0, 0.60)
            cw.addData4(0.78, 0.90, 1.0, 0.20)

            linhas = GeomLines(Geom.UHStatic)
            linhas.addVertices(0, 1)
            linhas.closePrimitive()

            geom = Geom(vdata)
            geom.addPrimitive(linhas)
            node = GeomNode(f"GotaNode_{i}")
            node.addGeom(geom)
            gota_np = self.chuva_np.attachNewNode(node)

            ox = rng.uniform(-22.0, 22.0)
            oy = rng.uniform(-22.0, 22.0)
            oz = rng.uniform(0.0, 18.0)
            vel = rng.uniform(22.0, 32.0)

            gota_np.setPos(ox, oy, oz)
            self.gotas_chuva.append({
                "node": gota_np,
                "ox": ox,
                "oy": oy,
                "oz": oz,
                "vel": vel
            })

        self.chuva_np.hide()

    def atualizar_chuva(self, dt, x_drone, y_drone, z_drone):
        if self.clima_atual != "CHUVA" or not self.chuva_np:
            return

        base_z = max(self.chao_topo_z, z_drone - 3.0)
        for g in self.gotas_chuva:
            g["oz"] -= g["vel"] * dt
            g["ox"] -= 2.2 * dt
            if g["oz"] < -4.0:
                g["oz"] = 14.0
                g["ox"] = self._rng.uniform(-22.0, 22.0)
                g["oy"] = self._rng.uniform(-22.0, 22.0)

            g["node"].setPos(x_drone + g["ox"], y_drone + g["oy"], base_z + g["oz"])

    # ==========================================
    # CENÁRIO
    # ==========================================

    def criar_coqueiro(self, parent, nome, pos, altura_tronco, inclinacao_h, inclinacao_p):
        coqueiro = parent.attachNewNode(nome)
        coqueiro.setPos(*pos)

        cor_tronco = (0.44, 0.28, 0.14, 1)
        cor_folha = (0.12, 0.54, 0.16, 1)
        cor_folha_clara = (0.20, 0.64, 0.20, 1)

        tronco_grupo = coqueiro.attachNewNode("Tronco_Grupo")
        tronco_grupo.setH(inclinacao_h)
        tronco_grupo.setP(inclinacao_p)

        segmentos = 4
        alt_seg = altura_tronco / segmentos
        for s in range(segmentos):
            raio_seg = max(0.11, 0.21 - s * 0.025)
            z_seg = (s + 0.5) * alt_seg
            y_curva = s * 0.08
            self.esfera(
                tronco_grupo,
                f"Tronco_Seg_{s}",
                (raio_seg, raio_seg, alt_seg * 0.62),
                (0, y_curva, z_seg),
                cor_tronco,
                self.mat_fosco
            )

        topo = tronco_grupo.attachNewNode("Topo_Coqueiro")
        topo.setPos(0, (segmentos - 1) * 0.08, altura_tronco)

        self.esfera(
            topo,
            "Copa_Central",
            (0.62, 0.62, 0.34),
            (0, 0, 0.12),
            cor_folha_clara,
            self.mat_fosco
        )

        for idx in range(6):
            angulo_folha = idx * 60.0
            folha_pivot = topo.attachNewNode(f"Folha_Pivot_{idx}")
            folha_pivot.setH(angulo_folha)
            folha_pivot.setP(-24.0)
            self.caixa(
                folha_pivot,
                f"Folha_{idx}",
                (0.24, 1.05, 0.045),
                (0, 0.95, 0.08),
                cor_folha if idx % 2 == 0 else cor_folha_clara,
                self.mat_fosco
            )

        return coqueiro

    def criar_ilha_coqueiros(self, idx, x, y, raio_ilha, rng):
        ilha = self.render.attachNewNode(f"Ilha_{idx}")

        self.esfera(
            ilha,
            "Base_Areia",
            (raio_ilha, raio_ilha * 0.88, 0.42),
            (0, 0, 0.0),
            (0.93, 0.82, 0.52, 1),
            self.mat_fosco
        )
        self.esfera(
            ilha,
            "Topo_Areia_Ilha",
            (raio_ilha * 0.72, raio_ilha * 0.64, 0.26),
            (0, 0, 0.24),
            (0.24, 0.62, 0.22, 1),
            self.mat_fosco
        )

        qtd_coqueiros = rng.choice([2, 3])
        for c in range(qtd_coqueiros):
            ang = (2.0 * math.pi * c / qtd_coqueiros) + rng.uniform(-0.35, 0.35)
            dist = raio_ilha * rng.uniform(0.12, 0.36)
            self.criar_coqueiro(
                ilha,
                f"Coqueiro_{idx}_{c}",
                (math.cos(ang) * dist, math.sin(ang) * dist, 0.35),
                altura_tronco=rng.uniform(3.4, 5.4),
                inclinacao_h=rng.uniform(0, 360),
                inclinacao_p=rng.uniform(5.0, 14.0)
            )

        ilha.setPos(x, y, 0)
        self.apoiar_em_z(ilha, self.chao_topo_z)
        self.registrar_obstaculo_node(ilha, tipo="arvore", margem_xy=-0.35)
        self.ilhas.append(ilha)
        return ilha

    def adicionar_logo_topo_predio(self, bloco_predio, largura, profundidade, altura_total):
        lado_placa = float(min(largura, profundidade)) * 0.62
        altura_placa = lado_placa * 0.85

        self.caixa(
            bloco_predio,
            "Suporte_Logo_Topo",
            (lado_placa * 0.54, 0.08, altura_placa * 0.52),
            (0, 0, altura_total + altura_placa * 0.50),
            (0.12, 0.16, 0.24, 1),
            self.mat_metal
        )

        cm = CardMaker("Logo_BetoSoftware_Topo")
        hw = lado_placa * 0.5
        hh = altura_placa * 0.5
        cm.setFrame(-hw, hw, -hh, hh)

        placa_np = bloco_predio.attachNewNode(cm.generate())
        placa_np.setPos(0, -0.09, altura_total + altura_placa * 0.52)
        placa_np.setTexture(self.tex_logo_betosoftware, 1)
        placa_np.setTwoSided(True)
        placa_np.setTransparency(TransparencyAttrib.MAlpha)

        placa_verso = bloco_predio.attachNewNode(cm.generate())
        placa_verso.setName("Logo_BetoSoftware_Topo_Verso")
        placa_verso.setPos(0, 0.09, altura_total + altura_placa * 0.52)
        placa_verso.setH(180)
        placa_verso.setTexture(self.tex_logo_betosoftware, 1)
        placa_verso.setTwoSided(True)
        placa_verso.setTransparency(TransparencyAttrib.MAlpha)

    def criar_cenario(self):
        rng = random.Random(42)

        self.esfera(
            self.render,
            "Gramado_Verde",
            (self.raio_gramado, self.raio_gramado, 0.25),
            (0, 0, self.chao_topo_z - 0.25),
            (1.0, 1.0, 1.0, 1),
            self.mat_fosco
        )
        gramado = self.render.find("Gramado_Verde")
        gramado.setTexture(self.tex_grama, 1)

        self.anel(
            self.render,
            "Borda_Gramado",
            self.raio_gramado - 1.2,
            self.raio_gramado + 0.4,
            (0, 0, self.chao_topo_z + 0.03),
            (0.82, 0.74, 0.52),
            alpha=0.55,
            segmentos=72
        )

        heliponto = self.render.attachNewNode("Heliponto")
        for nome, esc, pos, cor, mat in [
            ("Heliponto_Base", (7.6, 7.6, 0.14), (0, 0, 0.14), (0.14, 0.16, 0.20, 1), self.mat_fosco),
            ("Heliponto_Borda", (6.8, 6.8, 0.02), (0, 0, 0.30), (0.98, 0.76, 0.08, 1), self.mat_plastico),
            ("Heliponto_Centro", (6.2, 6.2, 0.025), (0, 0, 0.325), (0.18, 0.21, 0.26, 1), self.mat_fosco),
            ("H_Esq", (0.45, 2.4, 0.03), (-0.9, 0, 0.38), (1, 1, 1, 1), self.mat_plastico),
            ("H_Dir", (0.45, 2.4, 0.03), (0.9, 0, 0.38), (1, 1, 1, 1), self.mat_plastico),
            ("H_Meio", (1.4, 0.45, 0.03), (0, 0, 0.38), (1, 1, 1, 1), self.mat_plastico),
        ]:
            self.caixa(heliponto, nome, esc, pos, cor, mat)

        self.anel(
            heliponto,
            "Heliponto_Anel_Externo",
            3.35,
            3.55,
            (0, 0, 0.345),
            (1.0, 0.80, 0.12),
            alpha=0.90,
            segmentos=64
        )

        heliponto.setPos(0, 0, 0)
        self.apoiar_em_z(heliponto, self.chao_topo_z)

        paleta_predios = [
            (0.92, 0.94, 0.98, 1),
            (0.84, 0.90, 0.96, 1),
            (0.96, 0.88, 0.78, 1),
            (0.86, 0.94, 0.92, 1)
        ]

        for i in range(22):
            while True:
                x = rng.choice([-1, 1]) * rng.uniform(16, 78)
                y = rng.uniform(-75, 80)
                if self.esta_no_gramado(x, y, margem=8.0):
                    break

            largura = rng.uniform(3.8, 6.5)
            profundidade = rng.uniform(3.8, 6.5)
            meia_altura = rng.uniform(5, 16)
            altura_total = meia_altura * 2

            bloco = self.render.attachNewNode(f"Predio_{i}")
            self.caixa(
                bloco,
                "Estrutura",
                (largura, profundidade, meia_altura),
                (0, 0, meia_altura),
                rng.choice(paleta_predios),
                self.mat_plastico,
                textura=self.tex_fachada
            )
            self.caixa(
                bloco,
                "Cobertura",
                (largura + 0.14, profundidade + 0.14, 0.22),
                (0, 0, altura_total - 0.12),
                (0.22, 0.25, 0.30, 1),
                self.mat_plastico
            )
            self.adicionar_logo_topo_predio(bloco, largura, profundidade, altura_total)

            bloco.setPos(x, y, 0)
            self.apoiar_em_z(bloco, self.chao_topo_z)
            self.registrar_obstaculo_node(bloco, tipo="predio", margem_xy=0.1)
            self.predios.append(bloco)

        for _ in range(45):
            while True:
                x = rng.choice([-1, 1]) * rng.uniform(12, 85)
                y = rng.uniform(-85, 85)
                if self.esta_no_gramado(x, y, margem=5.0):
                    break

            escala_copa = rng.uniform(1.35, 2.1)
            meia_altura_tronco = rng.uniform(1.6, 2.4)
            topo_tronco_local = meia_altura_tronco * 2

            arvore = self.render.attachNewNode("Arvore")
            self.caixa(
                arvore,
                "Tronco",
                (0.32, 0.32, meia_altura_tronco),
                (0, 0, meia_altura_tronco),
                (0.36, 0.20, 0.09, 1),
                self.mat_fosco
            )

            cor_copa = rng.choice([
                (0.10, 0.44, 0.14, 1),
                (0.14, 0.52, 0.16, 1),
                (0.08, 0.36, 0.12, 1)
            ])

            altura_copa_z = escala_copa * 1.15
            self.esfera(
                arvore,
                "Copa_Base",
                (escala_copa, escala_copa, altura_copa_z),
                (0, 0, topo_tronco_local + altura_copa_z * 0.72),
                cor_copa,
                self.mat_fosco
            )
            self.esfera(
                arvore,
                "Copa_Topo",
                (escala_copa * 0.72, escala_copa * 0.72, altura_copa_z * 0.78),
                (0.15, -0.1, topo_tronco_local + altura_copa_z * 1.25),
                cor_copa,
                self.mat_fosco
            )

            arvore.setPos(x, y, 0)
            self.apoiar_em_z(arvore, self.chao_topo_z)
            self.registrar_obstaculo_node(arvore, tipo="arvore", margem_xy=-0.15)
            self.arvores.append(arvore)

        for idx in range(28):
            for _ in range(80):
                ang = rng.uniform(0, 2.0 * math.pi)
                dist = rng.uniform(self.raio_gramado + 7.0, self.limite_cenario - 6.0)
                ix = math.cos(ang) * dist
                iy = math.sin(ang) * dist
                raio_ilha = rng.uniform(4.2, 7.2)

                if not any(
                    math.hypot(ix - ilha_existente.getX(), iy - ilha_existente.getY()) < (raio_ilha + 9.5)
                    for ilha_existente in self.ilhas
                ):
                    self.criar_ilha_coqueiros(idx, ix, iy, raio_ilha, rng)
                    break

    # ==========================================
    # PERSONAGENS POR MISSÃO
    # ==========================================

    def criar_estrutura_entrega(self):
        self.grupo_entrega = self.render.attachNewNode("Grupo_Entrega")

        self.marcador_entrega = self.esfera(
            self.grupo_entrega,
            "Marcador_Entrega",
            (3.4, 3.4, 0.02),
            (0, 0, 0.02),
            (1.0, 0.72, 0.10, 1),
            self.mat_plastico,
            alpha=0.35
        )
        self.anel_entrega = self.anel(
            self.grupo_entrega,
            "Anel_Entrega",
            3.15,
            3.55,
            (0, 0, 0.04),
            (1.0, 0.78, 0.14),
            alpha=0.88,
            segmentos=64
        )

        self._criar_malha_personagem_base()
        self.construir_personagem_por_tipo("Masculino")

    def _criar_malha_personagem_base(self):
        self.pessoa = self.grupo_entrega.attachNewNode("Pessoa")
        partes = {
            "calca": [],
            "tenis": [],
            "camisa": [],
            "pele": [],
            "cabelo": [],
            "bracos_grupos": []
        }

        for lado, sx in [("Esq", -0.16), ("Dir", 0.16)]:
            partes["calca"].append(
                self.esfera(self.pessoa, f"Coxa_{lado}", (0.125, 0.135, 0.34), (sx, 0, 0.78), (1, 1, 1, 1), self.mat_fosco)
            )
            partes["calca"].append(
                self.esfera(self.pessoa, f"Canela_{lado}", (0.105, 0.115, 0.32), (sx, 0, 0.34), (1, 1, 1, 1), self.mat_fosco)
            )
            partes["tenis"].append(
                self.caixa(self.pessoa, f"Tenis_{lado}", (0.115, 0.21, 0.08), (sx, 0.05, 0.08), (1, 1, 1, 1), self.mat_plastico)
            )

        partes["calca"].append(
            self.esfera(self.pessoa, "Quadril", (0.31, 0.20, 0.15), (0, 0, 1.12), (1, 1, 1, 1), self.mat_fosco)
        )
        partes["tronco"] = self.esfera(
            self.pessoa, "Tronco", (0.41, 0.21, 0.44), (0, 0, 1.50), (1, 1, 1, 1), self.mat_plastico
        )
        partes["camisa"].append(partes["tronco"])

        partes["pele"].append(
            self.esfera(self.pessoa, "Pescoco", (0.105, 0.105, 0.12), (0, 0, 1.94), (1, 1, 1, 1), self.mat_fosco)
        )

        for lado, sx in [("Esq", -0.46), ("Dir", 0.46)]:
            grupo_braco = self.pessoa.attachNewNode(f"Grupo_Braco_{lado}")
            grupo_braco.setPos(sx, 0, 0)
            ombro = self.esfera(grupo_braco, f"Ombro_{lado}", (0.115, 0.115, 0.115), (0, 0, 1.82), (1, 1, 1, 1), self.mat_plastico)
            braco = self.esfera(grupo_braco, f"Braco_{lado}", (0.09, 0.09, 0.24), (0.04, 0.05, 1.62), (1, 1, 1, 1), self.mat_fosco)
            antebraco = self.esfera(grupo_braco, f"Antebraco_{lado}", (0.08, 0.08, 0.22), (0.06, 0.18, 1.44), (1, 1, 1, 1), self.mat_fosco)
            mao = self.esfera(grupo_braco, f"Mao_{lado}", (0.085, 0.095, 0.085), (0.06, 0.24, 1.28), (1, 1, 1, 1), self.mat_plastico)
            partes["camisa"].append(ombro)
            partes["pele"].extend([braco, antebraco, mao])
            partes["bracos_grupos"].append((grupo_braco, -1.0 if lado == "Esq" else 1.0))

        self.cabeca = self.pessoa.attachNewNode("Cabeca_Grupo")
        self.cabeca.setPos(0, 0.02, 2.18)

        partes["pele"].append(
            self.esfera(self.cabeca, "Cranio", (0.24, 0.26, 0.28), (0, 0, 0), (1, 1, 1, 1), self.mat_plastico)
        )
        partes["cabelo"].append(
            self.esfera(self.cabeca, "Cabelo", (0.25, 0.27, 0.18), (0, -0.02, 0.12), (1, 1, 1, 1), self.mat_fosco)
        )
        partes["cabelo_longo"] = self.esfera(
            self.cabeca, "Cabelo_Longo", (0.24, 0.14, 0.34), (0, -0.15, -0.14), (1, 1, 1, 1), self.mat_fosco
        )
        partes["cabelo"].append(partes["cabelo_longo"])

        partes["bone_grupo"] = self.cabeca.attachNewNode("Bone_Grupo")
        self.esfera(partes["bone_grupo"], "Bone_Copa", (0.255, 0.265, 0.14), (0, 0.0, 0.16), (0.96, 0.26, 0.22, 1), self.mat_plastico)
        self.caixa(partes["bone_grupo"], "Bone_Aba", (0.18, 0.14, 0.025), (0, 0.26, 0.13), (0.96, 0.26, 0.22, 1), self.mat_plastico)

        for lado, ox in [("Esq", -0.24), ("Dir", 0.24)]:
            partes["pele"].append(
                self.esfera(self.cabeca, f"Orelha_{lado}", (0.04, 0.07, 0.08), (ox, 0.0, 0.0), (1, 1, 1, 1), self.mat_fosco)
            )

        for lado, ox in [("Esq", -0.085), ("Dir", 0.085)]:
            self.esfera(self.cabeca, f"Olho_Branco_{lado}", (0.045, 0.03, 0.042), (ox, 0.235, 0.03), (0.98, 0.98, 1.0, 1), self.mat_vidro)
            self.esfera(self.cabeca, f"Pupila_{lado}", (0.024, 0.02, 0.026), (ox, 0.255, 0.03), (0.08, 0.09, 0.12, 1), self.mat_plastico)
            partes["cabelo"].append(
                self.caixa(self.cabeca, f"Sobrancelha_{lado}", (0.045, 0.02, 0.012), (ox, 0.245, 0.085), (1, 1, 1, 1), self.mat_fosco)
            )

        self.esfera(self.cabeca, "Nariz", (0.038, 0.055, 0.045), (0, 0.265, -0.015), (0.86, 0.62, 0.46, 1), self.mat_fosco)
        self.caixa(self.cabeca, "Boca", (0.065, 0.02, 0.014), (0, 0.245, -0.095), (0.68, 0.28, 0.26, 1), self.mat_fosco)

        self.pacote_entregue = self.caixa(
            self.pessoa, "Pacote_Entregue", (0.26, 0.24, 0.20), (0, 0.28, 1.32), (0.82, 0.56, 0.26, 1), self.mat_plastico
        )
        self.pacote_entregue.hide()
        self._partes_pessoa = partes

    def atualizar_caixa_personagem(self):
        if self.pessoa is None or self.pessoa.isEmpty():
            self.caixa_personagem = None
            return

        p_min, p_max = self.pessoa.getTightBounds()
        folga_xy = 0.25
        self.caixa_personagem = {
            "min_x": float(p_min.x) - folga_xy,
            "max_x": float(p_max.x) + folga_xy,
            "min_y": float(p_min.y) - folga_xy,
            "max_y": float(p_max.y) + folga_xy,
            "min_z": float(p_min.z),
            "max_z": float(p_max.z)
        }

    def construir_personagem_por_tipo(self, tipo_personagem):
        self.tipo_personagem_atual = tipo_personagem
        partes = self._partes_pessoa

        if tipo_personagem == "Feminino":
            cor_pele = (0.94, 0.74, 0.59, 1)
            cor_calca = (0.18, 0.25, 0.44, 1)
            cor_tenis = (0.88, 0.88, 0.92, 1)
            cor_camisa = (0.86, 0.28, 0.54, 1)
            cor_cabelo = (0.34, 0.16, 0.08, 1)
            escala_geral = 1.54
            largura_ombro = 0.36
            cabelo_longo = True
            tem_bone = False
            escala_cabeca = 1.0
        elif tipo_personagem == "Infantil":
            cor_pele = (0.93, 0.72, 0.56, 1)
            cor_calca = (0.15, 0.42, 0.78, 1)
            cor_tenis = (0.95, 0.78, 0.12, 1)
            cor_camisa = (0.18, 0.72, 0.44, 1)
            cor_cabelo = (0.20, 0.13, 0.08, 1)
            escala_geral = 1.22
            largura_ombro = 0.32
            cabelo_longo = False
            tem_bone = True
            escala_cabeca = 1.18
        else:
            cor_pele = (0.92, 0.70, 0.53, 1)
            cor_calca = (0.15, 0.21, 0.35, 1)
            cor_tenis = (0.14, 0.15, 0.18, 1)
            cor_camisa = (0.95, 0.44, 0.14, 1)
            cor_cabelo = (0.14, 0.10, 0.07, 1)
            escala_geral = 1.65
            largura_ombro = 0.41
            cabelo_longo = False
            tem_bone = False
            escala_cabeca = 1.0

        for no in partes["pele"]:
            no.setColor(*cor_pele)
        for no in partes["calca"]:
            no.setColor(*cor_calca)
        for no in partes["tenis"]:
            no.setColor(*cor_tenis)
        for no in partes["camisa"]:
            no.setColor(*cor_camisa)
        for no in partes["cabelo"]:
            no.setColor(*cor_cabelo)

        partes["tronco"].setScale(largura_ombro, 0.21, 0.44)
        offset_ombro = largura_ombro + 0.05
        for grupo_braco, sinal in partes["bracos_grupos"]:
            grupo_braco.setX(sinal * offset_ombro)

        if cabelo_longo:
            partes["cabelo_longo"].show()
        else:
            partes["cabelo_longo"].hide()

        if tem_bone:
            partes["bone_grupo"].show()
        else:
            partes["bone_grupo"].hide()

        self.cabeca.setScale(escala_cabeca)
        self.pessoa.setScale(escala_geral)
        self.pessoa.setPos(0, 0, 0)
        self.apoiar_em_z(self.pessoa, 0.0)
        self.atualizar_caixa_personagem()

    def _posicionar_entrega_livre(self):
        for _ in range(100):
            x = self._rng.uniform(-65.0, 65.0)
            y = self._rng.uniform(-65.0, 65.0)

            if not self.esta_no_gramado(x, y, margem=6.0):
                continue

            if math.hypot(x, y) < 9.0 or math.hypot(x, y + 12.0) < 12.0:
                continue

            livre = True
            for obs in self.obstaculos:
                centro_x = (obs["min_x"] + obs["max_x"]) * 0.5
                centro_y = (obs["min_y"] + obs["max_y"]) * 0.5
                raio_obs = max(obs["max_x"] - obs["min_x"], obs["max_y"] - obs["min_y"]) * 0.5
                if math.hypot(x - centro_x, y - centro_y) < raio_obs + 3.8:
                    livre = False
                    break

            if livre:
                self.pos_entrega = (x, y)
                self.grupo_entrega.setPos(x, y, 0)
                self.apoiar_em_z(self.grupo_entrega, self.chao_topo_z)
                self.atualizar_caixa_personagem()
                return

        self.pos_entrega = (0.0, 25.0)
        self.grupo_entrega.setPos(0.0, 25.0, 0)
        self.apoiar_em_z(self.grupo_entrega, self.chao_topo_z)
        self.atualizar_caixa_personagem()

    def sortear_local_entrega(self):
        """Sorteia aleatoriamente clima + personagem em conjunto e sorteia o ponto de entrega."""
        self.entrega_concluida = False
        self.pacote_entregue.hide()
        self.marcador_entrega.setColor(1.0, 0.72, 0.10, 0.35)
        if self.anel_entrega:
            self.anel_entrega.setColor(1.0, 0.78, 0.14, 0.88)

        if self.pacote_drone:
            self.pacote_drone.show()

        self.atualizar_leds_drone((0.12, 0.88, 1.0, 1))

        proximo_indice = self._sortear_indice_estado_aleatorio()
        self.sincronizar_clima_e_personagem(proximo_indice, sortear_nova_posicao=True)

    def atualizar_orientacao_pessoa(self, dx_drone, dy_drone):
        if math.hypot(dx_drone, dy_drone) < 0.1:
            return
        self.pessoa.setH(math.degrees(math.atan2(-dx_drone, dy_drone)))

    # ==========================================
    # DRONE MODERNO
    # ==========================================

    def atualizar_leds_drone(self, cor):
        for led in self.leds_drone:
            led.setColor(cor[0], cor[1], cor[2], cor[3])

    def criar_drone(self):
        self.drone = self.render.attachNewNode("Drone")
        self.leds_drone = []

        cor_chassi = (0.14, 0.17, 0.23, 1)
        cor_carenagem = (0.92, 0.95, 0.99, 1)
        cor_acento = (0.05, 0.55, 0.98, 1)
        cor_metal = (0.58, 0.63, 0.70, 1)

        self.esfera(self.drone, "Chassi_Base", (0.68, 0.92, 0.22), (0, 0.05, 0.02), cor_chassi, self.mat_plastico)
        self.esfera(self.drone, "Carenagem_Superior", (0.52, 0.74, 0.17), (0, 0.08, 0.20), cor_carenagem, self.mat_plastico)
        self.caixa(self.drone, "Faixa_Carenagem", (0.10, 0.62, 0.04), (0, 0.12, 0.35), cor_acento, self.mat_plastico)
        self.caixa(self.drone, "Grade_Frontal", (0.36, 0.06, 0.08), (0, 0.92, 0.05), (0.05, 0.06, 0.08, 1), self.mat_fosco)

        self.caixa(self.drone, "Haste_Gimbal", (0.07, 0.07, 0.11), (0, 0.78, -0.16), cor_metal, self.mat_metal)
        self.caixa(self.drone, "Cabeca_Camera", (0.20, 0.18, 0.17), (0, 0.86, -0.25), (0.06, 0.07, 0.09, 1), self.mat_plastico)
        self.esfera(self.drone, "Aro_Lente", (0.11, 0.05, 0.11), (0, 1.03, -0.25), cor_metal, self.mat_metal)
        self.esfera(self.drone, "Lente_Optica", (0.085, 0.04, 0.085), (0, 1.06, -0.25), (0.12, 0.78, 1.0, 1), self.mat_vidro)

        for lado, lx in [("Esq", -0.46), ("Dir", 0.46)]:
            self.caixa(self.drone, f"Perna_Pouso_Frente_{lado}", (0.045, 0.045, 0.22), (lx, 0.34, -0.22), cor_chassi, self.mat_plastico)
            self.caixa(self.drone, f"Perna_Pouso_Tras_{lado}", (0.045, 0.045, 0.22), (lx, -0.34, -0.22), cor_chassi, self.mat_plastico)
            self.caixa(self.drone, f"Esqui_Pouso_{lado}", (0.05, 0.85, 0.035), (lx, 0.0, -0.43), cor_chassi, self.mat_plastico)

        self.pacote_drone = self.caixa(
            self.drone, "Pacote_Drone", (0.24, 0.24, 0.14), (0, 0.0, -0.24), (0.82, 0.56, 0.26, 1), self.mat_plastico
        )

        posicoes = [(-1.35, -1.10), (1.35, -1.10), (-1.35, 1.10), (1.35, 1.10)]
        for i, (x, y) in enumerate(posicoes):
            braco = self.caixa(self.drone, f"Braco_{i}", (0.095, 1.02, 0.075), (x * 0.48, y * 0.48, 0.04), cor_chassi, self.mat_plastico)
            braco.setH(45 if x * y > 0 else -45)
            braco.setP(-4.0)

            self.caixa(self.drone, f"Detalhe_Braco_{i}", (0.105, 0.24, 0.082), (x * 0.28, y * 0.28, 0.05), cor_metal, self.mat_metal)
            self.esfera(self.drone, f"Motor_Base_{i}", (0.24, 0.24, 0.13), (x, y, 0.12), (0.08, 0.09, 0.12, 1), self.mat_metal)
            self.esfera(self.drone, f"Motor_Topo_{i}", (0.18, 0.18, 0.05), (x, y, 0.23), cor_acento, self.mat_metal)

            led = self.esfera(self.drone, f"LED_Motor_{i}", (0.085, 0.085, 0.055), (x, y, 0.03), (0.12, 0.88, 1.0, 1), self.mat_vidro)
            self.leds_drone.append(led)

            helice = self.drone.attachNewNode(f"Helice_{i}")
            self.caixa(helice, "Pa_1", (0.96, 0.075, 0.022), (0, 0, 0.29), cor_chassi, self.mat_plastico)
            self.caixa(helice, "Ponta_Pa_1", (0.14, 0.085, 0.026), (0.84, 0, 0.29), cor_carenagem if y > 0 else cor_acento, self.mat_plastico)
            self.caixa(helice, "Pa_2", (0.075, 0.96, 0.022), (0, 0, 0.29), cor_chassi, self.mat_plastico)
            self.caixa(helice, "Ponta_Pa_2", (0.085, 0.14, 0.026), (0, 0.84, 0.29), cor_carenagem if y > 0 else cor_acento, self.mat_plastico)
            self.anel(
                helice,
                "Anel_Rotor",
                0.86,
                0.95,
                (0, 0, 0.29),
                (0.75, 0.88, 1.0),
                alpha=0.22,
                segmentos=36
            )

            helice.setPos(x, y, 0.0)
            self.helices.append(helice)

        self.drone.setPos(0, -12, self.altitude_inicial)

    # ==========================================
    # CÂMERA E HUD
    # ==========================================

    def configurar_camera(self):
        self.camera.setPos(0, -20, 10)
        self.camera.lookAt(self.drone)
        self.camLens.setFov(75)
        self.camLens.setNearFar(0.5, 500)

    def _atualizar_camera(self, dt, pos):
        angulo = math.radians(self.direcao)
        camera_x = pos.x - math.sin(angulo) * 12
        camera_y = pos.y - math.cos(angulo) * 12
        camera_z = pos.z + 5

        atual_cam = self.camera.getPos()
        fator = min(1.0, dt * 4.5)
        self.camera.setPos(
            atual_cam.x + (camera_x - atual_cam.x) * fator,
            atual_cam.y + (camera_y - atual_cam.y) * fator,
            atual_cam.z + (camera_z - atual_cam.z) * fator
        )
        self.camera.lookAt(pos)

    def criar_painel_hud(self, nome, x, z, largura, altura, alpha=0.62):
        cm = CardMaker(nome)
        hw = float(largura) * 0.5
        hh = float(altura) * 0.5
        cm.setFrame(-hw, hw, -hh, hh)
        painel = self.aspect2d.attachNewNode(cm.generate())
        painel.setPos(x, 0, z)
        painel.setColor(0.05, 0.08, 0.13, alpha)
        painel.setTransparency(TransparencyAttrib.MAlpha)
        return painel

    def criar_hud(self):
        self.painel_esq = self.criar_painel_hud("Painel_Esq", -1.03, 0.785, 0.54, 0.18)
        self.painel_dir = self.criar_painel_hud("Painel_Dir", 0.98, 0.785, 0.62, 0.18)
        self.painel_clima = self.criar_painel_hud("Painel_Clima", 0.0, 0.855, 0.46, 0.062)
        self.painel_rodape = self.criar_painel_hud("Painel_Rodape", 0.0, -0.935, 2.55, 0.075)

        self.titulo = OnscreenText(
            text="BETOSOFTWARE - DRONE SIMULATOR 3D",
            pos=(0, 0.94), scale=0.048, fg=(1, 1, 1, 1), shadow=(0, 0, 0, 0.85)
        )
        self.clima_texto = OnscreenText(
            text="CLIMA: DIA",
            pos=(0, 0.843), scale=0.038, fg=(1.0, 0.92, 0.35, 1), shadow=(0, 0, 0, 0.85)
        )
        self.velocidade_texto = OnscreenText(
            text="VELOCIDADE: 0 KM/H",
            pos=(-1.28, 0.82), scale=0.044, align=TextNode.ALeft, fg=(1, 0.92, 0.25, 1), shadow=(0, 0, 0, 0.7)
        )
        self.altitude_texto = OnscreenText(
            text="ALTITUDE: 5.0 m",
            pos=(-1.28, 0.74), scale=0.042, align=TextNode.ALeft, fg=(0.65, 0.96, 1.0, 1), shadow=(0, 0, 0, 0.7)
        )
        self.pontos_texto = OnscreenText(
            text="DISTANCIA: 0 m",
            pos=(1.26, 0.82), scale=0.044, align=TextNode.ARight, fg=(1, 1, 1, 1), shadow=(0, 0, 0, 0.7)
        )
        self.entrega_texto = OnscreenText(
            text="ALVO: 0 m",
            pos=(1.26, 0.74), scale=0.038, align=TextNode.ARight, fg=(1.0, 0.78, 0.25, 1), shadow=(0, 0, 0, 0.7)
        )
        self.alerta_texto = OnscreenText(
            text="",
            pos=(0, 0.35), scale=0.058, fg=(1, 0.28, 0.22, 1), shadow=(0, 0, 0, 0.95)
        )
        self.controles_texto = OnscreenText(
            text="W/S: Frente/Tras | A/D: Girar | Q/E: Altitude | Setas: Lateral | T: Sortear Clima+Pessoa | R: Reiniciar | ESC: Sair",
            pos=(0, -0.945), scale=0.030, fg=(0.94, 0.96, 1.0, 1), shadow=(0, 0, 0, 0.6)
        )

    def atualizar_hud_entrega(self):
        perfil_upper = self.tipo_personagem_atual.upper()
        if self.entrega_concluida:
            self.entrega_texto.setText(f"ENTREGUE ({perfil_upper})")
            self.entrega_texto.setFg((0.35, 1.0, 0.45, 1))
        else:
            dx = self.pos_entrega[0] - self.drone.getX()
            dy = self.pos_entrega[1] - self.drone.getY()
            self.entrega_texto.setText(f"ALVO: {int(math.hypot(dx, dy))}m ({perfil_upper})")
            self.entrega_texto.setFg((1.0, 0.80, 0.25, 1))

    # ==========================================
    # ENTREGA, COLISÃO, QUEDA E REINICIAR
    # ==========================================

    def colisao_com_personagem(self, x, y, z):
        if self.entrega_concluida or self.caixa_personagem is None:
            return False

        cp = self.caixa_personagem
        return (
            (x + self.raio_drone) > cp["min_x"] and (x - self.raio_drone) < cp["max_x"]
            and (y + self.raio_drone) > cp["min_y"] and (y - self.raio_drone) < cp["max_y"]
            and (z + self.meia_altura_drone) > cp["min_z"] and (z - self.meia_altura_drone) < cp["max_z"]
        )

    def verificar_entrega(self, x, y, z):
        if self.entrega_concluida:
            return

        if math.hypot(x - self.pos_entrega[0], y - self.pos_entrega[1]) <= 3.6 and (z - self.chao_topo_z) <= 4.8:
            self.entrega_concluida = True
            self.pacote_drone.hide()
            self.pacote_entregue.show()
            self.marcador_entrega.setColor(0.20, 0.90, 0.35, 0.35)
            if self.anel_entrega:
                self.anel_entrega.setColor(0.25, 1.0, 0.45, 0.92)
            self.atualizar_leds_drone((0.18, 1.0, 0.42, 1))
            self.alerta_texto.setFg((0.30, 1.0, 0.45, 1))
            self.alerta_texto.setText(f"ENTREGUE ({self.tipo_personagem_atual.upper()})! (R PARA PROXIMA MISSAO)")

    def obstaculo_em_pos(self, x, y, z):
        d_min_x = x - self.raio_drone
        d_max_x = x + self.raio_drone
        d_min_y = y - self.raio_drone
        d_max_y = y + self.raio_drone
        d_min_z = z - self.meia_altura_drone
        d_max_z = z + self.meia_altura_drone

        for obs in self.obstaculos:
            if (
                d_max_x > obs["min_x"] and d_min_x < obs["max_x"]
                and d_max_y > obs["min_y"] and d_min_y < obs["max_y"]
                and d_max_z > obs["min_z"] and d_min_z < obs["max_z"]
            ):
                return obs
        return None

    def iniciar_queda(self, tipo_obstaculo):
        if self.caindo or self.aguardando_reinicio:
            return

        self.tocar_som_quebra()
        self.caindo = True
        self.velocidade *= 0.35
        self.velocidade_lateral *= 0.35
        self.velocidade_vertical = -3.0
        self.atualizar_leds_drone((1.0, 0.15, 0.12, 1))

        alvo = "PREDIO" if tipo_obstaculo == "predio" else "ARVORE"
        self.alerta_texto.setFg((1, 0.25, 0.20, 1))
        self.alerta_texto.setText(f"COLISAO COM {alvo}! CAINDO...")

    def reiniciar(self):
        self.drone.setPos(0, -12, self.altitude_inicial)
        self.drone.setHpr(0, 0, 0)

        self.velocidade = 0.0
        self.velocidade_lateral = 0.0
        self.velocidade_vertical = 0.0
        self.direcao = 0.0
        self.pontuacao = 0.0

        self.caindo = False
        self.aguardando_reinicio = False
        self.tempo_reinicio = 0.0
        self.vel_helices = 2400.0
        self.alerta_texto.setText("")

        self.sortear_local_entrega()
        self.atualizar_hud_entrega()

    # ==========================================
    # ATUALIZAÇÃO
    # ==========================================

    def update(self, _task):
        dt = min(self.clock.getDt(), 0.05)
        self.tempo_anim += dt
        pos_atual = self.drone.getPos()
        x_atual, y_atual, z_atual = pos_atual.x, pos_atual.y, pos_atual.z
        z_minimo = self.chao_topo_z + self.meia_altura_drone + 0.05

        if self.luz_drone_np:
            self.luz_drone_np.setPos(x_atual, y_atual, z_atual + 2.5)

        if self.anel_entrega and not self.entrega_concluida:
            escala_anel = 1.0 + 0.06 * math.sin(self.tempo_anim * 4.5)
            self.anel_entrega.setScale(escala_anel, escala_anel, 1.0)

        self.atualizar_chuva(dt, x_atual, y_atual, z_atual)

        if self.aguardando_reinicio:
            self.tempo_reinicio -= dt
            self.vel_helices = max(0.0, self.vel_helices - 3200.0 * dt)
            rot_helices = self.vel_helices * dt
            for helice in self.helices:
                helice.setH(helice.getH() + rot_helices)

            if self.tempo_reinicio <= 0.0:
                self.reiniciar()
            return Task.cont

        if self.caindo:
            self.velocidade_vertical -= 18.0 * dt
            amortecimento = max(0.0, 1.0 - 1.5 * dt)
            self.velocidade *= amortecimento
            self.velocidade_lateral *= amortecimento

            rad = math.radians(self.direcao)
            dx = (math.sin(rad) * self.velocidade + math.cos(rad) * self.velocidade_lateral) * dt
            dy = (math.cos(rad) * self.velocidade - math.sin(rad) * self.velocidade_lateral) * dt

            novo_x = max(-self.limite_cenario, min(self.limite_cenario, x_atual + dx))
            if self.obstaculo_em_pos(novo_x, y_atual, z_atual):
                novo_x = x_atual
                self.velocidade = 0.0
                self.velocidade_lateral = 0.0

            novo_y = max(-self.limite_cenario, min(self.limite_cenario, y_atual + dy))
            if self.obstaculo_em_pos(novo_x, novo_y, z_atual):
                novo_y = y_atual
                self.velocidade = 0.0
                self.velocidade_lateral = 0.0

            novo_z = z_atual + self.velocidade_vertical * dt

            pitch_atual = self.drone.getP()
            roll_atual = self.drone.getR()
            interp_queda = min(1.0, dt * 5.0)
            self.drone.setP(pitch_atual + (-28.0 - pitch_atual) * interp_queda)
            self.drone.setR(roll_atual + (22.0 - roll_atual) * interp_queda)

            self.vel_helices = max(150.0, self.vel_helices - 1400.0 * dt)
            rot_helices = self.vel_helices * dt
            for helice in self.helices:
                helice.setH(helice.getH() + rot_helices)

            if novo_z <= z_minimo:
                novo_z = z_minimo
                self.drone.setPos(novo_x, novo_y, novo_z)
                self.caindo = False
                self.aguardando_reinicio = True
                self.tempo_reinicio = 1.8
                self.alerta_texto.setFg((1, 0.25, 0.20, 1))
                self.alerta_texto.setText("QUEDA CONCLUIDA! REINICIANDO...")
            else:
                self.drone.setPos(novo_x, novo_y, novo_z)

            self._atualizar_camera(dt, self.drone.getPos())
            self.altitude_texto.setText(f"ALTITUDE: {self.drone.getZ():.1f} m")
            return Task.cont

        if self.teclas["left"]:
            self.direcao += 90 * dt
        if self.teclas["right"]:
            self.direcao -= 90 * dt
        self.drone.setH(self.direcao)

        aceleracao = 12 * dt
        if self.teclas["forward"]:
            self.velocidade += aceleracao
        if self.teclas["backward"]:
            self.velocidade -= aceleracao
        self.velocidade = max(-12, min(12, self.velocidade * max(0, 1 - 0.7 * dt)))

        acel_lateral = 28 * dt
        if self.teclas["strafe_left"]:
            self.velocidade_lateral -= acel_lateral
        if self.teclas["strafe_right"]:
            self.velocidade_lateral += acel_lateral
        if not (self.teclas["strafe_left"] or self.teclas["strafe_right"]):
            self.velocidade_lateral *= max(0, 1 - 6 * dt)
            if abs(self.velocidade_lateral) < 0.05:
                self.velocidade_lateral = 0.0
        self.velocidade_lateral = max(-8, min(8, self.velocidade_lateral))

        rad = math.radians(self.direcao)
        sin_a = math.sin(rad)
        cos_a = math.cos(rad)
        dx = (sin_a * self.velocidade + cos_a * self.velocidade_lateral) * dt
        dy = (cos_a * self.velocidade - sin_a * self.velocidade_lateral) * dt

        novo_x = max(-self.limite_cenario, min(self.limite_cenario, x_atual + dx))
        obs_x = self.obstaculo_em_pos(novo_x, y_atual, z_atual)
        if obs_x:
            self.drone.setPos(x_atual, y_atual, z_atual)
            self.iniciar_queda(obs_x["tipo"])
            return Task.cont
        if self.colisao_com_personagem(novo_x, y_atual, z_atual):
            novo_x = x_atual
            self.velocidade = 0.0
            self.velocidade_lateral = 0.0

        novo_y = max(-self.limite_cenario, min(self.limite_cenario, y_atual + dy))
        obs_y = self.obstaculo_em_pos(novo_x, novo_y, z_atual)
        if obs_y:
            self.drone.setPos(novo_x, y_atual, z_atual)
            self.iniciar_queda(obs_y["tipo"])
            return Task.cont
        if self.colisao_com_personagem(novo_x, novo_y, z_atual):
            novo_y = y_atual
            self.velocidade = 0.0
            self.velocidade_lateral = 0.0

        if self.teclas["up"]:
            self.velocidade_vertical += 10 * dt
        elif self.teclas["down"]:
            self.velocidade_vertical -= 10 * dt
        else:
            self.velocidade_vertical *= max(0, 1 - 2 * dt)
        self.velocidade_vertical = max(-6, min(6, self.velocidade_vertical))

        novo_z = max(z_minimo, min(self.limite_altura, z_atual + self.velocidade_vertical * dt))
        obs_z = self.obstaculo_em_pos(novo_x, novo_y, novo_z)
        if obs_z:
            self.drone.setPos(novo_x, novo_y, z_atual)
            self.iniciar_queda(obs_z["tipo"])
            return Task.cont
        if self.colisao_com_personagem(novo_x, novo_y, novo_z):
            novo_z = z_atual
            self.velocidade_vertical = 0.0

        self.drone.setPos(novo_x, novo_y, novo_z)
        self.atualizar_orientacao_pessoa(novo_x - self.pos_entrega[0], novo_y - self.pos_entrega[1])
        self.verificar_entrega(novo_x, novo_y, novo_z)

        self.drone.setP(max(-15, min(15, -self.velocidade * 2)))
        if self.velocidade_lateral < -0.2:
            self.drone.setR(10)
        elif self.velocidade_lateral > 0.2:
            self.drone.setR(-10)
        else:
            self.drone.setR(0)

        rot_helices = self.vel_helices * dt
        for helice in self.helices:
            helice.setH(helice.getH() + rot_helices)

        if not self.entrega_concluida:
            pulso_led = 0.75 + 0.25 * math.sin(self.tempo_anim * 6.0)
            self.atualizar_leds_drone((0.12 * pulso_led, 0.88 * pulso_led, 1.0, 1))

        self._atualizar_camera(dt, self.drone.getPos())

        self.pontuacao += math.hypot(novo_x - x_atual, novo_y - y_atual)
        velocidade_total = math.hypot(self.velocidade, self.velocidade_lateral)

        self.velocidade_texto.setText(f"VELOCIDADE: {int(velocidade_total * 3.6)} KM/H")
        self.altitude_texto.setText(f"ALTITUDE: {self.drone.getZ():.1f} m")
        self.pontos_texto.setText(f"DISTANCIA: {int(self.pontuacao)} m")
        self.atualizar_hud_entrega()

        return Task.cont


if __name__ == "__main__":
    game = DroneSimulator()
    game.run()