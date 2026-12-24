"""Cases for keys (sections 3.3, 6, 8, 9.1, 9.2 and 10), for responses (9.6) and for messages from a cheating party."""
from edge_client import *


def clean_seed(P, a, name):
    """A seed whose attempt a passes (K1), (K2) and the proof."""
    for i in range(999):
        seed = label("edge %s %s %d" % (name, P.name, i))
        k = pr.key_material(P, seed, a)
        cert = keyproof.certificate(P, k.elements)
        if cert and max(pr.k2_values(P, k)) <= P.CL2:
            try:
                y = samplers.Gauss(P.key.lad_g, Stream(P.tg(X_GUARD), k.sigma, 0), P.key.Jg)
                keyproof.prove(P, k, k.elements, cert, P.F.of(y), k.sigma, {})
                return seed, k, cert
            except core.Restart:
                pass


def key_bounds(c):
    B, P = c.B, c.B.P
    K, sk, pre = P.key, B.sk.hex(), B.kt["restarts"]
    gen = lambda name, spec, want, seed, **kw: c.add(name, spec, "keygen", want, seed=seed.hex(), **kw)
    top = max(map(int, B.kt["k2_values"]))
    zn = z_norm(B.pk, sections(lambda rd: pr.ValidateKey(P, B.pk, rd), B.pk)["z_0"], K.Jg, K.zbg)
    assert set(pre) == {"K1"}
    gen("(K2) and the norm of z_0 hold with equality", "6.4 9.1(4)", {"pk": blob(B.pk)}, B.sk[2:2 + NH], params={"lc_sq": top, "pk.tg2": zn})
    gen("(K2) fails by one", "9.1(4)", {"first": pre + ["K2"]}, B.sk[2:2 + NH], params={"lc_sq": top - 1})
    gen("norm of z_0 one above T_g^2", "6.4", {"first": pre + ["z_0"]}, B.sk[2:2 + NH], params={"pk.tg2": zn - 1})
    c.add("norm of z_0 one above T_g^2", "6.4", "validate", {"why": "norm of z_0"}, {"pk.tg2": zn - 1})
    c.add("(K2) fails by one", "9.1", "load_sk", {"error": "DeserializeError"}, {"lc_sq": top - 1}, sk=sk)
    c.add("(K1) is not rechecked", "9.1", "load_sk", {"error": None}, {"pk.groups.0.f2": 0}, sk=sk)
    for name, x in (("short", sk[:-2]), ("long", sk + "00"), ("empty", "")):
        c.add("sk: " + name, "9.1", "load_sk", {"error": "DeserializeError"}, sk=x)
    lg = K.D.bit_length() - 1
    far = [int(format(i, "0%db" % lg)[::-1], 2) for i in range(K.l)]
    size = next(s for s in params.RAW["suites"] if s["name"] == P.name)["sizes"]
    c.add("longest key", "6.5 10", "keygen", {"len": 2 + size["pk"] + size["pi_pk_max"]}, oracle=[put(P.tg(K.sys + QUERY), None, None, 1, far)], seed=sk[4:4 + 2 * NH])
    seed, k, cert = clean_seed(P, 0, "K1")
    low, high = {}, {}
    for i, (g, (_, vals, _)) in enumerate(zip(K.groups, cert, strict=True)):
        low["pk.groups.%d.f2" % i] = g.F2 - vals[0]
        high["pk.groups.%d.f2" % i] = g.F2 - vals[0] + 2**g.fb - 1
        if g.spectral:  # the extremes of two classes; for s > 1 at a j in the upper half mod d, which cls reflects
            js = [j for j in range(K.Hf) if P.s == 1 or j % P.d >= P.d // 2]
            of = lambda cl: [vals[1 + j] for j in range(K.Hf) if keyproof.cls(P.d, j) == cl]
            j = min((j for j in js if vals[1 + j] == min(of(keyproof.cls(P.d, j)))), key=lambda j: vals[1 + j])
            cl = keyproof.cls(P.d, j)
            low["pk.groups.%d.bd.%d" % (i, cl)] = g.bd[cl] - vals[1 + j]
            j = max((j for j in js if vals[1 + j] == max(of(keyproof.cls(P.d, j)))), key=lambda j: vals[1 + j])
            cl = keyproof.cls(P.d, j)
            high["pk.groups.%d.bd.%d" % (i, cl)] = g.bd[cl] - vals[1 + j] + 2**g.nb - 1
    gen("a certificate value 0 in every range", "8.1", {"restarts": []}, seed, params=low)
    gen("the largest certificate value in every range", "8.1", {"restarts": []}, seed, params=high)
    rest = [rule(P.tg(X_A), [P.q]), rule(P.tg(X_A), None, k.rho)]
    for kind, d, step in (("-1", low, -1), ("one above its range", high, 1)):
        for x in d:
            if P.name == "V192T":
                gen("certificate value %s at %s" % (kind, x), "8.1", {"first": "K1"}, seed, params={x: d[x] + step})
            else:
                gen("certificate value %s at %s, no other attempt" % (kind, x), "8.1", {"restarts": {"K1": 1, "Unif": 255}}, seed, params={x: d[x] + step}, oracle=rest)
    if P.name == "V192":
        gen("(K2) always fails", "9.1", {"error": "KeyGenError"}, seed, params={"lc_sq": 0})
        gen("k_0 = 0 is not special", "9.1(2)", {"restarts": []}, seed, oracle=[rule(P.tg(X_PRF_KEY), [0])])
        half = 2**(K.zbg - 1)
        for name, y, why in (("-2^(zb-1)", -half, None), ("2^(zb-1) - 1", half - 1, None), ("2^(zb-1)", half, "z_0"), ("-2^(zb-1) - 1", -half - 1, "z_0")):
            gen("R = 0 and z_0[1] = " + name, "6.4", {"first": why, "error": None}, seed,
                oracle=[rule(P.tg(K.sys + CHAL, 1), [0])] + sparse(P.tg(X_GUARD), k.sigma, 0, gauss_words(K.lad_g, [0, y])))
        for a, want in ((255, {"restarts": {"Unif": 255}, "error": None}), (256, {"error": "KeyGenError"})):
            s, ka, _ = clean_seed(P, a, "cap")
            gen("only %s %d expands A" % ("attempt" if a < 256 else "an attempt", a), "9.1", want, s, oracle=[rule(P.tg(X_A), [P.q]), rule(P.tg(X_A), None, ka.rho)])


def key_challenges(c):
    B, P = c.B, c.B.P
    K, t, seed, pre = P.key, B.kt, B.sk[2:2 + NH].hex(), B.kt["restarts"]
    h, tq, rho = [data(x) for x in t["h"]], P.tg(K.sys + QUERY), data(t["rho"])
    runs = {"A[0][0]": lambda n: unif_run(P, P.tg(X_A), rho, 0, P.N, n),
            "A[n-1][n-1]": lambda n: unif_run(P, P.tg(X_A), rho, P.n**2 - 1, P.N, n),
            "the prover's coins": lambda n: unif_run(P, P.tg(K.sys + COINS), data(t["sigma"]), 0, K.nr * (K.l + 1) + (K.nt - K.nr) * K.D1, n),
            "Ch(0, 0)": lambda n: unif_run(P, P.tg(K.sys + CHAL, 0), h[1], 0, K.eta * K.nq, n),
            "Ch(2, 0)": lambda n: unif_run(P, P.tg(K.sys + CHAL, 2), h[3], 0, K.rho * keyproof.count(P), n),
            "Query": lambda n: query_run(tq, h[4], t["nonce"], K, n)}
    c.add("255 rejections in each of " + ", ".join(runs), "3.3", "keygen", {"pk": blob(B.pk)}, oracle=sum((f(255) for f in runs.values()), []), seed=seed)
    for name, f in runs.items():
        why = "Query" if name == "Query" else "Unif"
        easy = lambda why=why: patch(why, lenient_query if why == "Query" else lenient_unif)
        c.add("256 rejections in " + name, "3.3 6 9.1", "keygen", {"first": pre + [why]}, oracle=f(256), seed=seed)
        if "coins" not in name:
            c.add("256 rejections in " + name, "3.3 6 9.2", "validate", {"why": why}, oracle=f(256), lenient=easy)
        if name[0] == "A":
            c.add("256 rejections in " + name, "9.1", "load_sk", {"error": "DeserializeError"}, oracle=f(256), lenient=easy, sk=B.sk.hex())
    at, ws = sections(lambda rd: pr.ValidateKey(P, B.pk, rd), B.pk)["nonce"][0], query_words(tq, h[4], t["nonce"], K)
    for n, want in ((2**32 - 1, {"error": None}), (2**32, {"why": "nonce"})):
        c.add("nonce %d with a passing stream" % n, "3.3", "validate", want, oracle=[put(tq, h[4], n, 0, ws)], offset=at, xor=le64(n ^ t["nonce"]).hex(),
              lenient=want.get("why") and (lambda: patch("Query", lenient_query)))
    if P.name == "V192":
        c.add("only nonce 2^32 passes", "3.3 9.1", "keygen", {"first": pre + ["Grind"]}, oracle=[rule(tq, [1], h[4]), put(tq, h[4], 2**32, 0, ws)], seed=seed, slow=True)


def loads(c):
    """Derived seeds and short keys."""
    B, P = c.B, c.B.P
    for n in (0, NH - 1, NH, NH + 1):
        c.add("master of %d bytes" % n, "9.1", "derive", {"why": "master" if n < NH else None}, master=LONG(n), label="6c")
    kid, n = B.key.kid, len(pr.shorten(P, B.pk))
    load = lambda name, why, **kw: c.add(name, "9.2", "load_short", {"why": why}, **{"kid": kid.hex(), **kw})
    load("the short key", None)
    load("another kid", "kid", kid=(kid[:-1] + bytes([kid[-1] ^ 1])).hex())
    for name, why, at in (("version", "header", 0), ("id", "header", 1), ("rho", "kid", 2), ("d_proof", "kid", n - 1)):
        load(name + " changed", why, offset=at, xor="01")
    for name, why, grow in (("a word short", "length", -8), ("a word long", "length", 8), ("a byte short", "not words", -1)):
        load(name, why, grow=grow)


def responses(c):
    """Responses with the last value changed and, where the mode has one, a check hash that fits. One test alone refuses each of the first four; y chi(2) passes."""
    B, P = c.B, c.B.P
    st, ny, chi, p = B.state, NP * P.n_main, P.prf.chi, P.p

    def fit(y):
        Y = B.resp[:ny - NP] + enc(y)
        if P.mode == params.PLAIN:
            return Y
        F = [int.from_bytes(Y[o:o + NP], "little") * pow(chi(b), -1, p) % p for o, b in zip(range(0, ny, NP), st.blind)]
        sel = [1 if s is None else F[s] for s in st.src]
        Z = b"".join(enc(chi(pr.fold(P, u, st.blind)) * pr.fold(P, u, sel) % p) for u in range(P.n_c))
        return Y + HF(P.tg(CHECK), st.kid, st.tag, st.ct, Y + Z)
    y = dec(p, B.resp[ny - NP:ny])
    assert fit(y) == B.resp
    for name, x, why in (("y + p", y + p, "encoding"), ("-y", p - y, "order"), ("0", 0, "order"), ("2 y", 2 * y % p, "order"), ("y chi(2)", y * chi(2) % p, None)):
        c.add("last value " + name + ", check hash made with the client's state" * (P.mode != params.PLAIN), "9.6", "finalize", {"why": why}, response=fit(x).hex())


def cheats(c):
    B, P = c.B, c.B.P
    x = [pr.hash_input(P, B.key.kid, b"", b"crafted")] * P.n_main

    def serve(name, file, req, want, **kw):
        FILES[file] = req
        c.serve(name, kw.pop("spec"), want, file=file, **kw)
    if P.name == "V192":
        class Lax(type(P.F)):  # no test for 0 or 1; 0^-1 = 0
            def kconst(self, v, real=type(P.F).kconst):
                return None if __import__("sys")._getframe(1).f_code.co_name in ("prove", "<genexpr>") else real(self, v)

            def kinv(self, a, real=type(P.F).kinv):
                return real(self, a) if any(a) else a

        @contextlib.contextmanager
        def lax():
            old, params.arith.Field = params.arith.Field, Lax
            try:
                yield
            finally:
                params.arith.Field = old
        for r, j in ((0, 1), (1, P.client.mu)):
            rules = [put(P.tg(SYS_CLIENT + CHAL, 2 + j), None, 0, 0, [r] + [0] * (P.e - 1))]
            with lax(), oracle(rules + [rule(P.tg(SYS_CLIENT + COINS), [0])]):
                req = pr.blind_attempt(params.load(P.name), B.key, b"", x, (None, None), label("edge r"), {})[0]
            serve("r_%d = %d; accepted without that test (with 0^-1 = 0)" % (j, r), "bin/V192-request-r-%d.bin" % r, req, {"why": "r_j"}, spec="7.3", oracle=rules, lenient=lax)
    wraps = lambda Q: 2**(66 - 2 * Q.zb[0]) <= Q.J[0] and Q.T2[0] < 2**64 and Q.tau == 1
    if P.name == next(n for n in params.NAMES if wraps(params.load(n))):
        file, n = "bin/%s-request-norm-wrap.bin" % P.name, 2**(66 - 2 * P.zb[0])

        def zero(w):
            w.w[:], w.beta[:], w.r[:], w.e0[:] = 0, 0, 0, 0
        y0 = np.array([-2**(P.zb[0] - 1)] * n + [0] * (P.J[0] - n))
        fixed = lambda lad, st, n: y0 if lad is loose.lad_y1 else samplers.Gauss(lad, st, n)
        loose = suite(P.name, {"t1_sq": 2**64})
        with patch("Gauss", fixed):
            req = pr.blind_attempt(loose, B.key, b"", x, (None, None), label("edge wrap"), {}, cheat=zero)[0]
        serve("the norm of z_0 is 2^64", file, req, {"why": "norm of z_0"}, spec="6.4",
              lenient=lambda: patch("norm2", lambda a: norm2(a) % 2**64))
        c.serve("ct = 0: every slot is 0", "9.5", {"error": None}, file=file, params={"t1_sq": 2**64})
