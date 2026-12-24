"""Cases for sections 3-7, the evaluation key of 9.1, 9.3-9.7 and the longest request of 10."""
from edge_run import *
from sylv.arith import norm2

label = lambda s, n=NH: hashlib.shake_256(s.encode()).digest(n)
LONG = lambda n: {"byte": "5a", "len": n}


class Cases(list):
    def __init__(self, B):
        self.B = B

    def add(self, name, spec, op, want, params=None, oracle=None, lenient=None, **args):
        """want: entries that the result must have. lenient: a context in which the missing check lets the case pass."""
        c = {"name": name, "spec": spec, "suite": self.B.P.name, "op": op}
        if params:
            c["params"] = {k: str(x) for k, x in params.items()}
        if oracle:
            c["oracle"] = oracle
        self.append(({**c, **args}, want, lenient))

    def session(self, name, spec, want, **kw):
        self.add(name, spec, "session", want, **{**self.B.s0, **kw})

    def serve(self, name, spec, want, **kw):
        self.add(name, spec, "blind_evaluate", want, **{"tag": self.B.s0["tag"], **kw})


def sections(check, d):
    rd = Reader(d)
    check(rd)
    return {n: (o, ln) for n, o, ln in rd.sections}


def z_norm(d, at, J, zb):
    return norm2(Reader(d[at[0]:]).unpack(J, zb, "")[0].astype(np.int64) - 2**(zb - 1))


def inputs(c):
    B, P = c.B, c.B.P
    bad, tag, ins = {"error": "InvalidInput"}, B.s0["tag"], B.s0["inputs"]
    c.session("input too long", "9.3", bad, inputs=ins[:-1] + [LONG(65535)])
    c.session("one input too few", "9.4", bad, inputs=ins[:-1])
    c.session("one input too many", "9.4", bad, inputs=ins + ins[:1])
    for t in ["00"] if P.tau == 1 else [LONG(65535)]:
        c.session("tag not allowed", "9.3", bad, tag=t)
        c.add("tag not allowed", "9.3", "evaluate", bad, tag=t, input="")
        c.serve("tag not allowed", "9.3", {"error": "InvalidRequest"}, tag=t)
    if P.tau == 2:
        c.session("longest tag and input", "9.3", {"restarts": []}, tag=LONG(65534), inputs=[LONG(65534)])
    last = B.inputs[-1]
    H = lambda x: [hash_rule(P.tg(H1), [B.key.kid, B.tag, last], x)]
    for name, x in (("0", 0), ("p", P.p), ("the largest multiple of p", 2**768 // P.p * P.p)):
        c.session("x = 0, hash output " + name, "9.3", {"why": "x = 0"}, oracle=H(x))
        c.add("x = 0, hash output " + name, "9.3", "evaluate", {"why": "x = 0"}, oracle=H(x), tag=tag, input=ins[-1])
    h = pr.TagLift(P, B.key.kid, B.tag)[0] if P.tau == 2 else 0
    k = (B.key.k[0] + h * B.key.k[-1]) % P.p
    c.session("z = 0 for the last input: the server answers, Finalize refuses", "9.5 9.6", {"restarts": [], "why": "order"}, oracle=H(P.p - k))
    c.add("z = 0", "9.7", "evaluate", {"why": "z = 0"}, oracle=H(P.p - k), tag=tag, input=ins[-1])
    x, head = pr.hash_input(P, B.key.kid, B.tag, last), B.sk[:2] + B.key.kid
    rest = enc(B.key.k[1]) if P.tau == 2 else b""
    ek = lambda z: head + enc((B.key.k[0] - k - x + z) % P.p) + rest
    ev = lambda name, spec, want, e: c.add(name, spec, "evaluate", want, ek=e.hex(), tag=tag, input=ins[-1])
    ev("z = 0 by the choice of ek", "9.7", {"why": "z = 0"}, ek(0))
    ev("z = 1", "9.7", {"output": HF(P.tg(H2), B.key.kid, B.tag, last, enc(1)).hex()}, ek(1))
    de, good = {"error": "DeserializeError"}, ek(5)
    ev("ek: every k_b = p - 1", "9.1", {"error": None}, head + enc(P.p - 1) * P.tau)
    ev("ek: every k_b = 0", "9.1", {"error": None}, head + enc(0) * P.tau)
    for b in range(P.tau):
        ev("ek: k_%d = p" % b, "3.2 9.1", de, good[:2 + NH + NP * b] + enc(P.p) + good[2 + NH + NP + NP * b:])
    for name, e in (("version", b"\2" + good[1:]), ("id", good[:1] + bytes([P.id % 5 + 1]) + good[2:]), ("short", good[:-1]),
                    ("long", good + b"\0"), ("length of the other tau", good + enc(1) if P.tau == 1 else good[:-NP]), ("empty", b"")):
        ev("ek: " + name, "9.1", de, e)
    out, no = pr.Evaluate(P, B.key, B.tag, last), {"valid": False}
    test = lambda name, want, o, **kw: c.add(name, "9.7", "verify", want, **{"tag": tag, "input": ins[-1], "output": o.hex(), **kw})
    test("the output", {"valid": True}, out)
    for name, o in (("first bit", bytes([out[0] ^ 1]) + out[1:]), ("last bit", out[:-1] + bytes([out[-1] ^ 128])), ("short", out[:-1]),
                    ("long", out + b"\0"), ("empty", b"")):
        test("another output: " + name, no, o)
    test("tag not allowed", no, out, tag="00" if P.tau == 1 else LONG(65535))
    test("input too long", no, out, input=LONG(65535))
    for name, x, z in (("x = 0", 0, k), ("z = 0", P.p - k, 0)):
        test(name + ", with the output that the formula gives", no, HF(P.tg(H2), B.key.kid, B.tag, last, enc(P.prf.chi(z))), oracle=H(x))


_tag = None


def _norms(tag):
    P, kid = _tag
    n = [norm2(P.prf.lift(HP(P.p, P.tg(TAG_HASH, i), kid, tag))) for i in range(65)]
    return n if n.count(min(n)) == 1 else None


def tags(c):
    global _tag
    B, P = c.B, c.B.P
    _tag, found = (P, B.key.kid), {}
    for base in range(0, 9600, 96):
        cand = [b"t%d" % i for i in range(base, base + 96)]
        for t, n in zip(cand, core.pool_map(_norms, cand)):
            if n:
                found.setdefault(n.index(min(n)), (t.hex(), min(n)))
        if {0, 63, 64} <= set(found):
            break
    t, n = found[0]
    c.add("norm equal to Fh2", "9.3", "tag_lift", {"try": 0}, {"fh_sq": n}, tag=t)
    c.add("norm one above Fh2", "9.3", "tag_lift", {"why": "TagLift"}, {"fh_sq": n - 1}, tag=t)
    t, n = found[63]
    c.add("only try 63 passes", "9.3", "tag_lift", {"try": 63}, {"fh_sq": n}, tag=t)
    c.session("only try 63 passes", "9.3", {"error": None}, params={"fh_sq": n}, tag=t)
    t, n = found[64]
    for op, kw in (("tag_lift", {}), ("evaluate", {"input": ""})):
        c.add("only a try 64 would pass", "9.3", op, {"why": "TagLift"}, {"fh_sq": n}, tag=t, **kw)
    c.session("only a try 64 would pass", "9.3", {"why": "TagLift"}, params={"fh_sq": n}, tag=t)
    c.serve("TagLift fails", "9.5", {"error": "InvalidRequest", "why": "TagLift"}, params={"fh_sq": 0})
    c.session("h = 0 is not special", "9.3", {"error": None, "finalize_error": None}, oracle=[hash_rule(P.tg(TAG_HASH, 0), [B.key.kid, B.tag], 0)])


def bounds(c):
    B, P = c.B, c.B.P
    sec, t = sections(lambda rd: pr.check_request(P, B.key, B.tag, B.req, rd), B.req), B.bt["attempts"][0]
    exact = {"t1_sq": z_norm(B.req, sec["z_0"], P.J[0], P.zb[0]), "t2_sq": z_norm(B.req, sec["z_1"], P.J[1], P.zb[1]),
             "b_sq": int(t["s_0_norm2"]), "w_sq": int(t["s_1_norm2"])}
    c.session("all four norms equal their bounds", "6.4 9.4(6)", {"request": blob(B.req)}, params=exact)
    for k, why in zip(exact, ("z_0", "z_1", "step 6", "step 6")):
        c.session("norm one above " + k, "6.4" if why[0] == "z" else "9.4(6)", {"first": why}, params={k: exact[k] - 1})
        if why[0] == "z":
            c.serve("norm one above " + k, "6.4", {"why": "norm of " + why}, params={k: exact[k] - 1})
    c.serve("the server does not use Bd and Wd", "7.3", {"error": None}, params={"b_sq": 0, "w_sq": 0})
    if P.name == "V192T":
        c.session("step 6 always fails", "9.4", {"error": "BlindError"}, params={"w_sq": 0})
    sigma, R0 = data(t["sigma"]), [rule(P.tg(SYS_CLIENT + CHAL, 1), [0])]
    Y = lambda a, vals: sparse(P.tg(X_Y), sigma, a, gauss_words((P.lad_y1, P.lad_y2)[a], vals))
    for a in range(2):
        half = 2**(P.zb[a] - 1)
        if digits((P.lad_y1, P.lad_y2)[a], half + 1, 255) is None:
            continue
        for name, y, why in (("-2^(zb-1)", -half, None), ("2^(zb-1) - 1", half - 1, None), ("2^(zb-1)", half, "z_%d" % a), ("-2^(zb-1) - 1", -half - 1, "z_%d" % a)):
            assert y * y < P.T2[a]
            c.session("R = 0 and z_%d[1] = %s" % (a, name), "6.4", {"first": why, "error": None}, oracle=R0 + Y(a, [0, y]))


def blinds(c):
    B, P = c.B, c.B.P
    t, tw = B.bt["attempts"][0], P.tg(X_W)
    sigma, La = data(t["sigma"]), len(P.lad_w) + 1
    if P.s == 1:
        c.session("w = t: gamma_0 = 0 with w not 0", "9.4(2)", {"restarts": ["gamma = 0"]}, oracle=sparse(tw, sigma, 0, gauss_words(P.lad_w, P.prf.t)))
    else:
        dummy = max(j for j, s in enumerate(t["src"]) if s is None)
        for name, j in (("slot 0", 0), ("a dummy slot", dummy), ("the last slot", P.S - 1)):
            g, col, i = j // (P.m * P.s), j // P.s % P.m, j % P.s
            lo, hi = (col * P.N + i) * La // 2, ((col * P.N + i + 1) * La + 1) // 2
            r = rule(tw, [0] * (hi - lo), sigma, g, 32 + lo, 32 + lo + P.N * La // 2, P.s * La // 2)
            c.session("gamma = 0 in %s only" % name, "9.4(2)", {"restarts": ["gamma = 0"]}, oracle=[r])
    x, lifted = [pr.hash_input(P, B.key.kid, B.tag, i) for i in B.inputs], pr.TagLift(P, B.key.kid, B.tag) if P.tau == 2 else (None, None)
    for i in range(99):  # attempts 31 and 32 succeed
        rnd = label("edge rnd %d" % i)
        seed = lambda a: H(P.tg(BLIND_SEED, a), HF(P.tg(BLIND_HEDGE), rnd, B.key.kid, B.tag, *B.inputs))
        try:
            [pr.blind_attempt(P, B.key, B.tag, x, lifted, seed(a), {}) for a in (31, 32)]
            break
        except core.Restart:
            pass
    else:
        raise AssertionError("no coins pass attempts 31 and 32")
    only = lambda a: [rule(tw, [0]), rule(tw, None, seed(a))]
    c.session("only attempt 31 has gamma != 0", "9.4", {"restarts": ["gamma = 0"] * 31, "error": None}, oracle=only(31), rnd=rnd.hex())
    c.session("only an attempt 32 would have gamma != 0", "9.4", {"error": "BlindError"}, oracle=only(32), rnd=rnd.hex())
    slow = [rule(P.tg(k), [2**64 - 1, 2**64 - 2], sigma, None, 40, 50) for k in (X_W, X_BETA, X_R, X_E, X_Y)]
    for sign in (0, 1):
        big = (2 * samplers.FAST[94] + sign) * (2**32 + 1)
        rules = [r for k in (X_W, X_BETA, X_R, X_E) for r in (rule(P.tg(k), [big], sigma), rule(P.tg(k), [2**64 - 1], sigma, None, 0, 40))]
        c.session("R = 0 and very large w, beta, r, e0, sign %d: step 6 decides with the real bounds" % sign, "5 9.4(6)", {"error": None, "finalize_error": None},
                  oracle=[rule(P.tg(SYS_CLIENT + CHAL, 1), [0])] + rules)
    c.session("20 pool draws in every Gauss call", "5", {"error": None}, oracle=slow)


def challenges(c):
    B, P = c.B, c.B.P
    C, t = P.client, B.bt["attempts"][0]
    h, sigma, ch, tq = [data(x) for x in t["h"]], data(t["sigma"]), lambda i: P.tg(C.sys + CHAL, i), P.tg(C.sys + QUERY)
    runs = {"the prover's coins": lambda n: unif_run(P, P.tg(C.sys + COINS), sigma, 0, C.nr * (C.l + 1) + (C.nt - C.nr) * C.D1, n),
            "Ch(0, 0)": lambda n: unif_run(P, ch(0), h[1], 0, C.eta * C.nq, n),
            "Ch(2, 0)": lambda n: unif_run(P, ch(2), h[3], 0, P.e * sum(P.J), n),
            "r_1": lambda n: unif_run(P, ch(3), h[4], 0, P.e, n),
            "r_nu": lambda n: unif_run(P, ch(2 + C.mu), h[3 + C.mu], 0, P.e, n),
            "Query": lambda n: query_run(tq, h[-1], t["nonce"], C, n)}
    c.session("255 rejections in each of " + ", ".join(runs), "3.3", {"request": blob(B.req)}, oracle=sum((f(255) for f in runs.values()), []))
    for name, f in runs.items():
        why = "Query" if name == "Query" else "Unif"
        c.session("256 rejections in " + name, "3.3 6", {"restarts": [why]}, oracle=f(256))
        if "coins" not in name:
            c.serve("256 rejections in " + name, "3.3 6", {"why": why}, oracle=f(256),
                    lenient=lambda why=why: patch(why, lenient_query if why == "Query" else lenient_unif))
    for j, nj in ((1, "1"), (C.mu, "nu")):
        for r, why in ((0, "r_j"), (1, "r_j"), (2, None), ("theta^(e-1)", None), ("1 + theta", None)):
            w = {"theta^(e-1)": [0] * (P.e - 1) + [1], "1 + theta": [1, 1] + [0] * (P.e - 2)}.get(r) or [r] + [0] * (P.e - 1)
            c.session("r_%s = %s" % (nj, r), "7.2(3)", {"first": why, "error": None}, oracle=[put(ch(2 + j), h[3 + j], 0, 0, w)])
    at, ws = sections(lambda rd: pr.check_request(P, B.key, B.tag, B.req, rd), B.req)["nonce"][0], query_words(tq, h[-1], t["nonce"], C)
    for n, want in ((2**32 - 1, {"response": blob(B.resp)}), (2**32, {"why": "nonce"}), (2**32 + t["nonce"], {"why": "nonce"}), (2**64 - 1, {"why": "nonce"})):
        c.serve("nonce %d with a passing stream" % n, "3.3", want, oracle=[put(tq, h[-1], n, 0, ws)], offset=at, xor=le64(n ^ t["nonce"]).hex(),
                lenient=want.get("why") and (lambda: patch("Query", lenient_query)))
    if P.name == "V192":
        for n, why in ((2**32 - 1, None), (2**32, "Grind")):
            c.session("only nonce %d passes" % n, "3.3", {"first": why, "error": None}, oracle=[rule(tq, [1], h[-1]), put(tq, h[-1], n, 0, ws)], slow=True)
    lg = C.D.bit_length() - 1
    near = [C.D - 1, 4, 3 + C.D, 4, 0, C.D - 2, 1 + (1 << 63)] + list(range(100, 100 + C.l - 6))
    c.session("adjacent and repeated positions", "3.3 6.5", {"restarts": []}, oracle=[put(tq, None, None, 1, near)])
    size = next(s for s in params.RAW["suites"] if s["name"] == P.name)["sizes"]["request_max"]
    far = [int(format(i, "0%db" % lg)[::-1], 2) for i in range(C.l)]
    c.session("longest request", "6.5 10", {"len": size}, oracle=[put(tq, None, None, 1, far)])
