"""Writes vectors/. Usage: python3 gen_vectors.py [--check]. Formats are in vectors/README.md."""
import hashlib
import json
import os
import sys
import numpy as np
from sylv import arith, client, core, hashing, keyproof, params, samplers, protocol as pr
from sylv.core import digest
from sylv.hashing import *
from test_ref import apply, mutations, raises

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "vectors")
files = {}
label = lambda s, n=NH: hashlib.shake_256(s.encode()).digest(n)
blob = lambda b: {"len": len(b), "sha256": digest(b)}
ints = lambda a: [int(x) for x in np.asarray(a).reshape(-1)]
strs = lambda a: [str(x) for x in ints(a)]
head = lambda a: {"first": strs(np.asarray(a).reshape(-1)[:8]), "sha256": digest(np.asarray(a))}
SEED = label("seed")


class Words(Stream):
    """A stream with given words."""

    def __init__(self, words):
        self.buf = b"".join(map(le64, words))

    def bytes(self, n):
        assert n <= len(self.buf)
        out, self.buf = self.buf[:n], self.buf[n:]
        return out


def used(st):
    return (136 * st.block - len(st.buf)) // 8


def fails(f, *args):
    try:
        return f(*args)
    except (SampleFail, DeserializeError):
        return "fail"


def common_primitives():
    P = params.load("V192")
    v = {}
    v["tg"] = [{"id": i, "kind": k, "index": x, "tag": le64(tg(i, k, x)).hex()}
               for i, k, x in [(1, 0, 0), (2, TAG_HASH, 63), (3, SYS_CLIENT + LEAF, 16384 + 5), (5, SYS_KEY + NODE, 2**32 - 1)]]
    t = tg(3, ABSORB + SYS_CLIENT, 2)
    v["H"] = [{"tag": le64(t).hex(), "m": m.hex(), "out": H(t, m).hex()} for m in (b"", label("m", 8), label("m", 128), label("m", 136), label("m", 400))]
    fields = [[], [b""], [b"", b""], [b"a"], [b"ab", b"c"], [b"a", b"bc"], [label("f", 200), b"", label("g", 75)]]
    v["HF_HP"] = [{"tag": le64(t).hex(), "fields": [f.hex() for f in fs], "HF": HF(t, *fs).hex(), "HP": enc(HP(P.p, t, *fs)).hex()} for fs in fields]
    v["Stream"] = [{"tag": le64(t).hex(), "seed": SEED.hex(), "sid": str(s), "first_40_words": Stream(t, SEED, s).bytes(320).hex()} for s in (0, 1, 2**64 - 1)]
    v["WideP"] = {"tag": le64(t).hex(), "seed": SEED.hex(), "sid": "0", "out": enc(WideP(Stream(t, SEED, 0), P.p)).hex()}
    v["Bin"] = [{"tag": le64(t).hex(), "seed": SEED.hex(), "sid": "1", "J": J, "c": c, **head(Bin(Stream(t, SEED, 1), J, c)),
                 "row_1_first": ints(Bin(Stream(t, SEED, 1), J, c)[1, :8])} for J, c in ((4, 8), (8, 24), (288, 2560))]
    v["Pack"] = []
    for n, b in ((1, 1), (3, 11), (64, 15), (7, 30), (17, 45), (5, 46), (2, 64)):
        x = Stream(t, SEED, b).words(n) >> U64(64 - b)
        v["Pack"].append({"b": b, "values": strs(x), "out": Pack(x, b).hex()})
    v["Unpack_fail"] = [{"b": 11, "n": 3, "in": "0000000002000000", "why": "bit 33 set"}, {"b": 45, "n": 2, "in": "00" * 8, "why": "missing word"}]
    for c in v["Unpack_fail"]:
        assert fails(Reader(bytes.fromhex(c["in"])).unpack, c["n"], c["b"], "") == "fail"
    v["enc"] = [{"in": enc(x).hex(), "valid": x < P.p} for x in (0, P.p - 1, P.p, 2**600 - 1)]
    v["T"] = [{"N": N, "u": u, "T": arith.T(params.COS, N, u)} for N in (256, 512) for u in (0, 1, 127, 128, 129, 255, 256, 257, 511, 512, 513, 1023, 1024, 130305)]
    v["tables"] = {"FAST": samplers.FAST, "SLOW_first": strs(np.array(samplers.SLOW[:4], object)), "SLOW_last": str(samplers.SLOW[-1]),
                   "FAST_sha256": digest(np.array(samplers.FAST)),
                   "SLOW_sha256_le128": digest(b"".join(x.to_bytes(16, "little") for x in samplers.SLOW))}
    t = tg(3, X_W)
    st = lambda s: Stream(t, SEED, s)
    base = {"tag": le64(t).hex(), "seed": SEED.hex()}
    slow = next(s for s in range(9999) if (st(s).words(32 + 2**16)[32:].view(np.uint32) >> 1 >= samplers.FAST[95]).any())
    v["Base"] = [{**base, "sid": str(s), "M": M, "uses_pool": s == slow, **head(samplers.Base(st(s), M))} for s, M in ((0, 1), (0, 33), (slow, 2**17))]
    # explicit words: pool entries on both sides of SLOW thresholds, FAST thresholds, 18 slow values
    us = [samplers.SLOW[j] - d for j in (0, 1, 50, 95, 96, 120, 253) for d in (0, 1)] + [0, 2**127 - 1]
    ws = [w for i, u in enumerate(us) for w in ((2 * u + i % 2) % 2**64, (2 * u) >> 64)]
    xs = [2 * (samplers.FAST[j] - d) + s for j in (0, 1, 94) for d in (0, 1) for s in (0, 1)] + [2 * samplers.FAST[95] - 1]
    xs += [2 * samplers.FAST[95] + i for i in range(17)] + [2**32 - 1, 7]
    ws += [xs[i] + (xs[i + 1] << 32) for i in range(0, len(xs), 2)]
    v["Base_words"] = {"words": b"".join(map(le64, ws)).hex(), "M": len(xs) - 1, "out": ints(samplers.Base(Words(ws), len(xs) - 1))}
    v["CBD2"] = [{**base, "sid": "2", "n": n, **head(samplers.CBD2(st(2), n))} for n in (5, 16, 1024)]
    v["Bits"] = [{**base, "sid": "3", "n": n, "out": ints(samplers.Bits(st(3), n))} for n in (39, 65)]
    v["Shuffle"] = [{**base, "sid": "4", "in": list(range(n)), "out": samplers.Shuffle(st(4), range(n))} for n in (1, 10, 225)]
    v["Query_small"] = []
    for gr, D, l in ((0, 16, 12), (3, 16, 16), (0, 4, 5)):
        n = Grind(t, SEED, gr)
        v["Query_small"].append({"tag": le64(t).hex(), "h": SEED.hex(), "gr": gr, "D": D, "l": l, "nonce": n, "out": fails(Query, t, SEED, n, gr, D, l)})
    return v


def suite_primitives(P):
    F, pf, v = P.F, P.prf, {}
    t = P.tg(X_A)
    base = {"tag": le64(t).hex(), "seed": SEED.hex()}
    st = Stream(t, SEED, 0)
    x = Unif(st, P.q, 20000)
    v["Unif"] = {**base, "sid": "0", "n": 20000, "words_read": used(st), **head(x)}
    bad, top = P.q, 0xFF << 56
    v["Unif_words"] = [{"words": d, "n": 2, "out": o if isinstance(o, str) else strs(o)} for d, w in (
        ("[q, q-1 + 0xff*2^56, 2^64-1, 0]", [bad, P.q - 1 + top, 2**64 - 1, 0]),
        ("[q x 255, 1, q x 255, 2]", [bad] * 255 + [1] + [bad] * 255 + [2]),
        ("[1, q x 256, 2]", [1] + [bad] * 256 + [2])) for o in [fails(Unif, Words(w), P.q, 2)]]
    v["NTT"] = [{"M": M, "input": "first M values of Unif", "root": str(F.root(M)), "pt_1": str(F.pt(M, 1)),
                 "ntt": head(F.ntt(x[:M])), "intt": head(F.intt(x[:M]))} for M in (P.key.k, P.N, 2048)]
    v["t_inverse_hat"] = head(P.tinv)
    a, b = tuple(ints(x[:P.e])), tuple(ints(x[P.e:2 * P.e]))
    v["K"] = {"a": strs(a), "b": strs(b), "a*b": strs(F.kmul(a, b)), "a^-1": strs(F.kinv(a))}
    edge = np.array([0, 1, P.q // 2, P.q // 2 + 1, P.q - 1] + ints(x[:3]), U64)
    v["Compress"] = []
    for w in (P.du, P.dv):
        e2 = np.append(edge, [U64(P.q // 2**(w + 1) + i) for i in (0, 1)] + [U64(P.q - P.q // 2**(w + 1) - i) for i in (0, 1)])
        y = np.array([0, 1, 2**(w - 1), 2**w - 1], U64)
        v["Compress"].append({"b": w, "x": strs(e2), "compress": strs(arith.Compress(e2, w, P.q)), "y": strs(y), "decompress": strs(arith.Decompress(y, w, P.q))})
    mus = [0, 1, P.p - 1, WideP(Stream(t, SEED, 1), P.p), pow(pf.tp[0], -1, P.p) * (P.p // 2) % P.p, pow(pf.tp[0], -1, P.p) * (P.p // 2 + 1) % P.p]
    le128 = lambda c: b"".join(u.to_bytes(16, "little") for u in c)
    v["Frac_Lift"] = [{"mu": enc(mu).hex(), "frac_0": "%032x" % pf.frac(mu)[0], "frac_sha256_le128": digest(le128(pf.frac(mu))),
                       "lift": head(pf.lift(mu)), "lift_norm2": arith.norm2(pf.lift(mu)), "chi": enc(pf.chi(mu)).hex()} for mu in mus]
    a = F.cent(x[:P.N])
    v["pi_slot"] = {"input": "cent of the first N values of Unif", "pi": [enc(pf.pi(s)).hex() for s in arith.slots(a, P.d)[:2]]}
    v["Gauss"] = [{**base, "sid": "7", "ladder": name, "n": 300, **head(samplers.Gauss(lad, Stream(t, SEED, 7), 300))}
                  for name, lad in [(n, getattr(P, n)) for n in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta")] + [("lad_g", P.key.lad_g)]]
    c = [0, 1, 2**127 - 1, 2**127, 2**128 - 1, 2**76 - 1, 2**76, 2**128 - 2**76] + pf.frac(mus[3])[:24]
    v["Coset"] = {**base, "sid": "8", "ladder": "lad_beta", "c": ["%032x" % u for u in c],
                  "out": ints(samplers.Coset(P.lad_beta, P.kappa_beta, c, Stream(t, SEED, 8)))}
    v["Query"] = []
    for C in (P.client, P.key):
        tq = P.tg(C.sys + QUERY)
        n = core.grind(tq, SEED, C.gr)
        v["Query"].append({"sys": C.sys, "h": SEED.hex(), "grind": n, "positions": Query(tq, SEED, n, C.gr, C.D, C.l),
                           "failing_nonces": [str(u) for u in (n + 2**32, n - 1 if n else n + 2**33)]})
    z = [pow(3, j + 1, P.p) for j in range(P.S)]
    v["fold"] = {"z_j": "3^(j+1) mod p", "out": [enc(pr.fold(P, u, z)).hex() for u in range(min(P.n_c, 2))]}
    v["derived"] = {"client": {k: getattr(P.client, k) for k in ("nr", "nt", "nq", "no", "D1", "mu")},
                    "client_c": client.lengths(P), "idx_first": client.reserved(P.client.mu)[1][:8],
                    "key": {**{k: getattr(P.key, k) for k in ("ne", "nr", "nt", "nq", "no", "D1", "DQ1", "ex", "sh", "bo")}, "nc": keyproof.count(P)},
                    "n_c": P.n_c}
    return v


def session(P, key, sec, tag, ins, rnd):
    tb, te = {}, {}
    req, st = pr.Blind(P, key, tag, ins, rnd, tb)
    resp = pr.BlindEvaluate(P, sec, tag, req, te)
    out = pr.Finalize(P, st, resp)
    assert out == [pr.Evaluate(P, sec, tag, i) for i in ins]
    v = {"tag": tag.hex(), "inputs": [i.hex() for i in ins], "rnd": rnd.hex(), "attempt_count": len(tb["attempts"]),
         "blind": tb, "request": blob(req), "evaluate": te, "response": resp.hex(), "outputs": [o.hex() for o in out]}
    return v, req, resp, st


def negatives(P, data, check, exc):
    rd = Reader(data)
    check(data, rd)
    out = [{"name": n, "offset": o, "xor": x.hex()} for n, o, x in mutations(P, data, rd.sections)]
    global _neg
    _neg = lambda d: raises(exc, check, d, None)
    why = core.pool_map(_run_neg, [apply(data, c["offset"], bytes.fromhex(c["xor"])) for c in out])
    for c, w in zip(out, why):
        c["first_failure"] = w
    for cut, add in ((1, b""), (8, b""), (NH, b""), (0, b"\0"), (0, bytes(8)), (0, bytes(NH))):
        out.append({"name": "length", "drop_last": cut, "append": add.hex(), "first_failure": _neg(data[:len(data) - cut] + add)})
    merged = []
    for n, o, ln in rd.sections:
        if merged and merged[-1][0] == n == "sibling":
            merged[-1][2] += ln
        else:
            merged.append([n, o, ln])
    return {"sections": merged, "reject": out}


def _run_neg(d):
    return _neg(d)


class patched:
    def __init__(self, mod, name, new):
        self.a = (mod, name, new, getattr(mod, name))

    def __enter__(self):
        setattr(*self.a[:3])

    def __exit__(self, *_):
        setattr(self.a[0], self.a[1], self.a[3])


def crafted(P, pk, key, sec):
    """Whole messages whose transcript is consistent, so that exactly one check decides. V192 only."""
    out, x = [], [pr.hash_input(P, key.kid, b"", b"crafted")]

    def attempt(ok=lambda r: True, prover=P, tries=4999, **kw):
        for s in range(tries):
            try:
                req = pr.blind_attempt(prover, key, b"", x, (None, None), label("crafted %d" % s), {}, **kw)[0]
            except core.Restart:
                continue
            if ok(req):
                return req

    def verdict(req):
        try:
            return "accept", pr.BlindEvaluate(P, sec, b"", req).hex()
        except pr.InvalidRequest as ex:
            return "reject", str(ex)

    def add(name, req, want):
        got = verdict(req)
        assert want in (got[0], got[1], got[1][:2 * NP]), (name, got)
        files["bin/V192-request-%s.bin" % name] = req
        out.append({"file": "bin/V192-request-%s.bin" % name, "verdict": got[0], ("response" if got[0] == "accept" else "only_failure"): got[1]})

    for a in (0, 1):
        loose = params.load(P.name)
        loose.T2 = tuple(4 * t if i == a else t for i, t in enumerate(P.T2))

        def wide(k):  # e0 or w times k/2
            def f(c):
                v = c.w if a else c.e0
                v[:] = v * k // 2
            return f
        reqs = (attempt(lambda r: verdict(r)[0] == "reject", loose, 1, cheat=wide(k)) for k in range(3, 99))
        add("norm-z%d" % a, next(r for r in reqs if r), "norm of z_%d" % a)

    def tamper(W):
        W[0, 0] = (W[0, 0] + U64(1)) % P.F.Q
    add("false-witness", attempt(tamper=tamper), "sumcheck")

    part, size = next(x for x in (("C", P.client.eta * P.client.D1), ("columns", P.client.l * P.client.no), ("sumcheck_1", 2 * P.e)) if x[1] * P.qb % 64)

    def pad(v, b):
        m = Pack(v, b)
        return m[:-1] + bytes([m[-1] | 0x80]) if np.size(v) == size else m
    with patched(core, "Pack", pad), patched(client, "Pack", pad):
        add("padding-" + part, attempt(), "padding bit set: " + part)

    def plus_q(size):
        def f(v, b):
            v = np.array(v, U64).reshape(-1)
            small = np.flatnonzero(v < U64(2**P.qb - P.q))
            if len(v) == size and b == P.qb:
                if not len(small):
                    raise core.Restart
                v[small[0]] += P.F.Q
            return Pack(v, b)
        return f
    with patched(core, "Pack", plus_q(P.client.eta * P.client.D1)):
        add("plus-q-C", attempt(), "value out of range: C")
    with patched(core, "Pack", plus_q(P.client.l * P.client.no)):
        add("plus-q-columns", attempt(), "value out of range: columns")

    def second(tag, h, gr):
        return [n for n in range(Grind(tag, h, gr) + 1, 2**22) if Stream(tag, h, n).word() % 2**gr == 0][0]
    with patched(core, "grind", second):
        add("second-nonce", attempt(), "accept")
    with patched(core, "grind", lambda tag, h, gr: 0), patched(core, "Query", lambda tag, h, n, gr, D, l: Query(tag, h, n, 0, D, l)):
        req = attempt(lambda r: verdict(r)[0] == "accept")
    add("no-grinding", req, "grinding")

    def zero(w):
        w.w[:] = 0
        w.beta[:] = 0
    add("zero-value", attempt(cheat=zero), enc(0).hex())

    cert, K = keyproof.certificate(P, sec.elements), P.key
    y = P.F.of(samplers.Gauss(K.lad_g, Stream(P.tg(X_GUARD), sec.sigma, 0), K.Jg))

    def add_key(name, proof, want):
        bad = pk[:2] + sec.body + proof
        assert raises(pr.InvalidKey, pr.ValidateKey, P, bad) == want
        files["bin/V192-pk-%s.bin" % name] = bad
        out.append({"file": "bin/V192-pk-%s.bin" % name, "verdict": "reject", "only_failure": want})

    def nonbit(W):  # b_0 + 2, b_1 - 1 keeps every linear constraint
        W[K.bo], W[K.bo + 1] = W[K.bo] + U64(2), (W[K.bo + 1] + P.F.Q - U64(1)) % P.F.Q
    add_key("non-bit", keyproof.prove(P, sec, sec.elements, cert, y, sec.sigma, {}, nonbit), "hs(Q)")
    loose = params.load(P.name)
    loose.key.Tg2 *= 4
    scale = next(s for s in range(1, 99) if arith.norm2(P.F.cent(y) * s // 8) > 1.2 * K.Tg2)
    add_key("norm-z0", keyproof.prove(loose, sec, sec.elements, cert, P.F.of(P.F.cent(y) * scale // 8), sec.sigma, {}), "norm of z_0")
    return out


def _keygen(i):
    t = {}
    pk, sk = pr.KeyGen(_P, label("key %s %d" % (_P.name, i)), t)
    return {"seed": sk[2:2 + NH].hex(), "attempt": t["attempt"], "restarts": t["restarts"], "pk": blob(pk), "kid": sk[3 + 2 * NH:].hex()}


def _fails_k1(i):
    key = pr.key_material(_P, label("key %s %d" % (_P.name, i)), 0)
    return keyproof.certificate(_P, key.elements) is None


def suite(name):
    global _P
    P = _P = params.load(name)
    failing = [i for i, bad in enumerate(core.pool_map(_fails_k1, range(480))) if bad]
    keys = core.pool_map(_keygen, failing[:1] + list(range(5)))
    main = next(k for k in keys if k["restarts"])
    more, seen = [], set()
    for k in keys:
        kinds = set(k["restarts"]) or {"none"}
        if not kinds <= seen:
            seen |= kinds
            more.append(k)
    tk = {}
    pk, sk = pr.KeyGen(P, bytes.fromhex(main["seed"]), tk)
    key, sec = pr.ValidateKey(P, pk), pr.load_sk(P, sk)
    v = {"suite": name, "id": P.id, "pd": P.pd.hex(), "primitives": suite_primitives(P),
         "key": {"seed": main["seed"], "attempt": tk["attempt"], "pk": blob(pk), "kid": key.kid.hex(), "sk": sk.hex(),
                 "ek": pr.export_ek(P, sec).hex(), "trace": tk},
         "more_keys": more, "key_negative": negatives(P, pk, lambda d, rd: pr.ValidateKey(P, d, rd), pr.InvalidKey)}
    master = label("master", 64)
    v["derive_seed"] = {"master": master.hex(), "info": b"info".hex(), "seed": pr.derive_seed(P, master, b"info").hex()}

    tags = [b""] * 3
    if P.tau == 2:
        def tries(tag):
            t = {}
            pr.TagLift(P, key.kid, tag, t)
            return t["tag_try"]
        tags = [b"tag", b"", next((t for t in (b"tag %d" % i for i in range(999)) if tries(t)), b"tag 0")]
    ins = [[b"input %d" % i for i in range(P.n_main)], [b""] * P.n_main, [label("in %d" % (i % 5), 7 * i + 200) for i in range(P.n_main)]]
    first, req, resp, st = session(P, key, sec, tags[0], ins[0], label("rnd 0"))
    v["sessions"] = [first, session(P, key, sec, tags[1], ins[1], label("rnd 1"))[0]]
    v["sessions"].append(session(P, key, sec, tags[2], ins[2], label("rnd 2"))[0])
    v["request_negative"] = {"session": 0, **negatives(P, req, lambda d, rd: pr.check_request(P, sec, tags[0], d, rd), pr.InvalidRequest)}
    v["request_negative"]["wrong_tag"] = (tags[0] + b"x").hex()
    raises(pr.InvalidRequest, pr.BlindEvaluate, P, sec, tags[0] + b"x", req)

    y0 = dec(P.p, resp[:NP])
    bad = [("y_0 = p", enc(P.p)), ("y_0 + p", enc(y0 + P.p)), ("y_0 = 0", enc(0)), ("y_0 outside the subgroup", enc(2 * y0 % P.p)),
           ("-y_0", enc(P.p - y0))]
    if P.mode != params.PLAIN:
        bad.append(("y_0 chi(2)", enc(y0 * P.prf.chi(2) % P.p)))
    neg = [{"name": n, "offset": 0, "xor": bytes(a ^ b for a, b in zip(d, resp)).hex()} for n, d in bad]
    neg.append({"name": "last byte", "offset": len(resp) - 1, "xor": "01"})
    for c in neg:
        raises(pr.VerifyError, pr.Finalize, P, st, apply(resp, c["offset"], bytes.fromhex(c["xor"])))
    for cut, add in ((1, b""), (0, b"\0")):
        raises(pr.VerifyError, pr.Finalize, P, st, resp[:len(resp) - cut] + add)
        neg.append({"name": "length", "drop_last": cut, "append": add.hex()})
    v["response_negative"] = {"session": 0, "reject": neg}
    v["evaluate"] = [{"tag": tags[0].hex(), "input_byte": "5a", "input_len": 65534, "output": pr.Evaluate(P, sec, tags[0], b"\x5a" * 65534).hex()},
                     {"tag": tags[0].hex(), "input_byte": "5a", "input_len": 65535, "error": raises(pr.InvalidInput, pr.Evaluate, P, sec, tags[0], b"\x5a" * 65535) and "InvalidInput"}]
    v["sk_negative"] = [{"name": n, "offset": o, "xor": "01"} for n, o in (("version", 0), ("id", 1), ("seed", 2), ("a", 2 + NH), ("d_proof", 3 + NH), ("kid", 2 + 3 * NH))]
    for c in v["sk_negative"]:
        raises(DeserializeError, pr.load_sk, P, apply(sk, c["offset"], b"\x01"))

    if name == "V192":
        files["bin/V192-pk.bin"], files["bin/V192-request-0.bin"] = pk, req
        v["crafted"] = crafted(P, pk, key, sec)
    return v


def dump(v):
    """JSON with a line for each entry of a dict over 150 characters long (three levels deep) and of a list of dicts or lists (four levels)."""
    def at(x, depth):
        pad = " " * (depth + 1)
        if isinstance(x, dict) and depth < 3 and len(json.dumps(x)) > 150:
            return "{\n" + ",\n".join(pad + json.dumps(k) + ": " + at(y, depth + 1) for k, y in x.items()) + "}"
        if isinstance(x, list) and depth < 4 and x and isinstance(x[0], (dict, list)):
            return "[\n" + ",\n".join(pad + at(y, depth + 1) for y in x) + "]"
        return json.dumps(x)
    return (at(v, 0) + "\n").encode()


made = set()


def flush():
    for f, data in files.items():
        path = os.path.join(OUT, f)
        if "--check" in sys.argv:
            assert open(path, "rb").read() == data, f
        else:
            open(path, "wb").write(data)
    made.update(files)
    files.clear()


if __name__ == "__main__":
    os.makedirs(os.path.join(OUT, "bin"), exist_ok=True)
    files["primitives.json"] = dump(common_primitives())
    for name in params.NAMES:
        flush()
        files[name + ".json"] = dump(suite(name))
        print(name, flush=True)
    import gen_edge
    gen_edge.build(files)
    flush()
    left = {"bin/" + f for f in os.listdir(os.path.join(OUT, "bin"))} | {f for f in os.listdir(OUT) if f.endswith(".json")}
    assert left == made, sorted(left ^ made)
