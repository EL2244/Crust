"""The four files of moulin-mpc."""
import functools
import numpy as np
from moulin import carries, crs, draws as dr, engine as E, ring as r, toss as ts
from moulin.encoding import pack
from moulin.field import P
from moulin.lin import Expr
from .tapes import Tape, long, nums, residues, show, tape, words

N = r.N
triples = lambda v: b"".join(int(x).to_bytes(24, "little", signed=True) for x in np.ravel(v))
U = lambda name, b, n=N: Tape(name).U(b, n)
S = lambda name, b, n=N: Tape(name).S(b, n)
Pm = lambda name, n=N: Tape(name).uniform(n, P)
R = lambda name, iota, n=N: residues(Tape(name), iota, n)


def single():
    out = []
    put = lambda n, v: out.append((n, show(v, -1)))
    put("slots", pack(r.slots(S("element", 50)), P))
    put("unslot", words(r.unslot(Pm("weights"))))
    x1 = R("x", 1)
    for b in (45, 51):
        put("top bits %d" % b, words(E.rnd(x1.ints() * 2**b, r.Q1) % 2**b))
    put("decode", pack(E.decode(U("sums", 46)[None], E.Layout(0, [(0, 0)], None), E.bt_of(3)), P))
    for k, bits in ((41, 77), (47, 71)):
        cut = E.rnd(R("x", 2).ints(), 2**k)
        put("cut %d" % k, E.pack_wide(cut, bits))
        put("uncut %d" % k, E.rns_pack(r.R.of(2, cut * 2**k % r.Q2)))
    ko = r.R.of(2, E.UPS * S("ko high", 44).astype(object) + S("ko low", 58).astype(object))
    put("over upsilon", words(E.rnd(ko.centred(), E.UPS)))
    put("over theta", words(E.rnd(R("x", 3).centred(), E.THETA)))
    put("near", triples([x + E.cmod(int(y) - x, P) for x, y in zip(x1.centred(), Pm("y"))]))
    seed = Tape("string").read(64)
    put("crs ct 0", E.rns_pack(crs.A(0)))
    put("crs ct 23", E.rns_pack(crs.A(23)))
    for k in ("ka", "ca", "cb", "cm"):
        put("crs " + k, E.rns_pack(crs.consts()[k]))
    put("crs ae", E.rns_pack(crs.U()))
    put("crs w 2", E.rns_pack(crs.V(2, seed)))
    put("crs w 2 keygen", E.rns_pack(crs.V(2, None)))
    sk, lk = r.R.of(1, S("sk", 5)), r.R.of(1, S("lk", 43))
    for j, j2 in ((1, 5), (23, 23)):
        p = E.Party(0, [1, 2], E.Layout(24, [(j, j2)], None), None, None)
        p.pub = dict(ct={k: R("ct %d" % k, 1) for k in (j, j2)}, ms=S("omega", 44))
        put("pair %d %d at place 1" % (j, j2), E.rns_pack(p.ds(0, sk, lk)))
        put("pair %d %d at place 0" % (j, j2), E.rns_pack(p.ds(0, sk, lk) + p.dp(0)))
    put("own product", triples(r.exact_product(S("phase 0", 48), S("phase 1", 48))))
    sid, total = Tape("rid").read(64), Tape("sum").read(64)
    ym = {k: S("ym %d" % k, b, 256) for k, b in ((1, 59), (2, 15), (3, 15))}
    v = {k: S("v %d" % k, b, n) for k, b, n in ((1, 48, 2 * N), (2, 5, 4 * N), (3, 5, 45056))}
    Pis = {k: ts.Pi(sid, total, k, len(v[k])) for k in v}
    for k in v:
        put("projection %d" % k, E.pack_signed(ym[k].astype(object) + E.matvec_pm(Pis[k], v[k]), E.PR_BITS[k]))
    Pb = E.Public.__new__(E.Public)
    Pb.Pis, Pb.bw, Pb._bwpi = Pis, [ts.bw(sid, total, c) for c in range(12)], {}
    for k in v:
        for c, x in enumerate(Pb.lifts(k, v[k]), 4 * k - 4):
            put("link %d" % c, E.rns_pack(x + Pb.lift_ym(c, ym[k])))
    ch = ts.challenge(sid, total)
    put("challenge", nums(ch))
    put("challenge times v 1", words(E.int_times_ch(ch, v[1].reshape(2, N)).astype(np.int64)))
    dk, a = Tape("draw").read(64), dr.a_
    put("draw small", nums(dr.small(dk, "x", 0, 16)))
    for name, form in (("nz", (16, 3 * a(16))), ("ym 1", (21, 4 * a(21))), ("ym 2", (5, 3 * a(5))), ("ym 3", (6,)), ("kd", (13, 3 * a(13))),
                       ("dr", (15, 2 * a(15))), ("masks", (3,)), ("wide", (13,)), ("lg", (51,))):
        put("draw " + name, nums(dr.chain(dk, "x", 1, 5, *form)))
    put("draw pm", triples(dr.chain(dk, "x", 2, N, 45)))
    put("draw key interval", nums(dr.interval(dk, "x", 4, 9, E.H_K)))
    put("draw lane interval", nums(dr.interval(dk, "x", 5, 9, E.H_L)))
    put("draw uniform", pack(dr.uniform(dk, "x", 6, N, P), P))
    put("draw residues", E.rns_pack(dr.uniform_rns(dk, "x", 8, N, 1)))
    p = E.Party(0, [1, 2], E.Layout(0, [], None), None, lambda step: dk)
    p.upload()
    put("draw lm", nums(np.ravel(np.array(p.lm, dtype=object))))
    return out


SID, total = bytes([7]) * 64, lambda k: bytes([k]) * 64
read = lambda xs, iota, shape: [E.rns_unpack(x, iota, shape) for x in xs]
add = lambda xs, iota, shape: functools.reduce(lambda a, b: a + b, read(xs, iota, shape))
ints = lambda xs, n, bits, off=0: sum(np.asarray(E.unpack_wide(x, n, bits), dtype=object) - off for x in xs)
head = lambda name, b: (name, long(b) + " " + b[:16].hex())


def fields(step, msgs):
    return [head("%splace %d field %d" % (step, i, k), f) for i, m in msgs for k, f in enumerate(m)]


def first_rounds(Party, fit, pads):
    """Rounds 1 to 3, with one party for each pad on Ko: the parties, the projections' matrices and the messages."""
    opened = [np.zeros(N, dtype=bool) for _ in range(3)]
    opened[2][5:100] = opened[2][200:300] = True
    lay, n = E.Layout(3, [(0, 1), (1, 2), (2, 2)], opened), len(pads)
    step = {1: "upload", 2: "key", 3: "multiply", "commit": "commit"}
    ps = [Party(i, range(1, n + 1), lay, None, lambda s, i=i: tape("%s %d" % (step[s], i)).read(64), fit) for i in range(n)]
    up = [p.upload() for p in ps]
    f = list(zip(*up))
    pub = dict(Ua=read(f[0], 3, (6, 1024)), Ka=add(f[4], 2, (N,)), Kb=add(f[5], 2, (N,)), Ub=add(f[6], 3, (32, 1024)), Ca=add(f[7], 3, (N,)),
               Cb=add(f[8], 3, (42, 128)), Cm=add(f[9], 1, (42, 128)), ct=[r.R.of(1, add(x, 4, (N,)).ints() * r.PRIMES[0]) for x in f[1:4]])
    for p in ps:
        p.read_upload(pub)
    key = [p.jointkey(pad) for p, pad in zip(ps, pads)]
    pub["Ko"] = r.R.of(2, ints(key, N, 77) * 2**41 % r.Q2)
    x = pub["Ko"].centred()
    ms = E.rnd(x, E.UPS)
    assert E.within(ms, n * E.B_KEY) and E.within(x - E.UPS * ms, n * E.B_KEY), "E1"
    pub["ms"] = ms.astype(np.int64)
    Pis = {k: ts.Pi(SID, total(1), k, size) for k, size in ((1, 3 * N), (2, 4 * N), (3, (12 * n + 32) * 1024))}
    return ps, Pis, up, [[x] for x in key], [p.multiply(Pis) for p in ps]


PAIRS = [(0, 1), (0, 2), (0, 3)]


def bare(Party, n, rest, fit):
    """The products at place 0 on zero secrets. Ciphertext 0 is 1, and rest gives the others from pair and mask."""
    dk = tape("mask 0").read(64)
    ct = [r.R.of(1, (np.arange(N) == 0).astype(np.int64))] + [r.R.of(1, rest(dk, p, dr.chain(dk, "pm", p, N, *fit.pm))) for p in range(3)]
    p = Party(0, range(1, n + 1), E.Layout(4, PAIRS, [np.zeros(N, dtype=bool)] * 3), None, lambda s: dk, fit)
    p.sk = p.lk = np.zeros(N, dtype=np.int64)
    p.ph, p.pub, p.project = np.zeros((4, N), dtype=np.int64), dict(ct=ct, ms=p.sk), lambda Pis: []
    return p.multiply(None)[0]


def steps(size):
    return np.where(np.arange(N) % 3 == 0, size, -size).astype(object)


def masks(fit):
    """Products two steps from the edge of their rounding, and pm itself."""
    def rest(dk, p, pm):
        d = ((r.unslot(dr.uniform(dk, "hm", p, N, P)) - pm) % P).astype(np.int64)
        return ((r.Q1 >> E.bt_of(2) + 1) + steps(2)) * P - pm - np.where(d > P // 2, d - P, d)
    return [head("products at the edge", bare(E.Party, 2, rest, fit)), head("mask of pair 2", triples(dr.chain(tape("mask 0").read(64), "pm", 2, N, *fit.pm)))]


def carried():
    ps, *_, sent = first_rounds(carries.Party, E.OTHER, [r.R.zeros(2, (N,))] * 3)
    out = []
    for i, p in enumerate(ps):
        out += fields("", [(i, sent[i])]) + [head("place %d kept" % i, pack(p.ps, P))]
    raw = tape("x").read(32 * N)
    x = np.array([int.from_bytes(raw[k:k + 32], "little") % r.Q1 for k in range(0, 32 * N, 32)], dtype=object)
    for T in (2, 17, 128):
        d = (T * x // r.Q1).astype(np.int64)
        out += [head("digits of %d" % T, carries.pack_digits(d, T)), head("slots of %d" % T, pack(carries.times_Q1(d), P))]
    return out + [head("digits at the edge", bare(carries.Party, 3, lambda dk, p, pm: r.Q1 // 6 + steps(3) - pm, E.OTHER))]


def long_run():
    return run(E.BLOCK)


def run(fit=E.OTHER):
    pad = residues(tape("pad"), 2)
    ps, Pis, *rounds = first_rounds(E.Party, fit, [pad, -pad])
    lay, pub, opened, out = ps[0].lay, ps[0].pub, ps[0].lay.opened, []
    put = lambda n, b: out.append(head(n, b))

    def sent(step, msgs):
        out.extend(fields(step + " ", enumerate(msgs)))
        return list(zip(*msgs))

    for i, p in enumerate(ps):
        put("shares of place %d" % i, pack(p.slot_shares(), P))
    f = [sent(step, msgs) for step, msgs in zip(("Upload", "JointKey", "Multiply"), rounds)][-1]
    bt = ps[0].bt
    vals, mine = E.hand_out(E.decode((ints(f[0], 3 * N, bt) % 2**bt).reshape(3, N), lay, bt), lay, 2)
    put("Multiply decoded 0", pack(vals, P))
    for i in (0, 1):
        put("Multiply decoded %d" % (i + 1), pack(np.concatenate([mine[i][k] for k in sorted(mine[i])]), P))
    pub["pr"] = {k: ints(f[k], 256, fit.pr_bits[k], 2**(fit.pr_bits[k] - 1)) for k in (1, 2, 3)}
    for i, p in enumerate(ps):
        p.read_multiply(pub["pr"], mine[i])
    at = np.array([0 * N + 3, 1 * N + 4, 3 * N + 9, 4 * N + 1, 5 * N + 150])
    five = sum(p.shares().ravel()[at] for p in ps) % P
    put("opened values", pack(five, P))
    Pb = E.Public(lay, [1, 2], None, pub, SID, total(1), total(2), [(Expr.var(5 * N + np.flatnonzero(opened[2])), vals), (Expr.var(at), five)], Pis)
    f = sent("Commit", [E.commit(p, Pb) for p in ps])
    claims = lambda xs: [add(x, E.modulus_of(c), (128,)) for c, x in enumerate(xs)]
    fm = dict(Ua=read(f[36], 3, (6, 1024)), Ub=add(f[37], 3, (32, 1024)), Ca=add(f[38], 3, (N,)), Cb=add(f[39], 3, (42, 128)),
              Ko=r.R.of(2, ints(f[40], N, 71) * 2**47 % r.Q2))
    ch = ts.challenge(SID, total(3))
    g = sent("Respond", [E.respond(p, ch) for p in ps])
    assert E.check(Pb, ch, claims(f[:36]), claims(f[41:]), fm, [(E.unpack_wide(x, 6144, 14) - 2**13).reshape(6, 1024) for x in g[0]], ints(g[1], N, 14, 2**13)), "the final check"
    return out + masks(fit)
