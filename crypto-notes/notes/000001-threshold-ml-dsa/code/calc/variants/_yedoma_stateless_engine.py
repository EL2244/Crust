"""The engine and the program of Yedoma with no state (proofs/exact-stateless.md) at one holder, as functions of its store and a view.

It runs on _names_stateless.py: four holders, one leader, one slot. A node holds what a holder computes on one view. Nodes are kept across plays, in place of computing them again.
The small size has one polynomial of degree 64 in each part, with the same primes and bounds on z and on the low part. Slots, lines, digits, window and the tree for sorting are smaller. Signer and verifier admit 3 hints, where both admit 55 at full size.
"""
import hashlib

import exact_seeds_gates as XG
from _fips204 import pack
from _names_stateless import *

HOT = dict(LAGRANGE) | {2: np.array(XG.solve([[pow(k, i, p) for i in range(4)] for k in range(4)], p))}
def _bytes(x, out):
    t = type(x)
    if t is np.ndarray: out.append(b"a%s%r" % (x.dtype.str.encode(), x.shape)); out.append(x.tobytes())
    elif t is dict:
        out.append(b"d%d:" % len(x))
        for k, v in x.items(): _bytes(k, out); _bytes(v, out)
    elif t is list or t is tuple:
        out.append(b"l%d:" % len(x))
        for v in x: _bytes(v, out)
    else: x = x if t is bytes else repr(x).encode(); out.append(b"%s%d:" % (t.__name__.encode(), len(x))); out.append(x)
def flat(x):
    """A hash with one reading: kinds, names, counts and shapes stand in it."""
    out = []; _bytes(x, out); return hashlib.shake_256(b"".join(out)).digest(64)
def ball(ct, n):
    s, at, c = hashlib.shake_256(ct).digest(4096), 8, np.zeros(n, np.int64); signs = int.from_bytes(s[:8], "little")
    for i in range(n - 49, n):
        while s[at] % n > i: at += 1
        j = s[at] % n; at += 1; c[i] = c[j]; c[j] = 1 - 2 * (signs & 1); signs >>= 1
    return c
def turn(c, s, m):
    n = s.shape[-1]; ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., n - i:2 * n - i] for i in np.nonzero(c)[0]) % m
def small_sort(kind, n, J):
    w = 11 if kind == "w" else 10
    def make(c, near, pay):
        ok, sl = X.sort(c, near, [pay[w * i:w * i + w] for i in range(n)], J, 8, [2, 4], [J, J], None)
        return [[ok]] + [[x[0], ok] + x[2] for x in sl] + [x[1] for x in sl]
    return tape((n, n * w), make)
FULL = Box(name="full", n=256, k=6, l=5, J={"w": 26, "y": 20}, bits=(6, 5), sort=SORT, room=55)
SMALL = Box(name="small", n=64, k=1, l=1, J={"w": 3, "y": 2}, bits=(4, 2), sort={"w": small_sort("w", 64, 3), "y": small_sort("y", 64, 2)}, room=3)
SIZES = {"full": FULL, "small": SMALL}
VERSION = {"full": dict(omega=55, lines=1500, page=1800, digits=(98, 6), window=16, cap=8, last="bare"), "small": dict(omega=3, lines=80, page=80, digits=(11, 3), window=3, cap=4, last="bare")}
formatted = lambda m, ctx=b"": bytes([0, len(ctx)]) + ctx + m


class Public:
    """The public key and the standard's algorithms, at either size."""
    def __init__(u, size, rho, t):
        u.z, u.rho, u.t = SIZES[size], rho, t; u.t1, u.t0 = power2round(t); u.pk = rho + pack(u.t1, 10); u.tr = hashlib.shake_256(u.pk).digest(64)
        if size == "full": u.A = expand_a(rho)
        else: a = values(P, 64, None, rho); u.A = np.array([turn(np.eye(64, dtype=np.int64)[i], a, Q) for i in range(64)])
        u.nw, u.ny = u.z.n * u.z.k, u.z.n * u.z.l
    def mv(u, y): return intt(mat(u.A, ntt(y % Q))) if u.z is FULL else (y % Q) @ u.A % Q
    def mu(u, M): return hashlib.shake_256(u.tr + M).digest(64)
    def ball(u, ct): return sample_in_ball(ct) if u.z is FULL else ball(ct, u.z.n)
    def encode(u, ct, z, h):
        y, n = bytearray(u.z.room + u.z.k), 0
        for i, row in enumerate(h.reshape(u.z.k, -1)):
            for j in np.nonzero(row)[0]: y[n] = j; n += 1
            y[u.z.room + i] = n
        return ct + pack(G1 - z, 20) + bytes(y)
    def decode(u, sig, strict=True):
        z = G1 - word(np.unpackbits(np.frombuffer(sig[48:48 + u.ny * 5 // 2], np.uint8), bitorder="little").reshape(-1, 20).T); y, h, at = sig[48 + u.ny * 5 // 2:], np.zeros((u.z.k, u.z.n), bool), 0
        for i in range(u.z.k):
            end = y[u.z.room + i]
            if end < at or end > u.z.room or strict and any(y[x] >= y[x + 1] for x in range(at, end - 1)) or any(x >= u.z.n for x in y[at:end]): return None
            h[i, list(y[at:end])] = True; at = end
        return None if strict and any(y[at:u.z.room]) else (sig[:48], z.reshape(u.z.l, -1), h)
    def verify(u, sig, M, strict=True):
        if type(sig) is not bytes or len(sig) != 48 + u.ny * 5 // 2 + u.z.room + u.z.k or not (d := u.decode(sig, strict)): return False
        ct, z, h = d; r = (u.mv(z) - turn(u.ball(ct), u.t1 << 13, Q)) % Q; r1 = high_bits(r); r0 = centre(r - G * r1)
        return abs(z).max() < G1 - BETA and challenge(u.mu(M), np.where(h, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)) == ct
    def combine(u, ct, w1, z):
        z = centre(z.reshape(u.z.l, -1)); h = high_bits(u.mv(z) - turn(u.ball(ct), u.t1 << 13, Q)).ravel() != w1
        return u.encode(ct, z, h) if h.sum() <= u.z.room and abs(z).max() < G1 else b""
    def count(u, V, c, w1):
        """Sure places, places in doubt and c t0."""
        e = centre(turn(c, u.t0, Q).ravel()); lo, hi = hints(np.maximum(V - 1023, 197), e, w1), hints(np.minimum(V, G - 197), e, w1)
        return lo & hi, lo ^ hi, e


class Store:
    """All that one holder keeps."""
    def __init__(k, j, kid, profile, pub, seed, pairs, key, own):
        k.j, k.kid, k.profile, k.pub, k.seed, k.pairs, k.point, k.own = j, kid, profile, pub, seed, pairs, key, own
        k.N, k.f = profile["N"], profile["f"]; k.all = tuple(range(1, k.N + 1)); k.sets = list(combinations(k.all, k.f)); k.name = H(j, kid, flat(profile), pub.pk, flat([seed, pairs, vars(key)]), own)
    def pair(k, a, b): return k.pairs[b if a == k.j else a]
    def tag(k, *a): return b""      # tags are made by the holder


def chain(g, r, e): return H("chain", r, g, flat(e))
def fold_by(W, Xv, Yv, Zw, mask, coin):
    """Folds on wires. coin(i, X, Y, mask) gives the coin of level i."""
    plan = sizes(len(Xv))
    for i, b in enumerate(plan):
        Xv, Yv = (cut(W, v, b, int(np.prod(plan[i + 1:], dtype=int))) for v in (Xv, Yv)); mu = mask(i, 2 * b - 2); z = coin(i, Xv, Yv, mu)
        Zw, Xv, Yv = mix(W, z, np.concatenate([W.sub(Zw, W.total(mu[:b - 1])), mu])[:, None]), mix(W, z, Xv), mix(W, z, Yv)
    return Xv, Yv, Zw
def sent_part(W, st, Zs, parts):
    """Coins and the part of Delta that reads sent values only. parts lists the levels and x."""
    key, coins = H(st, W.name), []
    for e in parts[:-1]: key = H(key, e); coins.append(values(W, 1, None, key)); b = len(e) // 2 + 1; Zs = mix(W, coins[-1], np.concatenate([W.sub(Zs, W.total(e[:b - 1])), e])[:, None])
    if not parts: return dict(coins=[], S=Zs)
    th = values(W, 1, None, H(key, parts[-1])); return dict(coins=coins + [th], x=parts[-1], S=W.sub(W.zero(1), W.add(Zs, W.mul(th, parts[-1]))))
def weights_of(W, recs, st):
    w, at = tensor(W, sum(r.m for r in recs), H(st, W.name)), 0
    for r in recs: yield r, w[at:at + r.m]; at += r.m
def summed(W, recs, st, msgs): return W.total(np.concatenate([(W.mul if r.ring.whole else W.sc)(msgs[r.name], o) for r, o in weights_of(W, recs, st)] + [W.zero(1)]))


class Run(Proc):
    """A session, or the chain of a check. 'drop' holds the rules on forming that are left out, and 'met' collects those that the code reads."""
    met = set()
    def __init__(s, k, ver, drop, g, tag, cheat=None):
        s.k, s.j, s.f, s.ver, s.drop, s.V, s.V0, s.tag, s.cheat = k, k.j, k.f, ver, drop, g, g, tag, cheat or (lambda name, m: m)
        s.places, s.rows, s.sent, s.dealer, s.r, s.need, s.marks, s.facts, s.above, s.out, s.under = [], [], [], None, 0, set(), {}, [], [], None, b""
    def forms(s, rule): Run.met.add(rule); return rule not in s.drop
    CUT = {"mask": ("masks read the view", 1), "zero": ("zeros read the view", 1), "all": ("the zero of a check reads g(n)", 1), "factor": ("Lambda reads the digest", 1),
           "in": ("inputs read the digest", 1), "nu": ("nu reads the digest", 1), "line": ("sources read g0", 1), "vanish": ("omega reads sm", 2)}
    def piece(s, V, ring, lab, n):
        rule, at = s.CUT.get(lab[0], (None, 0)); left = {"mask": s.V0, "zero": s.V0, "all": s.under}      # with the rule left out, these still read their session or chain, or the digest g of the check
        if rule and not s.forms(rule): lab = lab[:at] + (lab[at][1] if type(lab[at]) is tuple else left.get(lab[0], b""),) + lab[at + 1:]
        return super().piece(V, ring, (s.k.kid * s.forms("kid in labels"), s.ver["name"] * s.forms("version in labels"), lab), n)
    def draw(s, ring, lab, n, owner=None, has=()):
        gone = {"row blind": "the blind B", "factor": "the factor Lambda", "blind": "the blinds Bv", "all": "the zero of a check", "vanish": "the mask omega", "acct": "masks of a prover"}.get(lab[0])
        if gone and not s.forms(gone): return ring.up(base(ring).at(np.int64(lab[0] in ("row blind", "factor", "blind")))).repeat(n, 0)
        return super().draw(ring, lab, n, owner, has)
    def gate(s, kind, ring, name, prods, lin, row=True, form=None, terms=None, need=()):
        box = super().gate(kind, ring, name, prods, lin, row, form, terms); rec, done = s.sent.pop(), box.done
        rec.name, rec.msg, rec.need = (s.tag, s.r + 1, name), box.msg, set(s.above) | set(need); s.need |= rec.need; box.x = lin
        box.done = lambda e: (done(e), s.sent.append(rec))
        return box
    def feed(s, e):
        if s.step == "deal": s.g = s.V; w = s.deal(e[0], s.specs, e[1]); s.dealer.digest = H("dealing", s.g, flat(e[1])); s.V = chain(s.g, 0, e); return s.go(w)
        places, s.places, s.need = s.places, [], set(); s.r += 1; s.V = chain(s.V, s.r, e)
        for b in places: b.done(e[b.name])
        s.go()
    def go(s, what=None):
        try: s.step = s.run.send(what) or "round"
        except StopIteration as end: s.step, s.out = "end", end.value
        except Stop as end: s.step, s.out = "stop", str(end)
    def check(s, name): s.marks[name] = Box(name=name, g=s.V, rows=s.rows, sent=s.sent, dealer=s.dealer, need=list(s.marks)); s.rows, s.sent, s.dealer = [], [], None
    def tested(s, name, boxes): s.marks[name] = Box(name=name, g=s.V, boxes=boxes, need=list(s.marks))

    def by_all(s): s.g = s.V; out = Proc.by_all(s); return s.mine
    def folds(s):
        s.g = s.V; cl = {W: c for W in RINGS if (c := s.claim(W))}; n = s.k.N
        def ring(W):
            before = s.V; e = yield from s.ring_fold(W, cl[W])
            at = s.V if s.forms("Bv reads the digest after E2") else s.early.get(W, before)
            b = np.concatenate([s.draw(W, ("blind", at, v * s.forms("a blind for each v"), W.name), 1) for v in s.k.all])
            box = s.gate("kept", W, ("Wv", W.name), [(b, np.repeat(e, n, 0))], W.zero(n), False); yield
            return box.v
        s.early = {}
        return dict(zip(cl, (yield from par(*[ring(W) for W in cl]))))
    def ring_fold(s, W, c):
        run = Proc.ring_fold(s, W, c)
        while True:
            try: next(run)
            except StopIteration as end: return end.value
            s.early[W] = s.V
            yield
    def wires(s, h, recs, st, W):
        """Left and right factors and the linear part of the rows of an account, on own points."""
        Xs, Ys, Zw = [], [], W.zero(1)
        for r, o in weights_of(W, recs, st):
            tm, n = W.mul if r.ring.whole else W.sc, len(r.lin); raw = ksc((1 << np.arange(n) % 5).astype(np.uint8), o[np.arange(n) // 5]) if r.ring is B else o
            for x, y in r.terms(raw): Xs.append(x); Ys.append(W.up(y))
            Zw = W.sub(Zw, W.total(tm(r.lin, raw)))
            for t, x in enumerate(r.rho()): Zw = W.sub(Zw, W.sc(base(W).power(base(W).at(h), t + 1), W.total(tm(x, o))))
        if not Xs: return None, None, Zw
        return np.concatenate(Xs + [s.draw(W, ("acct", h, st, W.name), 1)]), np.concatenate(Ys + [W.zero(1)]), Zw
    def prove(s, recs, st):
        out = {}
        for W in RINGS:
            if not (mine := [r for r in recs if r.ring.fam == W.fam]): continue
            Xv, Yv, Zw = s.wires(s.j, mine, st, W); parts, key = [], [H(st, W.name)]
            def coin(i, Xb, Yb, mu):
                parts.append(W.sub(np.concatenate([dot(W, node(W, Xb, m), node(W, Yb, m)) for m in range(1, len(mu) + 1)]), mu)); key[0] = H(key[0], parts[-1]); return values(W, 1, None, key[0])
            out[W.name] = [] if Xv is None else parts + [fold_by(W, Xv, Yv, Zw, lambda i, n: s.draw(W, ("acct", s.j, st, W.name, i), n), coin)[0]]
            if Xv is not None: out[W.name] = parts + out[W.name][-1:]
        return out
    def levels(s, h, recs, st): return {W.name: (lambda x: 0 if x is None else len(sizes(len(x))) + 1)(s.wires(h, m, st, W)[0]) for W in RINGS if (m := [r for r in recs if r.ring.fam == W.fam])}
    def delta(s, h, recs, st, rings):
        out = {}
        for W in RINGS:
            if not (mine := [r for r in recs if r.ring.fam == W.fam]): continue
            Xv, Yv, Zw = s.wires(h, mine, st, W); t = rings[W.name]
            if Xv is None: out[W.name] = W.add(Zw, t["S"]); continue
            Xv, Yv, Zw = fold_by(W, Xv, Yv, Zw, lambda i, n: s.draw(W, ("acct", h, st, W.name, i), n), lambda i, *_: t["coins"][i])
            out[W.name] = W.add(W.add(W.sub(W.mul(t["x"], Yv), Zw), W.mul(t["coins"][-1], Xv)), t["S"])
        return out


def fixed(s, mu, *at): return ("fixed", mu if s.forms("fixed lines read mu") else 0, *at)
def program(s, atts, gates):
    """A session. atts lists (mu, a), and gates (mu, n, page)."""
    u, key, v = s.k.pub, s.k.point, s.ver; z, nw, ny, LN, PG = u.z, u.nw, u.ny, v["lines"], v["page"]; J, (b0, b1), k0 = z.J, z.bits, len(atts)
    nd = v["digits"][0] * k0 + int(np.ceil(v["digits"][1] * k0**0.5))
    s.specs = ([(("y", i), P, LN, 1, fixed(s, mu, "nonce", a)) for i, (mu, a) in enumerate(atts)] + [(("gate", i), P, PG, 1, fixed(s, mu, "gate", n % 256, g % 256)) for i, (mu, n, g) in enumerate(gates)]
               + [(("x",), P, k0 * nw, 1, None), (("digit",), N_, nd, 1, None)] + [(("mask", t), N_, k0 * J[t], -1, None) for t in J])
    L = yield "deal"
    big = [L[x[0]] for x in s.specs[:k0 + len(gates)]]; play = lambda T, name, ins: T[0].play(s, name, ins, T[1])
    (m,), (dg,) = yield from par(play(ADD23, "add 23", np.concatenate([x.both() for x in big], 1)), play(ADD10, "add 10", L["digit",].both()))
    s.check("check A"); s.above = ["check A"]
    bare = lambda ring, name, x, row=True, need=(): s.gate("bare", ring, name, [], x, row, need=need)
    top = [bare(B, "h", m[20:].ravel(), False), bare(B, "tops", dg[6:].ravel(), False)]; yield
    s.tested("test 2", top); s.above = ["check A", "test 2"]
    h, tops = word(top[0].e.reshape(3, -1)), word(top[1].e.reshape(4, -1)); order = 1 if s.forms("order of lines") or k0 == 1 else -1
    keep = [np.nonzero(h[i * LN:(i + 1) * LN])[0][::order][:ny] + i * LN for i in range(k0)]; on = [i for i in range(k0) if len(keep[i]) == ny]; k = len(on)
    s.facts += [(("refused", *atts[i]), None, s.above[:]) for i in range(k0) if i not in on]
    kept = np.nonzero(tops)[0] if s.forms("low digits of kept lines only") else np.arange(nd); n2 = k * sum(J.values())
    if len(kept) < 2 * n2:
        if not s.forms("no fact from a void"): s.facts += [(("refused", *x), None, s.above[:]) for x in atts]
        raise Stop("void")
    d0, d1 = kept[0:2 * n2:2], kept[1:2 * n2:2]; keep = np.array([keep[i] for i in on], int).reshape(k, ny); res = np.concatenate([x.sum for x in big])
    kg = [(np.nonzero(h[at:at + PG])[0] if s.forms("digits of a gate at h > 0 only") else np.arange(PG)) + at for at in range(k0 * LN, len(h), PG)]
    mid = [bare(B, ("mid", i), m[10:20, x].ravel()) for i, x in enumerate(kg)]
    def gate_facts(): s.facts += [(("gate", *g), (x - k0 * LN - i * PG, (h[x] << 10) + word(b.e.reshape(10, -1))), s.above + ["check B"] * s.forms("gate after check B")) for i, (g, x, b) in enumerate(zip(gates, kg, mid))]
    if not k:
        yield
        s.check("check B"); return gate_facts()
    y = ((res[keep] + 8191 - (h[keep] << 20) - G1 + 1) % Q).reshape(k, z.l, -1); x = ((Q - 1) // 2 - 16 * u.mv(y)).ravel() % Q
    sel = lambda n: np.concatenate([np.arange(i * n, i * n + n) for i in on]); sx = sel(nw)
    D = bare(P, "D", (x - L["x",].sum[sx]) % Q); low = [bare(B, ("low digits", b), dg[b:6, d].ravel()) if b < 6 else None for b, d in ((b0, d0), (b1, d1))]
    yield
    lay = lambda a, at: a[:, at].transpose(2, 0, 1).reshape(-1, k)
    def powers(b, at, e):
        hh = tops[at] if e is None else word(e.e.reshape(6 - b, -1)) + (tops[at] << 6 - b); pw = [N_.zero(len(at)) + 1, (L["digit",].sum[at] + 3 - (hh << b)) % p]
        while len(pw) < 2**b:
            new = [s.gate("kept", N_, ("power", b, i), [(pw[len(pw) - 1], pw[i - len(pw) + 1])], N_.zero(len(at))) for i in range(len(pw), min(2 * len(pw) - 1, 2**b))]
            yield
            pw += [t.v for t in new]
        return dg[:b, at], np.array(pw).T @ HOT[b] % p
    def sort(t, near, pay):
        o = yield from play(z.sort[t], ("sort", t), np.concatenate([near, pay])); n = J[t]
        return Box(x=np.array(o[1:n + 1]).transpose(1, 2, 0).reshape(-1, k * n), place=np.array(o[n + 1:]).transpose(1, 2, 0).reshape(-1, k * n), ok=o[0][0])
    def rounding():
        full = np.zeros(k0 * nw, np.int64); full[sx] = D.e
        w1, nr, pw = yield from play(ROUND, "round", L["x",].both(full, 8191)[:, sx]); at = np.arange(k * nw).reshape(k, -1)
        return w1, (yield from sort("w", lay(nr, at), lay(pw, at)))
    def side():
        (nr,) = yield from play(FLAG, "flag", m[9:20, keep.ravel()]); at = np.arange(k * ny).reshape(k, -1)
        return (yield from sort("y", lay(nr, at), lay(np.concatenate([m[:9], m[19:20]])[:, keep.ravel()], at)))
    (w1, Sw), Sy, e0, e1 = yield from par(rounding(), side(), powers(b0, d0, low[0]), powers(b1, d1, low[1]))
    s.check("check B"); gate_facts(); S, at = {"w": Sw, "y": Sy}, {"w": slice(0, k * J["w"]), "y": slice(k * J["w"], None)}
    def tables(t):
        lam, lo, hi = yield from play(MASK[t], ("mask", t), np.concatenate([L["mask", t].both(-516 if t == "w" else -514)[:, sel(J[t])], S[t].x]))
        lam = lam[0].copy(); lam[::J[t]] ^= 1 ^ S[t].ok; S[t].lam, S[t].A, S[t].B = lam, hi.T, lo.T
    def fore():
        yield      # the tables start beside check B
        th = {t: [bare(B, ("theta", t, i), (a ^ e[0][:, at[t]]).ravel(), need=["check B"]) for i, (a, e) in enumerate(((S[t].place[:b0], e0), (S[t].place[b0:], e1)))] for t in S}
        top = bare(B, "w1", w1.ravel(), need=["check B"]); yield
        S["w1"] = word(top.e.reshape(4, k, -1)); c = [u.ball(challenge(atts[i][0], w)) for i, w in zip(on, S["w1"])]
        for t, pt in (("w", key.p2), ("y", key.p1)):
            E = np.repeat(np.array([turn(a, pt, p).reshape(-1, 2**b0) for a in c]), J[t], 0); hh = E.shape[1]
            hot = lambda d, b, w: np.take_along_axis(d[1][at[t]], np.arange(2**b) ^ word(w.e.reshape(b, -1))[:, None], 1)
            b, S[t].a = hot(e0, b0, th[t][0]), hot(e1, b1, th[t][1])[:, :hh]
            S[t].Y = s.gate("kept", N_, ("fetch", t), [(np.repeat(b[:, i], hh), E[:, :, i].ravel()) for i in range(2**b0)], N_.zero(len(E) * hh), need=["check B"],
                            terms=lambda w, E=E, b=b, hh=hh: [(np.einsum("jhd,jhi->jid", w.reshape(len(E), hh, -1), E).reshape(-1, DEG) % p, b.ravel())])
        yield
        s.check("check C")
        for t in "wy": Y = S[t].Y.v.reshape(S[t].a.shape); S[t].v = s.gate("open", N_, ("shift", t), [(S[t].a[:, i], Y[:, i]) for i in range(Y.shape[1])], L["mask", t].sum[sel(J[t])], need=["check B", "check C"])
        yield
    yield from par(fore(), tables("w"), tables("y")); s.above += ["check B", "check C"]
    def mark(t):
        T = (np.arange(34 * 32).reshape(1, 34, 32) + S[t].v.e[:, None, None] + 196) % p < 393; full, some = T.all(2), T.any(2) & ~T.all(2)
        a = np.argsort(~some, 1, kind="stable")[:, :3]; use, r = np.take_along_axis(some, a, 1), np.arange(len(T))
        return s.gate("kept" if s.forms("Mark is kept") else "open", B, ("mark", t), [(S[t].A[r, a[:, i]] * use[:, i], np.bitwise_xor.reduce(S[t].B * T[r, a[:, i]], 1)) for i in range(3)], S[t].lam ^ np.bitwise_xor.reduce(S[t].A * full, 1))
    mk = {t: mark(t) for t in "wy"}; yield
    s.check("check D"); s.above += ["check D"]
    mk = [bare(B, ("marks", t), mk[t].v, False) for t in "wy"]; yield
    s.tested("test 6", mk); s.above += ["test 6"]; bad = mk[0].e.reshape(k, -1).any(1) | mk[1].e.reshape(k, -1).any(1)
    s.facts += [(("refused", *atts[i]), None, s.above[:]) if b else (("passed", *atts[i]), (h[i * LN:(i + 1) * LN], w), s.above[:]) for i, b, w in zip(on, bad, S["w1"])]


class Node:
    """What a holder has on one view of a session or of the chain of a check."""
    all = {}
    def __init__(o, key, start, up, e, run):
        o.key, o.start, o.up, o.e, o.run, o.memo = key, start, up, e, run, {}
        o.g, o.r, o.step, o.out, o.places, o.need, o.marks, o.facts, o.dealer, o.sent = run.V, run.r, run.step, run.out, run.places[:], set(run.need), dict(run.marks), run.facts[:], run.dealer, run.sent[:]
        o.rows = run.rows[:]; Node.all[key, o.g] = o
    @staticmethod
    def root(key, g, start): return Node.all.get((key, g)) or Node(key, start, None, None, start())
    def trail(o): return o.up.trail() + [o.e] if o.up else []
    def next(o, e):
        if x := Node.all.get((o.key, chain(o.g, 0 if o.step == "deal" else o.r + 1, e))): return x
        run = o.run
        if run.V != o.g:
            run = o.start()
            for x in o.trail(): run.feed(x)
        run.feed(e); return Node(o.key, o.start, o, e, run)
    def once(o, name, make):
        if name not in o.memo: o.memo[name] = make()
        return o.memo[name]
    def tool(o):
        """A process that draws on this view."""
        s = Run(o.run.k, o.run.ver, o.run.drop, o.g, o.run.tag); s.r = o.r; return s
