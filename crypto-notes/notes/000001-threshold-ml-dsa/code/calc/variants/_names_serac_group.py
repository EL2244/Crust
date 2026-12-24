"""The parties of Serac with names, for names_serac_toy.py. Batches of gates are ideal, and all that a signer sends is real."""
from _names_serac import *

TB = {"__name__": "table"}
exec((Path(__file__).resolve().parent / "moulin_cores_table.py").read_text().split('print("1. The key test')[0], TB)
ps, G1, G2, K, r, MASKS, M2, GMAX, inv16 = SETS[65], 2**19, 261888, 480, 11, 4, 16 * 196 + 64, 1700, pow(16, -1, Q)
STEP, OM = K * q / R17, (q - 1) >> r
CIRCLE = R17 / (9 * STEP); LEVEL, GAIN = int(np.ceil(9.05 * 843 / (3 * STEP) / CIRCLE * 2**41)), 330 * 2**16 // K
MASS = np.array([TB["table"](60)[0][abs(v)] / (1 + (v != 0)) / 2.0**65 for v in range(-31, 32)])
TW = np.exp(1j * np.pi * np.arange(256) / 256)
star = lambda x, s: np.rint((np.fft.ifft((np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()).sum(0)) * TW.conj()).real).astype(np.int64)
near = lambda v: (P >> 17) * v.astype(object) + (v + 2**16 >> 17)
number = lambda bits: (bits.reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0)
def divide(v, c):
    """The polynomials s with c s = v modulo q."""
    ch = ntt(c % q, ZETAS); inv = np.array([pow(int(a), -1, q) if a else 0 for a in ch])
    return centred(np.concatenate([intt(ntt(v[i:i + 256] % q, ZETAS) * inv % q, ZETAS) for i in range(0, len(v), 256)]))


class Group(Seeds):
    def __init__(g, N, f, seed):
        super().__init__(N, f, seed); rng = g.rng; g.T, g.kid, g.mem, g.free = 2 * f + 1, rng.bytes(32), {j: {} for j in g.all}, []
        while True:
            g.s1 = rng.integers(-4, 5, 1280); gam = star(g.s1, g.s1)
            if gam[0] <= 9125 and (gam[1:128]**2).sum() <= 10212485: break
        g.s2, rho = rng.integers(-4, 5, 1536), rng.bytes(32); g.A = expand_a(ps, rho); g.t = (g.mv(g.s1) + g.s2) % q; g.t1 = power2round(g.t)[0]; g.pk = pk_encode(rho, g.t1)
        g.k1, g.k2, g.kG = g.deal(Fq, g.s1), g.deal(Fq, g.s2), g.deal(FP, gam)
        g.sd = ((1.7 * STEP**2 + 32 * 1183**2) / (f + 1))**.5, 1200 / (f + 1)**.5
    def mv(g, v): return mat_vec(g.A, v % q, ZETAS)

    # ---- items, from ideal batches
    def item(g, M, kind, **wires):
        g.count += 1; it = Box(name=(kind, g.count), holders=tuple(M), **wires)
        for j in M: g.mem[j][it.name] = Box(state="free", started=None, att=None)
        return it
    def core(g, M): g.count += 1; return g.item(M, "core", xi=Box(ring=Fq, label=("core", g.count), n=768, conv=None, e=0))
    def nonce(g, M):
        x = g.rng.choice(63, 1280, p=MASS / MASS.sum()) - 31; g.count += 1; lab = ("r", g.count); rU = lambda k: piece(k, RR, 256, False, lab)[:, 0]
        e = (star(x, g.s1) - sum(map(rU, g.seeds.values()))) % R17
        return g.item(M, "nonce", x=g.deal(RR, x), u=Box(ring=FP, label=lab, n=256, conv=lambda k: near(rU(k)) % P, e=near(e) % P), value=x)
    def kit(g, M, coin=1):
        g.count += 1; w = Box(ring=FP, label=("kit", g.count), n=1, conv=None, e=0); E = int(coin * g.rng.exponential() * 2**41 / CIRCLE)
        E = E if E < 2**40 else 2**40 + int(g.rng.integers(2**29)); o = sum((int(piece(k, FP, 1, False, w.label)[0]) << 41) // P for k in g.seeds.values()) + E
        return g.item(M, "kit", r=w, cell=g.deal(B, np.arange(64) == o % 2**41 >> 35))

    # ---- a batch of attempts
    def join(g, j, M, S, plan):
        names = [it.name for row in plan for it in row]
        if not (len(set(S)) == len(S) == g.T and set(S) <= set(M) <= set(g.all) and len(set(M)) == len(M)) and "test of S" not in g.drop: raise Refuse("set of signers")
        if len(set(names)) < len(names) and "one attempt for an item" not in g.drop: raise Refuse("an item twice")
        for name in names:
            s = g.mem[j].get(name)
            if s is None or s.state not in ("free", "bound"): raise Refuse("item")
            if s.started and not set(s.started) <= set(M) and "rule on S" not in g.drop: raise Refuse("set of a started attempt")
        for name in names:
            s = g.mem[j][name]
            if s.att in g.mem[j]: g.mem[j][s.att].state = "closed"
            s.state = "locked"
    def share(g, ev, a): return RR.mul(lag(RR, 0, ev.j, a.S), K * ev.wire(a.nonce.x) % R17)[:, 0]
    def kappa(g, ev, a, j): return ev.own(B, ("noise", a.name, j), KEY, (j,))
    def dither(g, ev, a, j): return ev.own(B, ("dither", a.name, j), 6144, (j,), False)
    def cover(g, ev, a, j, i): return ev.own(Fq, ("cover", a.name[1], j, i), 1280, (j,))
    def padkey(g, ev, a, j, l): return g.pair(ev, j, l, ("padkey", a.name))
    def noise(g, a, j, kappa, share):
        rng = np.random.default_rng(words(4, "private", kappa, a.name, j))
        return (q * share + np.rint(rng.normal(0, R17 * g.sd[0], 1280)).astype(np.int64) + 2**16 >> 17) % q, np.rint(rng.normal(0, g.sd[1], 1536)).astype(np.int64)
    def xi(g, ev, a): return np.concatenate([ev.wire(c.xi) for c in a.core])
    def rest(g, a, j, y, yp, u, key): return (g.mv(y) + yp + u * inv16 + g.pad(j, a.S, Fq, 1536, ("term", a.name), key) + G2 * (j == a.S[0])) % q
    def enter(g, j, a):
        ev = g.me(j); rec = g.mem[j][a.name] = Box(state="new", a=g.share(ev, a), kappa=g.kappa(ev, a, j), keys={l: g.padkey(ev, a, j, l) for l in a.S if l != j})
        rec.u = number(g.dither(ev, a, j)) if j in a.S[:g.f + 1] else np.zeros(1536, np.int64)
        rec.y, yp = g.say(j, "noise", g.noise(a, j, rec.kappa, rec.a), top="any", att=a)      # noise, term and lists are inner values, in any range
        rec.d = g.say(j, "term", (g.rest(a, j, rec.y, yp, rec.u, lambda _, l: rec.keys[l]) - lag(Fq, 0, j, a.S) * g.xi(ev, a) % q * inv16) % q, Fq.zero(1536), "any", att=a)
        rec.lists = g.say(j, "lists", [(rec.y - g.cover(ev, a, j, i)) % q for i in range(MASKS)], [Fq.zero(1280)] * MASKS, "any", att=a)
        rec.salts, rec.token = [g.rng.bytes(32) for _ in range(MASKS)], g.rng.bytes(32)
        rec.void = g.say(j, "void", bool((rec.d == q - 1).any()), True, att=a)      # a signer that notes void sends zeros for its cells
        return Box(cells=g.say(j, "cells", rec.d // OM * (not rec.void), Fq.zero(1536), 2**r, att=a), void=rec.void, token=H("token", a.name, j, rec.token),
                   seals=[H("list", a.name, j, i, rec.salts[i], rec.lists[i]) for i in range(MASKS)])
    def batch(g, M, S, plan, salts=None):
        rid = H("name", g.kid, M, S, [[it.name for it in row] for row in plan], salts or [g.rng.bytes(32) for _ in M], b"" if "fresh bytes" in g.drop else g.rng.bytes(32))
        for j in M:
            if j not in g.cheat: g.join(j, M, S, plan)
        out, ideal = [], Ev(g, 0, 0)
        for j in S: g.mem[j]["used", rid] = set()
        for i, row in enumerate(plan):
            a = Box(name=("att", rid, i), S=S, M=M, core=row[:2], nonce=row[2], spent=set(), started=False, msgs={}); a.notes = {j: g.enter(j, a) for j in S}
            a.J = (sum(n.cells for n in a.notes.values()) + g.T // 2 + 2 >> 2 << 2) % 2**r; a.void = any(n.void for n in a.notes.values())
            U = sum(number(g.dither(ideal, a, j)) for j in S[:g.f + 1]); w1 = (U - (g.xi(ideal, a) + 16 * OM * a.J) % q) % 16      # the rounding of the ideal step, with the true lift
            a.W = g.deal(B, ((w1 - (a.J >> r - 4)) % 16 >> np.arange(4)[:, None] & 1).ravel()); out.append(a)
        last = H(rid, [[a.J, {j: (n.void, n.token, n.seals) for j, n in a.notes.items()}] for a in out])
        for a in out:
            a.g = last
            for j in M:
                for it in a.core + (a.nonce,): s = g.mem[j].setdefault(it.name, Box()); s.state, s.att, s.started = "dropped" if a.void and it is not a.nonce else "bound", a.name, None
            for j in S: g.mem[j][a.name].state = "void" if a.void else "ready"
        return out

    # ---- after the message
    def blocks(g, a, s):
        ends, T = [768 * b // g.T for b in range(g.T + 1)], g.T
        return [(b, 768 * s + np.arange(ends[b], ends[b + 1]), tuple(sorted(a.S[(b + i) % T] for i in range(T // 2 + 1)))) for b in range(T)]
    def Wb(g, ev, a, at): return ev.wire(a.W).reshape(4, -1)[:, at].ravel()
    def psi(g, ev, a, c): return (g.xi(ev, a) + 16 * OM * a.J - 16 * times(c, ev.wire(g.k2))) % q
    def number_D(g, ev, a, v): return (FP.up(v.c) @ ev.wire(a.nonce.u) + GAIN * (FP.up(star(v.c, v.c)) @ ev.wire(g.kG)) + ev.wire(v.kit.r)) % P
    def step(g, j, a, before, after):
        rec = g.mem[j][a.name]
        if rec.state not in before and j not in g.cheat: raise Refuse("state " + rec.state)
        rec.state = after; return rec
    def bound(g, j, a, items):
        mine = [g.mem[j].get(it.name) for it in items]
        if j not in g.cheat and "one attempt for an item" not in g.drop and not all(s and s.state == "bound" and s.att == a.name for s in mine): raise Refuse("item of another attempt")
    def close(g, j, a, state="held"):
        g.mem[j][a.name].state = state
        for it in a.core + (a.nonce,):
            s = g.mem[j][it.name]
            if s.state == "bound" and s.att == a.name: s.state = "free"
    def top(g, j, a, msg):
        rec = g.step(j, a, ("ready",), "top"); rec.v = Box(msg=msg, d=[H("d1", a.g, a.name, msg)], psi={}, D=None); ev, out = g.me(j), {}
        for c in a.core: g.mem[j][c.name].started = a.S
        for s in (0, 1):
            for b, at, O in g.blocks(a, s):
                if j in O: out[s, b] = B.mul(lag(B, 0, j, O), g.Wb(ev, a, at)) & 1 ^ g.pad(j, O, B, 4 * len(at), ("top", rec.v.d[0], s, b))
        return out, rec.token
    def after_top(g, a, v, W):
        v.W, w1 = W, (number(W) + (a.J >> r - 4)) % 16; v.w1, v.ct = w1, hashlib.shake_256(message_hash(g.pk, b"", v.msg) + w1_encode(ps, w1)).digest(48)
        v.c = sample_in_ball(ps, v.ct); v.d.append(H(v.d[-1], W)); return (star(v.c, v.c)[1:128]**2).sum() <= GMAX
    def take_top(g, j, a, W, tokens):
        rec = g.step(j, a, ("top",), "stage 0")
        if "token" not in g.drop and any(H("token", a.name, l, tokens.get(l)) != a.notes[l].token for l in a.S): g.close(j, a); raise Refuse("token")
        if not g.formed(B.zero(6144), W, 2): g.close(j, a); raise Refuse("form")
        if not g.after_top(a, rec.v, W): g.close(j, a)
    def stage(g, j, a, s, kit=None):
        rec = g.step(j, a, ("stage %d" % s,), "opened %d" % s); v, ev, out = rec.v, g.me(j), {}; g.bound(j, a, (a.core[s],))
        for it in (a.core[s], kit) if kit else (a.core[s],):
            m = g.mem[j].get(it.name)
            if j not in g.cheat and (m is None or m.state != ("free" if it is kit else "bound")): raise Refuse("item")
            m.state = "spent"
        if kit: v.kit = kit; v.d.append(H(v.d[-1], kit.name))
        v.at = getattr(v, "at", {}) | {s: v.d[-1]}; x = g.psi(ev, a, v.c)
        for b, at, O in g.blocks(a, s):
            if j in O: out[s, b] = (lag(Fq, 0, j, O) * x[at] + g.pad(j, O, Fq, len(at), ("low", v.d[-1], s, b))) % q
        if kit: out["D"] = (lag(FP, 0, j, a.S) * g.number_D(ev, a, v) + g.pad(j, a.S, FP, 1, ("mask", v.d[-1]))) % P
        return out
    def after_stage(g, v, s, x, D): v.psi[s], v.D = x, D; v.d.append(H(v.d[-1], x, D)); return x.min() >= M2 and x.max() < q - M2
    def take_stage(g, j, a, s, x, D=None):
        rec = g.step(j, a, ("opened %d" % s,), ("stage 1", "release")[s])
        if not g.formed((Fq.zero(768), FP.zero(1) if s else None), (x, D)): g.close(j, a); raise Refuse("form")
        if not g.after_stage(rec.v, s, x, D): g.close(j, a)
    def wires(g, a, v, n=None):
        """The tested wires: opened values less reported ones, under weights from the view."""
        n = n or {B: B.copies, Fq: Fq.copies, FP: FP.copies}; at = np.concatenate([768 * s + np.arange(768) for s in v.psi] + [np.zeros(0, int)])
        out = {B: lambda ev: dot(B, weights(B, n[B], 6144, v.d[-1]), ev.wire(a.W) ^ v.W)}
        if v.psi: out[Fq] = lambda ev: dot(Fq, weights(Fq, n[Fq], len(at), v.d[-1]), (g.psi(ev, a, v.c)[at] - np.concatenate(list(v.psi.values()))) % q)
        if v.D is not None: out[FP] = lambda ev: np.repeat((g.number_D(ev, a, v) - v.D) % P, n[FP])
        return out
    def verdict(g, ev, v):
        j0 = -(-((int(v.D[0]) << 41) + LEVEL * P) // (P << 35)); return 1 ^ B.total(ev.wire(v.kit.cell)[(j0 + np.arange(33)) % 64])[None]
    def z(g, j, a, rec): return (rec.y + lag(Fq, 0, j, a.S) * (times(rec.v.c, g.me(j).wire(g.k1)) % q)) % q
    def begin(g, j, a):
        if g.mem[j][a.name].state == "release": g.bound(j, a, (a.nonce,)); g.mem[j][a.nonce.name].state = "spent"
        return g.step(j, a, ("release", "fast") + ("echoed",) * ("giving a tally up" in g.drop), "checking")
    def fast(g, j, a):
        """Release in one round: keys under blinds, wraps and locks."""
        rec = g.begin(j, a); rec.state = "fast"; ev, v = g.me(j), rec.v; vw, sizes = v.d[-1], {B: KEY, Fq: 11, FP: 6}; out = {}
        ws = [(ring, fn(ev)) for ring, fn in g.wires(a, v, sizes).items()] + [(B, np.repeat(g.verdict(ev, v), KEY))]; keys = {}
        for i in a.S[:g.f + 1]:
            for n, (ring, d) in enumerate(ws):
                key = Ev(g, j, 0).own(ring, ("release", vw, i, n), len(d), (i,)); blind = ev.draw(ring, ("release blind", vw, i, n), len(d), True)
                out[i, n] = ring.add(ring.mul(lag(ring, 0, j, a.S), ring.add(key, ring.mul(blind, d))), g.whole_pad(j, a.S, ring, len(d), ("release", vw, i, n)))
                if i == j: keys[n] = ev.own(ring, ("release", vw, i, n), len(d), (j,))
        z = (g.z(j, a, rec) + g.pad(j, a.S, Fq, 1280, ("response", vw))) % q
        if keys:
            for i in a.S[:g.f + 1]: out[i, 3] = out[i, 3] ^ B.rand(KEY, True, "wrap", vw, j, i, [keys[n] for n in range(3)])
            z = (z + Fq.rand(1280, True, "lock", vw, j, [keys[n] for n in range(4)])) % q
        return out, z
    def whole_pad(g, j, O, ring, n, label): return g.pad(j, O, ring, n, label) if ring is not B else sum(g.pad(j, O, B, n, (label, t)) << t for t in range(5)).astype(np.uint8)
    def unlock(g, a, vw, got):
        keep, rings = a.S[:g.f + 1], (B, Fq, FP); keys = {i: [rings[n].total(np.stack([m[0][i, n] for m in got.values()])) for n in range(3)] for i in keep}
        last = {i: B.total(np.stack([m[0][i, 3] ^ (B.rand(KEY, True, "wrap", vw, j, i, keys[j]) if j in keep else 0) for j, m in got.items()])) for i in keep}
        return (sum(m[1] for m in got.values()) - sum(Fq.rand(1280, True, "lock", vw, i, keys[i] + [last[i]]) for i in keep)) % q
    def bpoint(g, j, a):
        rec = g.step(j, a, ("passed", "checking") if "tally before b" in g.drop else ("passed",), "b"); return g.verdict(g.me(j), rec.v)
    def respond(g, j, a, Pi):
        rec = g.step(j, a, ("b",), "answered"); mine = g.verdict(g.me(j), rec.v)
        if j not in g.cheat:      # f + 1 points fix a polynomial of degree f or less
            if len(Pi) != g.f + 1 and "degree of the polynomial" not in g.drop or not all(x in range(32) and g.formed(mine, y) for x, y in Pi.items()): raise Refuse("degree")
            if through(B, Pi, 0).any() or (through(B, Pi, j) != mine).any(): raise Refuse("b")
        rec.vx = H("answer", rec.v.d[-1], b"" if "polynomial in masks" in g.drop else [through(B, Pi, x) for x in range(g.f + 1)])
        return (g.z(j, a, rec) + g.pad(j, a.S, Fq, 1280, ("response", rec.vx))) % q
    def finish(g, v, z):
        z = centred(z); h = decompose(ps, (g.mv(z) - times(v.c, g.t1 << 13)) % q)[0] != v.w1; v.z, v.hints = z, int(h.sum())
        return abs(z).max() < G1 - 196 and h.sum() <= 55 and stock_verify(ps, g.pk, b"", v.msg, sig_encode(ps, v.ct, z, h))
