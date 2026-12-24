"""A group of Yedoma on ML-DSA-44 or ML-DSA-87: the runs and the group of _exact_engine.py and _exact_group.py, with p = 509, its check field of degree 29 and the circuits of _sets_yedoma.py."""
import _exact_engine as EE

p, DEG = EE.p, EE.DEG = 509, 29
EE.TAIL = (1, 165)      # x^29 = x + 165, tested by field()


class Nine(EE.Small):
    def values(s, raw, n, mod=None):
        v = np.frombuffer(raw, np.uint16).astype(np.int64) & 511
        return v[v < p][:n * (DEG if s.whole else 1)].reshape((n,) + s.vtail)


from _exact_engine import *      # noqa: E402
N_, W_ = EE.N_, EE.W_ = Nine("p", 3, p, (), np.int64, lambda a, b: a * b % p), Nine("P", 3, p, (DEG,), np.int64, EE.pmul, True)
SE.POINT = SF.POINT = SF.POINT[:3] + (N_,)
SE.CHECK = SF.CHECK = SF.CHECK[:3] + (W_,)

import _exact_group as EGR      # noqa: E402
import _sets_yedoma as Y      # noqa: E402
import exact_seeds_gates as XG      # noqa: E402
from _sets import pk_encode, power2round      # noqa: E402
from exact_seeds_gates import number, wires      # noqa: E402
EGR.N_ = N_
LAGRANGE = {b: np.array(XG.solve([[pow(k, i, p) for i in range(2**b)] for k in range(2**b)], p)) for b in (4, 5, 6)}


def field():
    """Rabin's test for the prime degree 29: x^(p^29) = x, and x^p - x is a unit."""
    x = W_.zero(1); x[0, 1] = 1; d = W_.sub(W_.power(x, p), x)
    return (W_.power(x, p**DEG) == x).all() and d.any() and (W_.mul(d, W_.inv(d)) == W_.up(N_.at(1))).all()


def signer(pub, P, omega, bound):
    """Table 2 of the proof with the stages of P, or the schedule among 3f + 1. bound: the bound of the public test on c t0."""
    S_, G, B_, one, two = P.S, P.G, P.S.BETA, *P.stages
    def prog(s, att, K, gate, key):
        flat, f, R, nk = s.req["fix"].get("no fold"), s.f, (s.f + 1) * (2**P.b - 1), P.parts["K"][0] // 256
        top = s.send("open", B, ("top",), [], att.w1)
        yield
        t = top.e.reshape(S_.W1BITS, -1)
        if P.name == 44:
            up = np.array(pub.names)[word(t[2:])]
            if up.min() < 0: raise Stop("no name")
            w1 = word(t[:2]) + 4 * up
        else: w1 = word(t)
        ct = S_.challenge(message_rep(pub.pk, s.req["M"]), w1); c = S_.sample_in_ball(ct); e0 = centre(times(c, pub.t0, Q).ravel())
        if abs(e0).max() >= bound and "test on c t0" not in s.drop: raise Stop("ct0")
        e1, e2 = times(c, key.p1, p), times(c, key.p2, p).ravel()
        if P.name == 44: e2 = (11 * e2 - (w1 >> 2)) % p
        parts = {x: (a, e.reshape(P.shape(x)[1:])) for x, a, e in (("w", att.w, e2), ("K", K.slots, e1[:nk]), ("F", att.F, e1[nk:]))}

        def fetch(x):
            S, e = parts[x]; J, h = len(S.b), len(e)
            return s.send("kept", N_, ("fetch", x), [(np.repeat(S.b[:, i], h), np.tile(e[:, i], J)) for i in range(e.shape[1])], N_.zero(J * h), form=lambda: (S.b @ e.T % p).ravel())
        def pairs(x, V): S = parts[x][0]; V = V.reshape(len(S.a), -1); return [(S.a[:, h], V[:, h]) for h in range(V.shape[1])]
        def shift(x, V=None): S, e = parts[x]; return s.send("open", N_, ("shift", x), pairs(x, V.v if V else S.b @ e.T % p), S.zeta, row=bool(V))
        def late(x, v, V): s.row("open", N_, ("shift", x), pairs(x, V.v), N_.sub(parts[x][0].zeta, v.v))
        def mark(x, v):
            S = parts[x][0]; J, rows = len(S.a), P.rows[x == "w"]
            T = ((np.arange(P.table * 32).reshape(1, -1, 32) + v.e[:, None, None]) * (pow(11, -1, p) if rows > 3 else 1) + B_) % p < P.fail
            full, some = T.all(2), T.any(2) & ~T.all(2); assert some.sum(1).max() <= rows
            at = np.argsort(~some, 1, kind="stable")[:, :rows]; use = np.take_along_axis(some, at, 1); r = np.arange(J)
            prods = [(S.A[r, at[:, i]] * use[:, i], np.bitwise_xor.reduce(S.B * T[r, at[:, i]], 1)) for i in range(rows)]
            return s.send("open", B, ("mark", x), prods, S.lam ^ np.bitwise_xor.reduce(S.A * full, 1))
        def marked(m):
            bad = [x for x in m if m[x].e.any()]
            if bad: raise Stop("mark " + bad[0])
        def cut(name, x):
            k = len(s.prep); ends = [len(x) * i // k for i in range(k + 1)]
            return [s.send("open", P_, (name, i), [], x[ends[i]:ends[i + 1]], f + 1) for i in range(k) if ends[i + 1] > ends[i]]
        y = np.concatenate([K.y, att.y]); x = ((Q - 1) // 2 - S_.CELLS * intt(S_.mat(pub.A, ntt(y)))).ravel() % Q
        low = lambda: cut("low", ((x - w1) * pow(S_.CELLS, -1, Q) + times(c, key.q2, Q).ravel() + gate.m) % Q)
        if not flat:
            for stage in (one, two):
                if stage == two: spend(s, K, s.req["attempt"])
                V = {t: fetch(t) for t in stage}; yield
                v = {t: shift(t, V[t]) for t in stage}; yield
                m = {t: mark(t, v[t]) for t in stage}; yield
                marked(m)
            gate.state = "spent"
            yield "check 1"
            L = low(); yield
        else:
            v = {t: shift(t) for t in one}; yield
            m = {t: mark(t, v[t]) for t in one}; yield
            marked(m); spend(s, K, s.req["attempt"]); v |= {t: shift(t) for t in two}; V = {t: fetch(t) for t in one}; yield
            for t in one: late(t, v[t], V[t])
            first, s.rows = s.rows, []
            if "F under check 1" in s.drop: s.rows, first = [r for r in first if r[1][-1:] == ("F",)], [r for r in first if r[1][-1:] != ("F",)]
            m = {t: mark(t, v[t]) for t in two}; yield
            marked(m); later, s.rows = s.rows, first
            yield "check 1"
            gate.state = "spent"; s.rows = later
            L, V = low(), {t: fetch(t) for t in two}; yield
            for t in two: late(t, v[t], V[t])
        L = np.concatenate([t.e for t in L]); lo_, hi_ = B_ + 1, G - B_ - 1
        hint = lambda u, e, w: np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w == 0)))
        if L.min() < lo_ or L.max() > hi_ + R: raise Stop("range")
        lo, hi = hint(np.maximum(L - R, lo_), e0, w1), hint(np.minimum(L, hi_), e0, w1)
        if (lo & hi).sum() > omega: raise Stop("count")
        yield "check 2"
        doubt = np.nonzero(lo ^ hi)[0] if (lo | hi).sum() > omega else []
        if len(doubt):
            m = cut("band", gate.m[doubt]); yield
            m = np.concatenate([t.e for t in m])
            if m.max() > R or (lo & hi).sum() + hint(L[doubt] - m, e0[doubt], w1[doubt]).sum() > omega: raise Stop("count")
            yield "check 3"
        z = cut("z", (y + times(c, key.q1, Q)).ravel() % Q); yield
        return Box(z=centre(np.concatenate([t.e for t in z]).reshape(S_.L, 256)), ct=ct, c=c, w1=w1.reshape(S_.K, 256))
    return prog
P_ = P


class Group(EGR.Group):
    def __init__(g, name, N, f, seed, **more): g.P = Y.Par(name, **more); g.S = g.P.S; super().__init__(N, f, seed)

    def line(g, target, m, extra=None, plus=False, raw=False):
        n, width = len(target), 23 if m == Q else 9
        V = XG.enter(g.code, [0], [0], [target], m, width, n); V[-1] += 8191 * plus
        c = Y.Circuit(n); out = Y.lines(c, g.code, [wires(v, width) for v in V], 2**width - 1, extra and [extra], None, raw)[0]
        return c, out if raw else Y.pad(out[0], width + 1)

    def keygen(g):
        """A trit and a bit, one value of six dropped; bits for seven coefficients from one line; residues modulo p."""
        P, S = g.P, g.S; n = (P.nw + P.ny) * 3 // 2; tau, b = g.rng.integers(-1, 2, n), g.rng.integers(0, 2, n)
        s = (tau + 3 * b - 1)[(tau * tau + tau) // 2 * b == 0]; n = len(s) // 7 * 7; s = s[:n]
        c, T = g.line((s.reshape(-1, 7) + 2) @ 8**np.arange(7) + 2**21 - 8191, Q)
        three = (number(c, Y.fold(c, T, 23, 21), n // 7)[:, None] >> 3 * np.arange(7) & 7).ravel()
        xi = g.rng.integers(0, p, n); c, T = g.line(-xi % p, p, [(wires(three, 3), 7)])
        h = number(c, Y.digit(c, T, 0, P, 6)[1], n); keep = np.nonzero(h >> 6)[0][:P.nw + P.ny]
        sq, sp = s[keep], (h - 5 + xi)[keep] % p
        g.same, g.s1, g.s2 = (sq % p == sp).all(), sq[:P.ny].reshape(S.L, 256), sq[P.ny:].reshape(S.K, 256)
        rho = g.rng.bytes(32); A = S.expand_a(rho); g.mv = lambda v: intt(S.mat(A, ntt(v % Q))); t = (g.mv(g.s1) + g.s2) % Q
        g.t1, t0 = power2round(t); g.pub = Box(A=A, t0=t0, pk=pk_encode(rho, g.t1)); g.key = dict(A=A, s1=g.s1, s2=g.s2, t0=t0)
        parts = [g.deal(P_, g.s1), g.deal(P_, g.s2), g.deal(N_, sp[:P.ny].reshape(S.L, 256)), g.deal(N_, sp[P.ny:].reshape(S.K, 256))]
        for j in g.all: g.keys.mem[j] |= dict(key=Box(**{k: x[j] for k, x in zip(("q1", "q2", "p1", "p2"), parts)}), approved=set())

    def nonce(g, n):
        P = g.P; m = int(n / P.keep_q * 1.03) + 200; xi = g.rng.integers(0, Q, m); c, ops = g.line(xi, Q, raw=True)
        U, h, near, k0 = Y.nonce_first(c, ops, P); h = number(c, h, m); keep = np.nonzero(h)[0][:n]
        return centre(xi + k0 - P.Y * h - g.S.G1 + 1)[keep], number(c, [near], m)[keep], number(c, U[:8] + [U[-1]], m)[keep]

    def onehot(g, bits, place):
        n = len(place); m = int(n * 1.2) + 60; xi = g.rng.integers(0, p, m); c, T = g.line(xi, p); win = Y.window(g.P, bits, g.f)
        d, h = Y.digit(c, T, bits, g.P, win); V, h = number(c, d, m), number(c, h, m); keep = np.nonzero(h >> win - bits)[0][:n]
        hat = (xi + 3 - (h << bits))[keep] % p; pw = np.ones((n, 2**bits), np.int64)
        for i in range(1, 2**bits): pw[:, i] = pw[:, i - 1] * hat % p
        return np.take_along_axis(pw @ LAGRANGE[bits] % p, np.arange(2**bits) ^ (place ^ V[keep])[:, None], 1)

    def slots(g, x, near, pay):
        P, (n, J, b0, b1), kind = g.P, g.P.parts[x], "w" if x == "w" else "y"; k, lay, width = len(near), Y.sort_counts(P, x), P.width[x == "w"]; c = Y.Circuit(k)
        ok, sl = Y.sort(c, [wires(near[:, i], 1)[0] for i in range(n)], [wires(pay[:, i], width) for i in range(n)], J, lay["g"], list(lay["fan"]), lay["caps"], lay["late"])
        flat = lambda t: np.array([number(c, t(v), k) for v in sl]).T.ravel()
        nu, place, got, ok = flat(lambda v: [v[0]]), flat(lambda v: v[1]), flat(lambda v: v[2]), np.repeat(number(c, [ok], k), J)
        m = k * J; c = Y.Circuit(m); root, lone, ex = Y.trim(c, wires(nu, 1)[0], wires(got, width), wires(ok, 1)[0], kind, P); zeta = g.rng.integers(0, p, m)
        c, T = g.line((Y.absorb(P, kind) - zeta) % p, p, ex); lo, hi = Y.tables(c, Y.fold(c, T, 9, 10), root, P); lam = number(c, [lone], m); lam[::J] ^= 1 - ok[::J]
        v = dict(a=g.onehot(b1, place >> b0)[:, :n >> b0], b=g.onehot(b0, place & 2**b0 - 1), zeta=zeta, lam=lam, A=np.array([number(c, [t], m) for t in hi]).T, B=np.array([number(c, [t], m) for t in lo]).T)
        return [Box(place=place[i * J:i * J + J], **{a: t[i * J:i * J + J] for a, t in v.items()}) for i in range(k)]

    def batch(g, count, gates, carry=(), plant=None, fresh=None):
        """fresh: an attempt whose part F serves again, against the rules."""
        P, mem, rid, nK, nF = g.P, g.keys.mem, H("batch", g.batches), g.P.parts["K"][0], g.P.parts["F"][0]; g.batches += 1
        if not g.joins(carry): return None
        new, names = count - len(carry), list(carry)
        if new:
            y, near, pay = (v.reshape(new, nK) for v in g.nonce(nK * new))
            for i, S in enumerate(g.slots("K", near, pay)):
                names.append((rid, "K", i)); g.true[names[-1]] = Box(y=y[i].reshape(-1, 256), slots=S); a, b = g.deal(P_, y[i].reshape(-1, 256)), g.share(S)
                for j in g.all: mem[j][names[-1]] = Box(y=a[j], slots=b[j])
        yF, near, pay = (v.reshape(count, nF) for v in g.nonce(nF * count)); SF_ = g.slots("F", near, pay)
        if fresh: yF[0], SF_[0] = g.true[fresh].y[nK // 256:].ravel(), g.true[fresh].F
        y = np.array([np.concatenate([g.true[k].y, yF[i].reshape(-1, 256)]) for i, k in enumerate(names)])
        x = ((Q - 1) // 2 - g.S.CELLS * g.mv(y)).ravel() % Q
        if plant: x = plant(x)
        c, T = g.line(x, Q, plus=g.f == 1); w1, near, pay = (number(c, t if isinstance(t, list) else [t], len(x)).reshape(count, P.nw) for t in Y.rounding(c, T, P, g.f == 1))
        g.pub.names, out = getattr(c, "names", None), []
        for i, S in enumerate(g.slots("w", near, pay)):
            name = (rid, "attempt", i); out.append(name); g.true[name] = Box(y=y[i], K=names[i], w=S, F=SF_[i], top=w1[i])
            a, b, d, e = g.deal(P_, y[i, nK // 256:]), g.share(S), g.share(SF_[i]), g.deal(B, bits(w1[i], g.S.W1BITS).ravel())
            for j in g.all: mem[j][name] = Box(y=a[j], w=b[j], F=d[j], w1=e[j], K=names[i], state="ready"); mem[j][names[i]].state, mem[j][names[i]].att = "bound", name
        made = []
        for i in range(gates):
            made.append((rid, "gate", i)); g.true[made[-1]] = m = g.rng.integers(0, 2**P.b, (g.f + 1, P.nw)).sum(0); a = g.deal(P_, m)
            for j in g.all: mem[j][made[-1]] = Box(m=a[j], state="free")
        return out, made

    def stock(g, att, msg, omega=None, bound=None):
        """One pass of FIPS 204 on the nonce of the attempt, with the tests in the order of the run. The order does not change whether it signs."""
        S, y, nk = g.S, g.true[att].y, g.P.parts["K"][0] // 256; mu = message_rep(g.pub.pk, msg); w = g.mv(y); ct = S.challenge(mu, S.high_bits(w)); c = S.sample_in_ball(ct)
        z, r, e = y + S.mul(c, g.s1), (w - S.mul(c, g.s2)) % Q, S.mul(c, g.pub.t0); h = S.high_bits(r + e) != S.high_bits(r); big = lambda v: abs(v).max() >= S.G1 - S.BETA
        fails = dict(w=abs(S.low_bits(r)).max() >= S.G2 - S.BETA, K=big(z[:nk]), F=big(z[nk:]))
        why = "ct0" if abs(e).max() >= (bound or S.G2) else next(("mark " + x for x in "".join(g.P.stages) if fails[x]), "count" if h.sum() > (omega or S.OMEGA) else "sign")
        return Box(why=why, c=c, z=z, sig=S.attempt(g.key, mu, y)[0])

    def run(g, att, gate, msg, S=None, flat=False, omega=None, bound=None, **more):
        for j in S or g.all: g.keys.mem[j]["approved"].add(msg)
        req = dict(kid=g.keys.kid, prep=g.all, outs=(), S=S or g.all, M=msg, attempt=att, gate=gate, fix={"no fold": flat})
        return session(g.keys, req, signer(g.pub, g.P, omega or g.S.OMEGA, bound or g.S.G2), **more)

    def signature(g, o): return g.S.sig_encode(o.ct, o.z, g.S.high_bits(g.mv(o.z) - times(o.c, g.t1 << 13, Q)) != o.w1)
    def find(g, att, why, start=0, **o): return next((m for m in (b"m%d" % i for i in range(start, start + 40)) if g.stock(att, m, **o).why == why), None)
