"""A group of the exact signer on seeds. Key generation and batches run the circuits of _exact_gates.py on values, and their outputs are dealt as points."""
import copy

from cryptography.hazmat.primitives.asymmetric import mldsa

import _exact_gates as X
import exact_seeds_gates as XG
from _exact_engine import *
from _fips204 import expand_a, high_bits, pk_encode, power2round, sig_encode

wires, number = XG.wires, XG.number
SLOTS = {"w": (1536, 26, 6, 5), "K": (768, 17, 5, 5), "F": (512, 15, 5, 4)}      # places, slots, bits of the two digits
LAGRANGE = {b: np.array(XG.solve([[pow(k, i, p) for i in range(2**b)] for k in range(2**b)], p)) for b in (4, 5, 6)}      # row i: weights of the power i


class Group:
    def __init__(g, N, f, seed):
        g.keys, g.N, g.f, g.rng, g.code, g.batches = Keys(N, f, seed), N, f, np.random.default_rng(seed), X.leaders(f), 0
        XG.rng, g.all, g.true = g.rng, g.keys.all, {}
        g.keygen()

    def line(g, target, m, extra=None, plus=False, raw=False):
        """One line for each target. Leaders enter random numbers, the largest, zeros and second names."""
        n, width = len(target), 23 if m == Q else 10
        V = XG.enter(g.code, [0], [0], [target], m, width, n); V[-1] += 8191 * plus
        c = X.Circuit(n); out = X.lines(c, g.code, [wires(v, width) for v in V], 2**width - 1, extra and [extra], None, raw)[0]
        return c, out if raw else out[0] + [X.ZERO] * (width + 1 - len(out[0]))

    def deal(g, ring, x):
        co = [g.rng.integers(0, 32 if ring is B else ring.mod, x.shape).astype(ring.dtype) for _ in range(g.f)]
        out = {}
        for j in g.all:
            a = np.zeros_like(co[0])
            for t in co: a = ring.mul(ring.add(a, t), ring.at(j)[0])
            out[j] = ring.add(a, (x if ring is B else x % ring.mod).astype(ring.dtype))
        return out

    def keygen(g):
        n = 3300; s = 3 * g.rng.integers(0, 3, n) + g.rng.integers(0, 3, n) - 4
        c, T = g.line((s.reshape(-1, 5) + 4) @ 16**np.arange(5) + 2**20 - 8191, Q)
        four = (number(c, X.fold(c, T, 23, 20), n // 5)[:, None] >> 4 * np.arange(5) & 15).ravel()
        xi = g.rng.integers(0, p, n); c, T = g.line(-xi % p, p, [(wires(four, 4), 15)])
        h = number(c, X.digit(c, T, 0)[1], n); keep = np.nonzero(h >> 6)[0][:2816]
        sq, sp = s[keep], (h - 7 + xi)[keep] % p
        g.same, g.s1, g.s2 = (sq % p == sp).all(), sq[:1280].reshape(5, 256), sq[1280:].reshape(6, 256)
        rho = g.rng.bytes(32); A = expand_a(rho); g.mv = lambda v: intt(mat(A, ntt(v % Q)))
        g.t1, t0 = power2round((g.mv(g.s1) + g.s2) % Q)
        g.pub = Box(A=A, t0=t0, pk=pk_encode(rho, g.t1))
        parts = [g.deal(P, g.s1), g.deal(P, g.s2), g.deal(N_, sp[:1280].reshape(5, 256)), g.deal(N_, sp[1280:].reshape(6, 256))]
        for j in g.all: g.keys.mem[j] |= dict(key=Box(**{k: x[j] for k, x in zip(("q1", "q2", "p1", "p2"), parts)}), approved=set())

    def nonce(g, n):
        m = int(n / 0.876 * 1.03) + 200; xi = g.rng.integers(0, Q, m); c, ops = g.line(xi, Q, raw=True)
        U, h, near, k0 = X.nonce_first(c, ops); h = number(c, h, m); keep = np.nonzero(h)[0][:n]
        return centre(xi + k0 - 2**20 * h - G1 + 1)[keep], number(c, [near], m)[keep], number(c, U[:9] + [U[19]], m)[keep]

    def onehot(g, bits, place):
        n = len(place); m = int(n * 1.1) + 40; xi = g.rng.integers(0, p, m); c, T = g.line(xi, p)
        d, h = X.digit(c, T, bits); V, h = number(c, d, m), number(c, h, m); keep = np.nonzero(h >> 6 - bits)[0][:n]
        hat = (xi + 3 - (h << bits))[keep] % p; pw = np.ones((n, 2**bits), np.int64)
        for i in range(1, 2**bits): pw[:, i] = pw[:, i - 1] * hat % p
        hot, link = pw @ LAGRANGE[bits] % p, place ^ V[keep]
        return np.take_along_axis(hot, np.arange(2**bits) ^ link[:, None], 1)

    def slots(g, kind, near, pay):
        """near and pay hold one row for each part. Gives the values of the slots."""
        n, J, b0, b1 = SLOTS[kind]; k = len(near); lay = X.sort_counts(n, J); c = X.Circuit(k); width = 11 if kind == "w" else 10
        ok, sl = X.sort(c, [wires(near[:, i], 1)[0] for i in range(n)], [wires(pay[:, i], width) for i in range(n)], J, lay["g"], list(lay["fan"]), lay["caps"], lay["late"])
        flat = lambda t: np.array([number(c, t(x), k) for x in sl]).T.ravel()
        nu, place, got, ok = flat(lambda x: [x[0]]), flat(lambda x: x[1]), flat(lambda x: x[2]), np.repeat(number(c, [ok], k), J)
        m = k * J; c = X.Circuit(m); w = wires(got, width); low, side, b4 = w[:9], w[-1], w[9] if kind == "w" else X.ZERO
        root, lone = X.trim(c, wires(nu, 1)[0], low, side, b4, wires(ok, 1)[0])
        zeta = g.rng.integers(0, p, m)
        c, T = g.line((-zeta - (516 if kind == "w" else 514)) % p, p, [(low + [c.no(side)], 1023)] + [([c.no(b4)], 1)] * (kind == "w"))
        lo, hi = X.tables(c, X.fold(c, T, 10, 11), root); lam = number(c, [lone], m); lam[::J] ^= 1 - ok[::J]
        v = dict(a=g.onehot(b1, place >> b0)[:, :n >> b0], b=g.onehot(b0, place & 2**b0 - 1), zeta=zeta, lam=lam, A=np.array([number(c, [x], m) for x in hi]).T, B=np.array([number(c, [x], m) for x in lo]).T)
        return [Box(place=place[i * J:i * J + J], **{a: x[i * J:i * J + J] for a, x in v.items()}) for i in range(k)]

    def share(g, S):
        d = {a: g.deal(B if a in ("lam", "A", "B") else N_, getattr(S, a)) for a in ("a", "b", "zeta", "lam", "A", "B")}
        return {j: Box(**{a: x[j] for a, x in d.items()}) for j in g.all}

    def joins(g, carry, drop=()):
        """Each holder tests that a carried part is free, and that it is named once."""
        return all(g.keys.mem[j][k].state == "free" for k in carry for j in g.all) and (len(set(carry)) == len(carry) or "named once" in drop)

    def batch(g, count, gates, carry=(), plant=None, drop=()):
        """plant may change the nonces, to reach rare cases."""
        mem, rid = g.keys.mem, H("batch", g.batches); g.batches += 1
        if not g.joins(carry, drop): return None
        new, names = count - len(carry), list(carry)
        if new:
            y, near, pay = (x.reshape(new, 768) for x in g.nonce(768 * new))
            for i, S in enumerate(g.slots("K", near, pay)):
                names.append((rid, "K", i)); g.true[names[-1]] = Box(y=y[i].reshape(3, 256), slots=S); a, b = g.deal(P, y[i].reshape(3, 256)), g.share(S)
                for j in g.all: mem[j][names[-1]] = Box(y=a[j], slots=b[j])
        yF, near, pay = (x.reshape(count, 512) for x in g.nonce(512 * count)); SF_ = g.slots("F", near, pay)
        y = np.array([np.concatenate([g.true[k].y, yF[i].reshape(2, 256)]) for i, k in enumerate(names)])
        x = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q
        if plant: x = plant(x)
        c, T = g.line(x, Q, plus=g.f == 1); w1, near, pay = (number(c, t if isinstance(t, list) else [t], len(x)).reshape(count, 1536) for t in X.rounding(c, T, g.f == 1))
        out = []
        for i, S in enumerate(g.slots("w", near, pay)):
            name = (rid, "attempt", i); out.append(name); g.true[name] = Box(y=y[i], K=names[i], w=S, F=SF_[i], w1=w1[i])
            a, b, d, e = g.deal(P, y[i, 3:]), g.share(S), g.share(SF_[i]), g.deal(B, bits(w1[i], 4).ravel())
            for j in g.all: mem[j][name] = Box(y=a[j], w=b[j], F=d[j], w1=e[j], K=names[i], state="ready"); mem[j][names[i]].state, mem[j][names[i]].att = "bound", name
        made = []
        for i in range(gates):
            made.append((rid, "gate", i)); g.true[made[-1]] = m = g.rng.integers(0, 2**BITS, (g.f + 1, 1536)).sum(0); a = g.deal(P, m)
            for j in g.all: mem[j][made[-1]] = Box(m=a[j], state="free")
        return out, made

    def stock(g, att, msg, omega=55):
        """One pass of FIPS 204 on the nonce of the attempt."""
        y = g.true[att].y; w = g.mv(y); w1 = high_bits(w); ct = challenge(message_rep(g.pub.pk, msg), w1); c = sample_in_ball(ct)
        z, r = y + centre(times(c, g.s1, Q)), (w - times(c, g.s2, Q)) % Q
        h = high_bits(r + times(c, g.pub.t0, Q)) != high_bits(r)
        why = "low" if abs(centre(r - G * high_bits(r))).max() >= G2 - BETA else "z" if abs(z).max() >= G1 - BETA else "hints" if h.sum() > omega else "sign"
        return Box(why=why, c=c, z=z, hints=int(h.sum()), sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)

    def run(g, att, gate, msg, O=None, S=None, flat=False, omega=55, approve=True, **more):
        O = O or g.all; S = S or O
        for j in S if approve else (): g.keys.mem[j]["approved"].add(msg)
        req = dict(kid=g.keys.kid, prep=O, outs=(), S=S, M=msg, attempt=att, gate=gate, fix={"no fold": flat})
        return session(g.keys, req, signer(g.pub, omega), **more)

    def signature(g, o):
        h = high_bits(g.mv(o.z) - times(o.c, g.t1 << 13, Q)) != o.w1
        sig = sig_encode(o.ct, o.z, h)
        return sig

    def verify(g, sig, msg):
        try: mldsa.MLDSA65PublicKey.from_public_bytes(g.pub.pk).verify(sig, msg); return True
        except Exception: return False

    def find(g, att, why, omega=55, start=0):
        """A message on which the stock pass ends as asked, if one is near."""
        return next((m for m in (b"m%d" % i for i in range(start, start + 40)) if g.stock(att, m, omega).why == why), None)

    def snapshot(g, j): return copy.deepcopy(g.keys.mem[j])
