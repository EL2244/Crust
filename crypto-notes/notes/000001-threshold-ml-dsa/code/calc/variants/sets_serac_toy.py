"""A model of Serac on ML-DSA-44 and ML-DSA-87, under OpenSSL's verifiers (proofs/other-sets-serac.md).

Run:  python3 sets_serac_toy.py   (about seven minutes)

Part 1 signs at full size. As in moulin_cores_toy.py, the table, the shares in the ring, the dithers, the move of u to the prime P, the kit with
its cells and the window are real, floats stand for exact Gaussians, 2,000 pieces stand for the sets of f, pads are uniform terms with the true
sum, and tags, blinds and locks are left out. On 44 cells the rounding runs gate by gate on values (the carry out of the kept digits is an
integer sum), with picked dithers. On 16 cells the adder is an integer sum.
Parts 2 and 3 need more releases than part 1 can make, so each keeps only the steps that its move reads, and draws its challenges. Part 2 drops
the margin of the window. It keeps cores, cells, dithers, rounding and noise, and has no nonce or kit. Part 3 drops the test, or takes a ring
with fewer bits than Table 1 lists. It keeps table, noise, pieces, kit and verdict, and has no shares, core or window. In part 2 the
coordinator reads w1, psi' and the response, and in part 3 a corrupt signer also takes its own values off the response. A forgery is a
signature that the stock verifier accepts on a new message.
"""
import sys
from math import exp, log2, sqrt

import numpy as np

import _cores as CO
from _sets import Q as q, Set, centre, intt, message_rep, ntt, pk_encode, power2round
from _sets_serac_round import Rounding, crt, picked
from _sets_serac_table import P, SETS, TABLES, alias, mexp, mpf, table

TW, PIECES, TURNED = np.exp(1j * np.pi * np.arange(256) / 256), 2000, {44: 0, 87: 0}
star = lambda x, s: np.rint((np.fft.ifft((np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()).sum(0)) * TW.conj()).real).astype(np.int64)
roots = lambda x: np.fft.fft((x[..., :128] - 1j * x[..., 128:]) * TW[:128].conj())      # the values at 128 roots, one of each conjugate pair
back = lambda v: (lambda y: np.concatenate([y.real, -y.imag], -1))(np.fft.ifft(v) * TW[:128])


def sampler(kind):
    t = TABLES[kind]
    mass = table(t["m"], t["t"], t["var"])[0]
    keep, to = alias(mass, t["t"])[:2]
    last, none, to = np.array([max(x - 1, 0) for x in keep], np.uint64), np.array([x == 0 for x in keep]), np.array(to)

    def draw(rng, shape):      # m bits name a cell, t more keep it or take its alias, and one gives the sign
        j, x = rng.integers(0, 2 ** t["m"], shape), rng.integers(0, 2 ** t["t"] - 1, shape, dtype=np.uint64, endpoint=True)
        return np.where((x <= last[j]) & ~none[j], j, to[j]) * (1 - 2 * rng.integers(0, 2, shape))
    return draw


def short_key(rng, S):
    while True:
        s = rng.integers(-S.ETA, S.ETA + 1, (S.L, 256))
        g = star(s, s)
        if g[0] <= SETS[S.name]["caps"][0] and (g[1:128] ** 2).sum() <= SETS[S.name]["caps"][1]:
            return s, g


def coin_tables(u):
    out = []
    for g in range(10):
        w = [mexp(-u * j * 16 ** g) for j in range(16)]
        n = [int(x / sum(w) * 2 ** 51 + 0.5) for x in w]
        n[0] += 2 ** 51 - sum(n)
        out.append(alias(n, 47)[:2])
    return out, int(mexp(-u * 2 ** 40) * 2 ** 47 + 0.5)


class Sixteen:
    """Blocks on 16 cells, from f + 1 summands."""

    def __init__(s, rng, f, b, j, j2, n):
        s.rng, s.f, s.b, s.j, s.j2, s.n = rng, f, b, j, j2, n
        s.plus, s.minus = np.full(n, (f + 1) * 2 ** (23 - b) - (q >> b)), np.full(n, f + 1 + 16)

    def core(s, want=None):
        xi = s.rng.integers(0, q, (s.f + 1, s.n))
        xi[-1] = xi[-1] if want is None else (want - xi[:-1].sum(0)) % q
        B = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
        return xi.sum(0) % q, ((((-xi) % 16) << s.b) + (B >> (23 - s.b))).sum(0) % 2 ** (s.b + 4) >> (s.b - s.j2)

    def dither(s, block):
        u = s.rng.integers(0, 16, (s.f + 1, s.n))
        return u.sum(0), u

    def top(s, held, J, u):
        return (((held + (J >> s.j - s.j2)) >> s.j2) + u.sum(0)) % 16


class FortyFour:
    """Blocks on 44 cells, on the lines of a matrix. Place g k' + l lies on line l of group g."""

    def __init__(s, rng, m, b, j, j2, n, rides=False):
        s.rng, s.R, s.k, s.f, s.n, s.rides = rng, Rounding(m, b, j, j2, 6, (j2 - j2 // 2, j2 // 2)), m["k"], m["f"], n, rides
        s.plus, s.minus = np.tile(s.R.plus, n // s.k), np.tile(s.R.minus, n // s.k)

    def core(s, want=None):      # want: the value of the block, on one line only
        xi = s.rng.integers(0, q, (s.R.E.shape[1], s.n // s.k))
        xi[-1] = xi[-1] if want is None else (want - xi[:-1].sum(0)) % q
        B = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
        assert (B - (B >> 10) == xi).all()
        alpha = np.array([picked(s.rng, len(x))[0] for x in xi]) if s.rides else -xi % 11
        return (s.R.E @ xi).T.ravel() % q, s.R.core(list(B), list(-xi % 4), list(alpha)), [(alpha + xi) % 11, True]

    def dither(s, block):
        """The integer sum of the parts, and for each line the bits that the adders read."""
        D, n, (v, new), out = s.R.E.shape[1], s.n // s.k, block[2], []
        none = s.rides and new
        h = np.array([picked(s.rng, n)[0] * (not none) for _ in range(D)])      # one pick for each group, through the chain if there are several lines
        for e, via in zip(s.R.E, [[]] * s.k if none else s.R.through(list(h), 2 * (s.k > 1))):
            four = s.rng.integers(0, 4, (D, n)) * (np.arange(D) <= s.f)[:, None]
            out.append((crt(four, e[:, None] * (v + h) % 11).sum(0), list(four[:s.f + 1]), via))
        block[2][1] = False
        return np.array([x[0] for x in out]).T.ravel(), out

    def top(s, held, J, u):
        return np.array([s.R.attempt(line, J[l::s.k], u[l][1], u[l][2])[1] for l, line in enumerate(held)]).T.ravel()


def cells(d, a, j, j2):
    """J from the terms of the signers, and the public shift of half a cell that centres it."""
    gap, T = (q - 1) // (a << j), len(d)
    return ((d // gap).sum(0) + T // 2 + (1 << j - j2 >> 1) >> j - j2 << j - j2) % (a << j), (gap // 2) * (T % 2 - (j2 < j))


def own_top(a, v, psi):
    """The top that anyone forms from a release. v is A z - c t plus the public shift, and a v lies near psi' + q times the top."""
    return (a * v - psi + q // 2) // q % a


def run(name, T, f, kind, n, k, b, j, j2, count, seed, matrix=None, margin=True, stages=2, rides=False):
    S, c0, tb, rng, draw = Set(name), SETS[name], TABLES[kind], np.random.default_rng(seed), sampler(kind)
    h, step, var, a, nw = max(T - f, 1), k * q / 2 ** n, float(tb["var"]), S.CELLS, 256 * S.K
    V1, V2, L, g = (float(tb["s"]) * step ** 2 + c0["ratio"] * c0["w"] ** 2) / h, c0["v2"] ** 2 / h, 2 ** n / (var * step), (P - 1) // (2 * k * q)
    LEVEL = 9.05 * c0["nu"] / (sqrt(var) * step)
    level, (tables, cap) = int(np.ceil(LEVEL / L * 2 ** 41)), coin_tables(mpf(2 ** n) / (tb["var"] * mpf(k) * q / 2 ** n) / 2 ** 41)
    (s1, gam), rho = short_key(rng, S), rng.bytes(32)
    A, s2 = S.expand_a(rho), rng.integers(-S.ETA, S.ETA + 1, (S.K, 256))
    mv, mul = lambda v: S.times(A, v.reshape(S.L, 256)).ravel(), lambda c, v: S.mul(c, v).ravel()
    t = (mv(s1) + s2.ravel()) % q
    t1 = power2round(t.reshape(S.K, 256))[0]
    pk, size = pk_encode(rho, t1), nw // stages
    R = (FortyFour(rng, matrix, b, j, j2, size, rides) if name == 44 else Sixteen(rng, f, b, j, j2, size))
    plus, minus, M2, gap, inv = np.tile(R.plus, stages), np.tile(R.minus, stages), a * S.BETA * margin, (q - 1) // (a << j), pow(a, -1, q)
    shift = S.G2 + (plus - minus) // (2 * a)

    def nonce():      # x, additive shares of k x in the ring, and u modulo P through the pieces of its mask
        x, sh, m = draw(rng, 256 * S.L), rng.integers(0, 2 ** n, (T, 256 * S.L)), rng.integers(0, 2 ** n, (PIECES, 256))
        sh[-1] = (k * x - sh[:-1].sum(0)) % 2 ** n
        near = lambda v: (P >> n) * v + (v + 2 ** (n - 1) >> n)
        return x, sh, (near(m).sum(0) % P + near((star(x, s1) - m.sum(0)) % 2 ** n)) % P

    def kit():
        m, E = [int(v) for v in rng.integers(0, P, PIECES)], 0
        for i, (keep, to) in enumerate(tables):
            x = int(rng.integers(16))
            E += (x if rng.integers(2 ** 47) < keep[x] else to[x]) << 4 * i
        if rng.integers(2 ** 47) < cap:
            E = 2 ** 40 + E % 2 ** 29
        return sum(m) % P, (sum((v << 41) // P for v in m) + E) % 2 ** 41 >> 35, E
    blocks, (x, sh, U) = [R.core() for _ in range(stages)], nonce()
    st = dict(att=0, tops=0, blocks=0, low=0, passed=0, ok=0, bent=0, wrong=0, seen=0, apart=0, hints=0, gap=0.0, off=0, turned=0)
    for i in range(count):
        msg = b"m%d" % i
        mu = message_rep(pk, msg)
        while True:
            st["att"] += 1
            y = np.rint(q * sh / 2 ** n + rng.normal(0, V1 ** .5, sh.shape)).astype(np.int64).sum(0)
            yp, dith = np.rint(rng.normal(0, V2 ** .5, (T, nw))).astype(np.int64).sum(0), [R.dither(v) for v in blocks]
            u, xi, d = np.concatenate([v[0] for v in dith]), np.concatenate([v[0] for v in blocks]), rng.integers(0, q, (T, nw))
            d[-1] = (mv(y % q) + yp + (u - xi) % q * inv + shift - d[:-1].sum(0) + (gap // 2) * (T % 2 - (j2 < j))) % q
            if (d == q - 1).any():
                st["blocks"] += stages
                blocks = [R.core() for _ in range(stages)]
                continue
            J, half = cells(d, a, j, j2)
            e, xq = centre(d.sum(0) - J * gap - half), (xi + a * gap * J) % q
            w1 = np.concatenate([R.top(v[1], J[s * size:(s + 1) * size], w[1]) for s, (v, w) in enumerate(zip(blocks, dith))])
            ct = S.challenge(mu, w1.reshape(S.K, 256))
            c = S.sample_in_ball(ct)
            cc = star(c, c)
            if (cc[1:128] ** 2).sum() > c0["limit"]:
                continue
            st["tops"] += 1
            psi, s = (xq - a * mul(c, s2)) % q, 0
            inside = (psi >= plus + M2) & (psi < q - minus - M2)
            while s < stages and (s == 0 or inside[:s * size].all()):
                blocks[s], s = R.core(), s + 1
            st["blocks"] += s
            if not inside.all():
                continue
            st["low"] += 1
            nu = mul(c, s1)
            Tt, theta = (sum(int(v) * int(w) for v, w in zip(c, U)) + g * int(cc @ gam)) % P, -(2 * step * (x @ nu) + nu @ nu) / (2 * var * step ** 2)
            assert cc @ gam == nu @ nu <= c0["nu"] ** 2
            st["gap"] = max(st["gap"], abs(((Tt + P // 2) % P - P // 2) * L / P + theta))
            mask, cell, E = kit()
            D = (Tt + mask) % P
            ok = (cell + (-((D << 41) + level * P) // (P << 35))) % 64 < 33
            room = E * L / 2 ** 41 - LEVEL - (-(D / P + LEVEL / L)) % (1 / 64) * L
            st["off"] += ok != (room + theta >= 0) and abs(room + theta) > 2 ** -17
            st["turned"] += ok != (room - theta >= 0)
            z, (x, sh, U) = centre(y + nu), nonce()
            if not ok:
                continue
            st["passed"] += 1
            xs = (a * (mv(z % q) - mul(c, t.reshape(S.K, 256)) + yp - e + shift) + u) % q      # the simulator reads z, y', e, u, c and t only
            X = xs + q * ((u - xs) % a)
            st["wrong"] += int(((X // q != w1) | (X % q != psi)).sum())
            own = own_top(a, (mv(z % q) - mul(c, t.reshape(S.K, 256)) + shift) % q, psi)      # the coordinator reads z, c, t and psi', and compares with w1
            st["seen"], st["apart"] = st["seen"] + int((own != w1).sum()), st["apart"] + int((own != X // q).sum())
            hh = (S.high_bits((mv(z % q) - mul(c, t1 << 13)) % q) != w1).reshape(S.K, 256)
            if abs(z).max() >= S.G1 - S.BETA or hh.sum() > S.OMEGA:
                continue
            sig = S.sig_encode(ct, z.reshape(S.L, 256), hh)
            st["ok"] += S.stock_verify(pk, msg, sig)
            st["bent"] += S.stock_verify(pk, msg + b"!", sig) + S.stock_verify(pk, msg, sig[:99] + bytes([sig[99] ^ 4]) + sig[100:])
            st["hints"] += int(hh.sum())
            break
    want = exp(-LEVEL) * (1 - exp(-L / 64)) / (L / 64)
    print("ML-DSA-%d, %d sign beside %d, %s table, k %d%s: %d of %d verify, and %d changed ones; attempts %.2f, cores %.2f, nonces %.2f | window %.3f (model %.3f), test %.3f (model %.3f), format %.3f, hints %.1f | false lifts %d in %d releases, and the coordinator finds %d; "
          "T and theta differ by 2^%.1f nat at most; of %d verdicts %d miss the test, and %d miss it with the sign of theta turned" % (
              name, T, f, kind, k, ", the first dither on the core" * rides + ", no margin in the window" * (not margin), st["ok"], count, st["bent"], st["att"] / count, st["blocks"] / stages / count, st["low"] / count, st["low"] / st["tops"],
              np.prod(1 - (plus + minus + 2 * M2) / q), st["passed"] / st["low"], want, count / st["passed"], st["hints"] / count, st["wrong"], st["passed"], st["seen"], log2(st["gap"]), st["low"], st["off"], st["turned"]), flush=True)
    TURNED[name] += st["turned"]
    if not margin:
        return st["wrong"] == st["seen"] > 0 == st["apart"]
    return st["ok"] == count and st["bent"] == st["wrong"] == st["seen"] == st["apart"] == 0 and abs(st["passed"] / st["low"] - want) < 0.07 and st["gap"] < 2 ** -30 and st["off"] == 0


def group(rng, S):
    (s1, gam), rho = short_key(rng, S), rng.bytes(32)
    A, s2 = S.expand_a(rho), rng.integers(-S.ETA, S.ETA + 1, (S.K, 256))
    return s1, gam, s2, (rho, A, (S.times(A, s1) + s2) % q)


def balls(rng, S, n):
    """n admitted challenges: the places and signs of each, its 256 coefficients, and c c*."""
    out = []
    while sum(len(x[0]) for x in out) < n:
        at, sign, c = np.argpartition(rng.random((4096, 256), np.float32), S.TAU)[:, :S.TAU], 1 - 2 * rng.integers(0, 2, (4096, S.TAU)), np.zeros((4096, 256))
        np.put_along_axis(c, at, sign, 1)
        cc = np.rint(back(abs(roots(c)) ** 2)).astype(np.int64)
        out.append([v[(cc[:, 1:128] ** 2).sum(1) <= SETS[S.name]["limit"]] for v in (at, sign, c, cc)])
    return [np.concatenate(v)[:n] for v in zip(*out)]


def solve(A, v):
    """s with A s = v on the first rows, slot by slot."""
    n = A.shape[1]
    m = np.concatenate([A[:n], ntt(v[:n])[:, None]], 1)
    for i in range(n):
        m[i] = m[i] * np.array([pow(int(x), -1, q) for x in m[i, i]]) % q
        for r in range(n):
            m[r] = m[r] if r == i else (m[r] - m[r, i] * m[i]) % q
    return centre(intt(m[:, n]))


def forges(rng, S, public, s1):
    """The judge: a stock signer on this s1 and the public key, and the stock verifier on a message that nobody approved."""
    rho, A, t = public
    t1, t0 = power2round(t)
    key, pk = dict(A=A, s1=s1 % q, s2=(t - S.times(A, s1)) % q, t0=t0 % q), pk_encode(rho, t1)
    sigs = (S.attempt(key, message_rep(pk, b"new"), rng.integers(1 - S.G1, S.G1 + 1, (S.L, 256)))[0] for _ in range(100))
    return any(sig is not None and S.stock_verify(pk, b"new", sig) for sig in sigs)


def wraps(name, T, f, b, j, j2, logs, band, seed, margin, matrix=None):
    """The coordinator alone, on releases. Only places near an end of the window tell anything, so their number is computed, each gets a challenge of
    its own, and one dealer holds the string that puts it there. The side of the cut is fitted to the row of the challenge and to psi'."""
    S, rng = Set(name), np.random.default_rng(seed)
    a, make = S.CELLS, lambda n: FortyFour(rng, matrix, b, j, j2, n) if name == 44 else Sixteen(rng, f, b, j, j2, n)
    s1, _, s2, public = group(rng, S)
    low, high = int(make(1).plus[0]) + a * S.BETA * margin, int(make(1).minus[0]) + a * S.BETA * margin
    n, found, missed = round(2 ** logs[-1] * 256 * 2 * band / (q - low - high)), np.zeros((len(logs), S.K, 256), np.int64), 0
    for p in range(S.K):
        R, c, at, up = make(n), balls(rng, S, n)[2], rng.integers(0, band, n), rng.integers(0, 2, n)
        near, cs, d = np.where(up, -high - 1 - at, low + at), (c @ s2[p]).astype(np.int64), rng.integers(0, q - 1, (T, n))      # near: psi', or psi' - q
        J, half = cells(d, a, j, j2)
        block = R.core((near + a * cs - a * ((q - 1) // (a << j)) * J) % q)
        u, parts = R.dither(block)
        w1, noise = R.top(block[1], J, parts), np.rint(rng.normal(0, SETS[name]["v2"] / sqrt(T - f), (T, n))).astype(np.int64).sum(0)
        v = (d.sum(0) - half - (u - block[0]) % q * pow(a, -1, q) - noise - cs) % q      # A z - c t plus the shift, by the entry of run()
        wrap = (w1 - own_top(a, v, near % q)) % a      # from here on c, v, psi' and w1 are read
        X, y, missed = np.c_[c * a / 100, near / 100, np.ones(n)], 1. * (wrap == up), missed + int((wrap > 0).sum())
        for i, e in enumerate(logs):
            x, w = X[:n >> logs[-1] - e], np.zeros(258)
            for _ in range(12):
                pr = 1 / (1 + np.exp(-np.clip(x @ w, -30, 30)))
                w += np.linalg.solve((x * (pr * (1 - pr))[:, None]).T @ x + 1e-3 * np.eye(258), x.T @ (y[:len(x)] - pr) - 1e-3 * w)
            found[i, p] = np.clip(np.rint(w[:256] / w[256]), -2, 2)
    right, forged = (found == s2).sum((1, 2)), forges(rng, S, public, solve(public[1], (public[2] - found[-1]) % q))
    print("ML-DSA-%d, %d sign beside %d, b %d, %s: %d false lifts near the ends in 2^%d releases; coefficients of s2 right, of %d: %s; a forgery from the last: %s" % (
        name, T, f, b, "with the margin" if margin else "no margin in the window", missed, logs[-1], s2.size, ", ".join("%d from 2^%d releases" % x for x in zip(right, logs)), forged), flush=True)
    return missed == 0 and right[-1] < 0.25 * s2.size and not forged if margin else right[-1] == s2.size and forged


def responses(name, kind, n, k, rings, count, seed):
    """One cheater beside one honest signer among three holders. Each nonce meets a new challenge and a kit in each ring, at one step of the table.
    The cheater takes its own values off the response, which leaves the step times x, the honest noise and c s1, and it sums c* times this."""
    S, c0, tb, rng, draw = Set(name), SETS[name], TABLES[kind], np.random.default_rng(seed), sampler(kind)
    s1, gam, _, public = group(rng, S)
    step, var, hat, each = k * q / 2 ** n, float(tb["var"]), roots(s1), 2048
    V1, LEVEL = float(tb["s"]) * step ** 2 + c0["ratio"] * c0["w"] ** 2, 9.05 * c0["nu"] / (sqrt(var) * step)
    forms = {m: (2 ** m / (var * step), (P - 1) // (2 * (k >> n - m) * q), *coin_tables(mpf(2 ** m) / (tb["var"] * mpf(k) * q / 2 ** n) / 2 ** 41)) for m in rings}
    st = {m: dict(n=0, lean=0.0, square=0.0, far=0, sums=np.zeros(hat.shape, complex), marks=[]) for m in (None, *rings)}
    for i in range(count // each):
        (at, sign, c, cc), x = balls(rng, S, each), draw(rng, (each, S.L, 256))
        ch = roots(c)
        u, nu = np.rint(back((roots(x) * hat.conj()).sum(1))).astype(np.int64), np.rint(back(ch[:, None] * hat))
        z, u, size = np.rint(step * x + rng.normal(0, V1 ** .5, x.shape)) + nu, np.take_along_axis(u, at, 1), cc @ gam
        theta = -(2 * step * (sign * u).sum(1) + size) / (2 * var * step ** 2)
        lean, seen = (z * nu).sum((1, 2)) / np.sqrt(size * (var * step ** 2 + V1)), roots(z) * ch.conj()[:, None]
        for m, s in st.items():
            ok = np.ones(each, bool)
            if m:
                L, g, tables, cap = forms[m]
                near, r = lambda v: (P >> m) * v + (v + 2 ** (m - 1) >> m), rng.integers(0, 2 ** m, (3, *u.shape))      # pieces at the places that c reads
                Tt = ((sign * ((near(r).sum(0) + near((u - r.sum(0)) % 2 ** m)) % P)).sum(1) + g * size) % P
                mask, E = rng.integers(0, P, (3, each)), 0
                for h, (keep, to) in enumerate(tables):
                    y = rng.integers(0, 16, each)
                    E += np.where(rng.integers(0, 2 ** 47, each) < np.array(keep)[y], y, np.array(to)[y]) << 4 * h
                E = np.where(rng.integers(0, 2 ** 47, each) < cap, 2 ** 40 + E % 2 ** 29, E)
                cell = (sum(np.array([(v << 41) // P for v in row]) for row in mask.tolist()) + E) % 2 ** 41 >> 35
                level = int(np.ceil(LEVEL / L * 2 ** 41))
                ok = (cell + np.array([-((D << 41) + level * P) // (P << 35) for D in ((Tt + mask.sum(0)) % P).tolist()])) % 64 < 33
                s["far"] += int((theta < LEVEL - 30 * L / 64).sum())
            s["n"], s["lean"], s["square"], s["sums"] = s["n"] + int(ok.sum()), s["lean"] + lean[ok].sum(), s["square"] + (lean[ok] ** 2).sum(), s["sums"] + seen[ok].sum(0)
            if (i + 1) * each in (count // 4, count // 2, count):
                s["marks"].append((back(s["sums"]), s["n"]))
    out = {}
    for m, s in st.items():
        guess = []
        for G, N in s["marks"]:      # the scale and sign under which the sums lie nearest to five values
            best = min((np.mean((G / w - np.clip(np.rint(G / w), -2, 2)) ** 2) * w * w, w) for w in G.std() * np.linspace(0.35, 0.75, 200))[1]
            guess.append([np.clip(np.rint(G / w), -2, 2).astype(np.int64) for w in (best, -best)])
        mean, right = s["lean"] / s["n"], [max(int((g == s1).sum()) for g in pair) for pair in guess]
        out[m] = mean / sqrt((s["square"] / s["n"] - mean ** 2) / s["n"]), s["far"], any(forges(rng, S, public, g) for g in guess[-1])
        print("ML-DSA-%d, %s table, %s: %d releases in %d; lean %.4f +- %.4f%s; coefficients of s1 right, of %d, after a quarter, a half and all: %d, %d, %d; a forgery: %s" % (
            name, kind, "%d bits, k %d" % (m, k >> n - m) + ", a listed row" * (m == n) if m else "no test, k %d" % k, s["n"], count, mean, mean / out[m][0],
            "; %d beyond the far end, which lies at %.1f B" % (s["far"], (30 * forms[m][0] / 64 - LEVEL) / LEVEL * 9.05) if m else "", s1.size, *right, out[m][2]), flush=True)
    return out


one, four = dict(k=1, dealers=2, weight=2, f=1), next(m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"]) == (8, 4, 17))
print("1. Signing at full size")
results = [run(44, 3, 1, "short", 16, 88, 17, 5, 5, 200, 1, one), run(44, 17, 8, "long", 16, 64, 18, 7, 5, 200, 2, four), run(44, 17, 8, "short", 16, 80, 18, 7, 5, 100, 8, four, rides=True), run(87, 3, 1, "short", 16, 320, 17, 6, 6, 200, 3), run(87, 17, 8, "short", 16, 320, 19, 7, 6, 200, 4),
           run(87, 13, 12, "long", 17, 320, 19, 8, 6, 100, 5), run(44, 3, 1, "short", 16, 88, 17, 5, 5, 100, 6, one, margin=False), run(87, 3, 1, "short", 16, 320, 17, 6, 6, 100, 7, margin=False)]
results.append(min(TURNED.values()) > 2)
print("2. The margin of the window")
for margin in (False, True):
    results += [wraps(44, 3, 1, 17, 5, 5, (16, 17, 18), 900, 9, margin, one), wraps(87, 17, 8, 19, 7, 6, (18, 19, 20), 400, 10, margin)]
print("3. The test and the ring: releases in tests, and the lean of a response along c s1, in deviations of the response")
x, y = responses(44, "short", 16, 80, (16, 15, 14, 13), 2 ** 18, 11), responses(87, "long", 17, 320, (17, 16, 15), 2 ** 20, 12)
results += [x[None][0] > 4, y[None][0] > 4, abs(x[16][0]) < 3, abs(y[17][0]) < 3, x[16][1:] == y[17][1:] == (0, False), x[14][1] > 0, x[13][0] > 10, y[15][2]]
print("the runs hold and the controls fail:", all(results))
sys.exit(0 if all(results) else 1)
