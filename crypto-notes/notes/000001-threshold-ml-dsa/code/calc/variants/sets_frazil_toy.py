"""A model of Frazil at full size under the stock verifiers of ML-DSA-44 and ML-DSA-87 (proofs/other-sets-frazil.md).

Run:  python3 sets_frazil_toy.py   (about six minutes)

It follows moulin_tables_toy.py. Tables, lifts to few bits, shares in the ring, noise on panels, the sums e and J, Pick with its shift,
scaled pieces, the kit, the walk, lists, their order and reclaim are real, and floats stand for exact Gaussians. 2,000 pieces stand for the
sets of f, but in part 3. Gates run in the clear, pads are uniform terms with the true sum, and keys and locks are left out. The controls fail or leak.
No party refuses anything here, so two controls are identities on values. sets_frazil_inputs.py plays them with parties, beside the rules.
"""
import copy
import hashlib
import sys
from math import ceil, lcm

from _sets import Q, Set, centre, intt, message_rep, ntt
from _sets_frazil import FILTER, HOEFF, NEAR, PRIME, ROW, SMOOTH
from _sets_frazil_math import DIGITS, LARGE, TW, V, deal, exp, log2, mexp, mpf, np, prod, rows_table, sqrt
from _sets_pick import Pick

bad, RING, alias = [], 22, V["alias"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def star(x, s):
    y = np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()
    return np.rint((np.fft.ifft(y.sum(0)) * TW.conj()).real).astype(np.int64)


times = lambda c, s: np.rint((np.fft.ifft(np.fft.fft(c * TW) * np.fft.fft(s.reshape(-1, 256) * TW)) * TW.conj()).real).astype(np.int64).ravel()
times_q = lambda c, v: intt(ntt(c) * ntt(v.reshape(-1, 256)) % Q).ravel()


def scaled(x, m, to, coin):
    """floor((to x + coin) / m), exactly, for values under 2^50."""
    x, coin = np.asarray(x, np.int64), np.asarray(coin, np.int64)
    est = np.floor(x.astype(np.float64) * (to / m)).astype(np.int64)
    with np.errstate(over="ignore"):
        rest = (x.astype(np.uint64) * np.uint64(to) + coin.astype(np.uint64) - est.astype(np.uint64) * np.uint64(m)).astype(np.int64)
    return est + rest // m


def split(rng, total, count, m):
    a = rng.integers(0, m, (count, len(total)))
    a[-1] = (total - a[:-1].sum(0)) % m
    return a


class Consts:
    def __init__(s, key, f, T1, T2, r, pieces=2000, last=101, one=1, less=0):
        row = ROW[key]
        s.__dict__.update(row, f=f, T1=T1, T2=T2, r=r, pieces=pieces, last=last, one=one, less=less, S=Set(row["set"]), ring=row["n"] + 1, P=PRIME[row["set"]], primes=LARGE)
        S, s.ks = s.S, (s.k1, s.k)
        s.size, s.d = (256 * S.L, 256 * S.K), [k * Q / 2 ** s.n for k in s.ks]
        s.tabs = [rows_table(s.t[i], s.var[i], s.m[i], s.idx[i], 1) for i in (0, 1)]
        s.rows = [np.array([x for _, x in sorted(deal(s.tabs[i][0], s.t[i], 2 ** s.idx[i]).items())]) for i in (0, 1)]
        s.g, s.L, s.B = (s.P - 1) // (2 * lcm(*s.ks) * Q), 2 ** s.n / (s.v[0] * s.d[0]), s.nu / (sqrt(s.v[0]) * s.d[0])
        s.V = [(s.s[i] * s.d[i] ** 2 + SMOOTH[S.name][i]) / ((T1, T2)[i] - f) for i in (0, 1)]
        s.m0, W2 = s.P if s.form == 3 else prod(s.primes), S.TAU + S.TAU ** 2 + 4 * FILTER[S.name]
        s.margin = s.L * (HOEFF[S.name] * sqrt(pieces * (2.0 ** -44 + (s.form == 2) * W2 / s.m0 ** 2)) + 2.0 ** -18)
        s.up, s.low = ceil((s.level * s.B + s.margin) / s.L * 2 ** 40), RING - int(log2(s.G))
        u, at, s.digits = mpf(s.L) / 2 ** RING, 1, []
        for w, b in DIGITS[s.G]:
            x = [mexp(-u * j * 2 ** at) for j in range(2 ** w)]
            mass = [int(v / sum(x) * 2 ** (w + b) + 0.5) for v in x]
            mass[0] += 2 ** (w + b) - sum(mass)
            s.digits.append((at, 2 ** w, b) + alias(mass, b)[:2])
            at += w
        s.step, s.inv = int(mexp(-mpf(s.L) / s.G) * 2 ** 47 + 0.5), [pow(prod(s.primes) // p, -1, p) for p in s.primes]

    def nonce(s, rng):
        """The odd integers of both parts, and the wires that lifts to few bits give for them modulo the ring."""
        xs, wires = [], []
        for i, n in enumerate(s.size):
            mag, sg = s.rows[i][np.minimum(rng.geometric(0.5, n), s.t[i] + 1) - 1, rng.integers(0, 2 ** s.idx[i], n)], rng.integers(0, 2, n)
            lift = lambda b, e: b + (rng.integers(0, 64, n) << e - s.less * (i == 0))
            xs.append((2 * mag + 1) * (1 - 2 * sg))
            wires.append((1 + sum(lift((mag >> j & 1) ^ sg, s.n - j) << j + 1 for j in range(s.m[i])) - (lift(sg, s.n - s.m[i]) << s.m[i] + 1)) % 2 ** s.ring)
        return np.concatenate(xs), np.concatenate(wires)

    def coin(s, rng):
        lo, hi = int(rng.integers(2)), 0
        for at, size, b, keep, to in s.digits:
            j = int(rng.integers(size))
            lo += (j if rng.integers(2 ** b) < keep[j] else to[j]) << at
        while hi < s.G - 1 - s.k0 and rng.integers(2 ** 47) < s.step:
            hi += 1
        return lo, hi

    def bits_of(s, o, hi): return [int(((o >> s.low) - j - s.k0 - 1) % s.G + s.k0 + 1 - s.G + hi >= 0) for j in range(s.G)]
    def first(s, D): return -(-s.G * ((D << 40) + s.up * s.P) // (s.P << 40)) % s.G
    def walk(s, v): return sum((2 * s.last * (v % p * i % p) + p) // (2 * p) for p, i in zip(s.primes, s.inv)) % s.last
    def arc(s, d): return -(-s.G * (((2 * d + 5) << 40) + 2 * s.last * s.up) // (2 * s.last << 40)) % s.G
    def long(s, nu): return nu[:s.size[0]] @ nu[:s.size[0]] + s.rho * (nu[s.size[0]:] @ nu[s.size[0]:])
    def theta(s, x, nu): return -(x @ nu / 2 + s.long(nu) / (2 * s.d[0])) / (s.v[0] * s.d[0])


class Key:
    def __init__(k, C, rng):
        S, n = C.S, C.size[0]
        while True:
            k.__dict__.update(S.keygen(rng))
            k.s = np.concatenate([k.s1.ravel(), k.s2.ravel()])
            k.gam = (C.weights[0] * star(k.s[:n], k.s[:n]) + C.weights[1] * star(k.s[n:], k.s[n:]))[:128]
            if k.gam[0] <= C.caps[0] and (k.gam[1:] ** 2).sum() <= C.caps[1]:
                break
        k.S, k.P, k.t = S, Pick(S, k.A, NEAR[S.name, 16], FILTER[S.name]), k.t.ravel()

    def mul(k, v): return k.S.times(k.A, v.reshape(-1, 256)).ravel()

    def pick(k, mu, held, seed):
        b = np.frombuffer(hashlib.shake_256(seed).digest(2600), np.uint8)
        y = (b[b < 252][:256 * k.S.L] % 9).astype(np.int64) - 4
        o, w1, ct, c, cc = k.P.pick(mu, (held + k.P.rd(k.mul(y))) % k.P.m)
        return y + k.P.vector(o), w1, ct, c, np.concatenate([cc[:1], 2 * cc[1:]])

    def finish(k, msg, z, w1, ct, c):
        """The signature if the format holds and the stock verifier accepts; None if the format fails; False if it refuses."""
        S, z = k.S, centre(z, Q)
        h = S.high_bits((k.mul(z) - times_q(c, k.t1 << 13)) % Q) != w1
        if h.sum() > S.OMEGA or abs(z).max() >= S.G1 - S.BETA:
            return None
        sig = S.sig_encode(ct, z, h.reshape(-1, 256))
        return sig if S.stock_verify(k.pk, msg, sig) else False


class Attempt:
    def __init__(a, C, K, rng):
        n, f, n1 = C.ring, C.f, C.size[0]
        (a.x, wire), a.tested = C.nonce(rng), 0
        u = (star((wire - 1 + C.one) & 255, K.s) + (star((wire - 1 + C.one) >> 8, K.s) << 8)) % 2 ** n
        r = rng.integers(0, 2 ** n, (C.pieces, 256))
        e, half = (u - r.sum(0)) % 2 ** n, 2 ** (n - 1)
        a.u = (scaled(r, 2 ** n, C.m0, rng.integers(0, 2 ** n, r.shape) if C.form == 2 else half + 0 * r).sum(0) + scaled(e, 2 ** n, C.m0, half + 0 * e)) % C.m0
        if C.form == 2:
            g = rng.integers(0, C.P, (C.pieces, 128))
            e = (C.g * K.gam - g.sum(0)) % C.P
            a.gam, a.kit = (scaled(g, C.P, C.m0, rng.integers(0, C.P, g.shape)).sum(0) + scaled(e, C.P, C.m0, C.P // 2 + 0 * e)) % C.m0, kit(C, rng)
        else:
            a.gam = C.g * K.gam % C.P
        a1, a2 = split(rng, C.k1 * wire[:n1], C.T1, 2 ** n), split(rng, C.k * wire[n1:], C.T2, 2 ** n)
        y, yp = (np.rint(Q * x / 2 ** n + rng.normal(0, v ** .5, x.shape)).astype(np.int64) for x, v in zip((a1, a2), C.V))
        a.mu = rng.integers(0, Q, n1)
        m1, m2 = split(rng, a.mu, C.T1, Q), split(rng, K.mul(a.mu), C.T2, Q)
        sent, d = (y - m1) % Q, (yp + m2) % Q
        a.e, J = sent.sum(0) % Q, ((d << C.r) // Q).sum(0) % 2 ** C.r
        a.w = K.P.rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + K.mul(a.e)) % Q)
        a.eH, a.yp = (sent[f:].sum(0) - m1[:f].sum(0)) % Q, yp[f:].sum(0)
        a.omega = (d[f:].sum(0) + m2[:f].sum(0) + K.mul(a.eH)) % Q
        a.wide = centre(y.sum(0), Q).std(), centre(yp.sum(0), Q).std()

    def T(a, C, c, w): return (int(c @ a.u) + sum(int(i) * int(j) for i, j in zip(w, a.gam))) % C.m0


def kit(C, rng):
    m = rng.integers(0, C.m0, C.pieces)
    rho, o, (lo, hi) = int(scaled(m, C.m0, 2 ** RING, rng.integers(0, C.m0, m.shape)).sum()), int(rng.integers(2 ** RING)), C.coin(rng)
    e = (o - lo - rho) % 2 ** RING
    return (int(m.sum()) + (C.m0 * e + 2 ** (RING - 1) >> RING)) % C.m0, C.bits_of(o, hi)


def run(C, M, T, count, width, seed):
    rng, n1 = np.random.default_rng(seed), C.size[0]
    K, pool, st = Key(C, rng), [], dict.fromkeys(("tests", "passed", "bodies", "rounds", "ok", "refused", "wrong", "again", "gap", "model", "other"), 0)
    for i in range(count):
        msg, done = b"m%d" % i, False
        mu = message_rep(K.pk, msg)
        while not done:
            while len(pool) < 16:
                pool.append(Attempt(C, K, rng))
            order, pool, coin, at = pool[:16], pool[16:], rng.bytes(64), 0
            st["rounds"] += C.form - 1

            def value(j):
                a = order[j]
                p = K.pick(mu, a.w, coin + bytes([j]))
                r, bits = a.kit if C.form == 2 else kit(C, rng)
                st["again"] += hasattr(a, "seen")
                a.seen = True
                return p, (a.T(C, p[3], p[4]) + r) % C.m0, bits
            masked = {j: value(j) for j in range(width)} if C.form == 3 else {}
            while at < 16:
                now = range(at, min(at + width, 16))
                got = masked if C.form == 3 else {j: value(j) for j in now}
                st["rounds"] += 1
                st["bodies"] += len(now)
                masked = {j: value(j) for j in range(now[-1] + 1, min(now[-1] + 1 + width, 16))} if C.form == 3 else {}
                for j in now:
                    a, ((pub, w1, ct, c, w), v, bits) = order[j], got[j]
                    a.tested += 1
                    assert a.tested == 1
                    nu = times(c, K.s)
                    index = C.first(v) if C.form == 3 else C.arc(C.walk(v))
                    st["gap"] = max(st["gap"], abs(((a.T(C, c, w) / C.m0 + C.theta(a.x, nu) / C.L + .5) % 1 - .5) * C.L))
                    st["model"] += exp(-((index / C.G - v / C.m0) % 1) * C.L)
                    st["tests"] += 1
                    if bits[index]:
                        st["passed"] += 1
                        opened = (a.mu + nu[:n1]) % Q
                        st["wrong"] += int(((a.omega - K.mul(opened + a.eH) + times_q(c, K.t) - a.yp - nu[n1:]) % Q != 0).sum())
                        sig = K.finish(msg, opened + a.e + pub, w1, ct, c)
                        st["ok"], st["refused"], done = st["ok"] + bool(sig), st["refused"] + (sig is False), bool(sig)
                        st["other"] += bool(sig) and C.S.stock_verify(K.pk, msg + b"!", sig)
                        pool, at = order[j + 1:] + pool, 99
                        break
                at = max(at, now[-1] + 1)
    t = st["tests"]
    p, want, fit = st["passed"] / t, st["model"] / t, count / st["passed"]
    print(f"   widths {a.wide[0]:.0f} and {a.wide[1]:.0f}; tested {t / count:.2f}, bodies {st['bodies'] / count:.2f}, rounds {st['rounds'] / count:.2f}; test {p:.3f} (model {want:.3f}), format {fit:.3f}; "
          f"{st['again']} listings under a second coin; T and theta differ by 2^{log2(st['gap']):.1f} nat at most (margin 2^{log2(C.margin):.1f})")
    check(f"ML-DSA-{C.S.name}, {C.form} rounds, {T} of {M} beside {C.f}: {st['ok']} of {count} verify, none refused, none on another message, and the second part follows from the opened sum in all {st['passed']} releases",
          st["ok"] == count and not st["refused"] and not st["wrong"] and not st["other"] and abs(p - want) < 4 * sqrt(.25 / t) and st["gap"] < C.margin)
    return K, rng


def divide(a, c):
    """a / c modulo q, at the roots."""
    inv = np.array([pow(int(v), -1, Q) for v in ntt(c)])
    return centre(intt(ntt(a.reshape(-1, 256)) * inv % Q), Q).ravel()


def lean(C, count):
    """The lean of each part of a response along its shift, in deviations, for the longest of 200 shifts. The kit runs on integers."""
    rng, n1 = np.random.default_rng(8), C.size[0]
    K = Key(C, rng)
    cs = [c for c in (C.S.sample_in_ball(rng.bytes(C.S.CT)) for _ in range(200)) if (star(c, c)[1:128] ** 2).sum() <= FILTER[C.S.name]]
    pool = sorted((times(c, K.s) for c in cs), key=C.long)
    nu = pool[-1]
    xs = [np.arange(-len(t[0]), len(t[0])) + .5 for t in C.tabs]
    ps = [np.array([t[0][int(abs(v))] / 2.0 ** (t[1] + 1) for v in x]) for t, x in zip(C.tabs, xs)]
    look = [np.repeat(x, np.diff(np.rint(np.concatenate([[0], np.cumsum(p)]) * 2 ** 16).astype(int))).astype(np.float32) for x, p in zip(xs, ps)]
    parts = nu[:n1], nu[n1:]
    t = np.array([np.concatenate([x[rng.integers(0, 2 ** 16, (2000, len(v)), np.uint16)] @ v.astype(np.float32) for _ in range(count // 2000)]) for x, v in zip(look, parts)], np.float64).T
    norm, step = np.sqrt([v @ v for v in parts]), np.array(C.d)
    th = -(t.sum(1) + C.long(nu) / (2 * C.d[0])) / (C.v[0] * C.d[0])
    z = (t / norm + rng.normal(0, 1, t.shape) * np.sqrt(C.s) + norm / step) / np.sqrt(np.array(C.v) + C.s)
    v = rng.integers(0, C.m0, 20000)
    index, at = np.array([C.first(int(x)) if C.form == 3 else C.arc(C.walk(int(x))) for x in v]), rng.integers(0, 20000, count)
    rho, E = np.floor(((v[at] / C.m0 + th / C.L) % 1) * 2 ** RING + rng.random(count)).astype(np.int64), np.floor(rng.exponential(size=count) / C.L * 2 ** RING).astype(np.int64)
    ok = (((rho + E % 2 ** C.low) % 2 ** RING >> C.low) - index[at] - C.k0 - 1) % C.G + C.k0 + 1 - C.G + np.minimum(E >> C.low, C.G - 1 - C.k0) >= 0
    aim = np.exp(th - ((index[at] / C.G - v[at] / C.m0) % 1) * C.L)
    (a, sa), (b, sb) = ((x.mean(0), 1 / sqrt(len(x))) for x in (z[ok], z))
    check(f"ML-DSA-{C.S.name}, {C.form} rounds: the kit passes {ok.mean():.4f} of {count:,} draws, aim {aim.mean():.4f}; lean of the two parts under the test {a[0]:.4f}, {a[1]:.4f} +- {sa:.4f}, and with no test (control) {b[0]:.4f}, {b[1]:.4f}",
          abs(ok.mean() - aim.mean()) < 2 / sqrt(count) and (abs(a) < 3.5 * sa).all() and (b > 4 * sb).all())
    rate = [sum(np.log1p((p * (np.cosh(np.outer(y / (C.v[0] * C.d[0]), x)) - 1)).sum(1)).sum() for x, p, y in zip(xs, ps, (w[:n1], w[n1:]))) for w in (pool[-1], pool[0])]
    full = [r - C.long(w) / (2 * C.v[0] * C.d[0] ** 2) for r, w in zip(rate, (pool[-1], pool[0]))]
    check(f"   ln of the pass rate for a long and a short shift: {full[0]:.0e}, {full[1]:.0e}; with no term in Gamma (control) {rate[0]:.2e}, {rate[1]:.2e}", max(map(abs, full)) < 1e-12 and rate[0] - rate[1] > 1e-4)


print("1. Signing")
for name, rows in ((44, ((11, 13, 12), (2, 2, 11), (13, 17, 13), (5, 7, 12))), (87, ((10, 13, 12), (2, 2, 11), (10, 13, 12), (4, 6, 11)))):
    C = Consts((name, 3), 8, *rows[0])
    K, rng = run(C, 25, 17, 120, 2, 1)
    run(Consts((name, 3), 1, *rows[1]), 4, 3, 60, 2, 2)
    run(Consts((name, 2), 8, *rows[2]), 25, 17, 120, 3, 3)
    run(Consts((name, 2), 3, *rows[3]), 10, 7, 60, 3, 4)
    a, (c, c2), n1 = Attempt(C, K, rng), (C.S.sample_in_ball(rng.bytes(C.S.CT)) for _ in range(2)), C.size[0]
    found = divide(((a.mu + times(c, K.s[:n1])) - (a.mu + times(c2, K.s[:n1]))) % Q, c - c2)
    check(f"control on values, two responses of one nonce give {int((found == K.s[:n1]).sum()):,} of {n1:,} coefficients of s1", (found == K.s[:n1]).all())
    D, gaps, aims = Consts((name, 3), 8, *rows[0], one=0), [], []
    for _ in range(40):
        a, c = Attempt(D, K, rng), C.S.sample_in_ball(rng.bytes(C.S.CT))
        cc, nu = star(c, c)[:128], times(c, K.s)
        gaps.append(((a.T(D, c, np.concatenate([cc[:1], 2 * cc[1:]])) / D.m0 + D.theta(a.x, nu) / D.L + .5) % 1 - .5) * D.L)
        aims.append(-nu.sum() * D.L / 2 ** D.ring)
    check(f"control, with the constant 1 left out of u the number misses theta by up to {max(map(abs, gaps)):.4f} nat, which is the sum of all entries of c s", max(map(abs, gaps)) > 1e-3 and max(abs(x - y) for x, y in zip(gaps, aims)) < 1e-9)
    less = {44: 5, 87: 3}[name]
    D, gaps, good, equal = Consts((name, 3), 8, *rows[0], less=less), [], 0, 0
    for i in range(20):
        twin = Attempt(C, K, copy.deepcopy(rng))      # the same draws on true lifts
        a, mu = Attempt(D, K, rng), message_rep(K.pk, b"short")
        equal += all((x == y).all() for x, y in ((a.x, twin.x), (a.mu, twin.mu), (a.e, twin.e), (a.w, twin.w))) and (a.u != twin.u).any()
        pub, w1, ct, c, w = K.pick(mu, a.w, rng.bytes(64))
        nu = times(c, K.s)
        gaps.append(abs((a.T(D, c, w) / D.m0 + D.theta(a.x, nu) / D.L + .5) % 1 - .5) * D.L)
        good += bool(K.finish(b"short", a.mu + nu[:n1] + a.e + pub, w1, ct, c))
    check(f"control, with the lifts of the wide part {less} bits shorter {equal} of 20 attempts have the commitment and the response of true lifts on the same draws, {good} verify, and the number misses theta by {np.median(gaps):.2f} nat in the median", equal == 20 and good > 16 and np.median(gaps) > 0.01)
    reply = star(np.ones(len(K.s), np.int64), K.s) % 2 ** C.ring
    twice = centre(reply - np.concatenate([-reply[-1:], reply[:-1]]), 2 ** C.ring)
    total = K.s.reshape(-1, 256).sum(0)
    check("control on values, fill that keeps the constant 1 shows the sum of all polynomials of the key", (twice == 2 * np.concatenate([total[:1], -total[:0:-1]])).all())
w = np.arange(Q)
high = Set(44).high_bits(w)
(one, none), (two, over) = ((1 / (x != high).mean(), (x > 43).mean()) for x in (((2 * m * w + Q) // (2 * Q) + cell // 2) % m // cell for m, cell in ((11264, 256), (2 ** 14, 372))))
check(f"on ML-DSA-44, over all residues, the cells of 256 modulo 11,264 miss the high bits at one in {one:.0f}, and cells of 372 modulo 2^14 (control) at one in {two:.0f}, with the value 44, which no verifier forms, at one in {1 / over:,.0f}",
      one > 500 and not none and two < 50)


class Cells(Pick):
    """Pick on any modulus and cell, scored in numpy."""

    def __init__(p, K, m, cell):
        super().__init__(K.S, K.A, round(NEAR[44, 16] * cell / 256), FILTER[44])
        p.m, p.cell = m, cell
        p.f, p.s = (p.rd(x).astype(np.int32) for x in (p.first, p.second))
        p.fine = np.maximum(0, abs((np.arange(m) + cell // 2) % m % cell - cell // 2) - p.near) ** 2

    def scores(p, w): return np.concatenate([p.fine[(p.f + (w + row).astype(np.int32)) % p.m].sum(1) for row in p.s])


def untested(key, rows, count, cells=(), less=0):
    """Responses with no test at 17 of 25: how many verify, and how many have high bits over 43."""
    C, rng, good, over = Consts(key, 8, *rows, pieces=20, less=less), np.random.default_rng(12), 0, 0
    K = Key(C, rng)
    K.P = Cells(K, *cells) if cells else K.P
    for _ in range(count):
        a = Attempt(C, K, rng)
        pub, w1, ct, c, _ = K.pick(message_rep(K.pk, b"m"), a.w, rng.bytes(64))
        good, over = good + bool(K.finish(b"m", a.mu + times(c, K.s)[:C.size[0]] + a.e + pub, w1, ct, c)), over + bool((w1 > 43).any())
    return good, over


(one, _), (two, over) = (untested((44, 3), (11, 13, 12), 60, x) for x in ((11264, 256), (2 ** 14, 372)))
check(f"   with Pick on these cells {one} of 60 responses verify, and {two} on cells of 372 (control), where {over} hold the value 44", one > 54 and two < 45)
got = [untested(key, rows, 20, less=less)[0] for key, rows, less in (((44, 3), (11, 13, 12), 6), ((44, 2), (13, 17, 13), 1), ((87, 3), (10, 13, 12), 4))]
check("control, with lifts that lose one bit more than the power of two in k_1 (six bits at 32, one at 35, four at 168) %d, %d and %d of 20 responses verify" % tuple(got), not any(got))
print("2. What a response shows")
for key in ((44, 3), (44, 2), (87, 3), (87, 2)):
    C, rng, got, aim, short = Consts(key, 8, 12, 17, 12, pieces=20), np.random.default_rng(6), 0, 0, 0
    for _ in range(30000):      # the kit with its own tables, at theta = 0
        v, bits = kit(C, rng)
        j = C.first(v) if C.form == 3 else C.arc(C.walk(v))
        got, aim, short = got + bits[j], aim + exp(-((j / C.G - v / C.m0) % 1) * C.L), short + bits[(j - 1) % C.G]
    check(f"ML-DSA-{key[0]}, {key[1]} rounds: kits from their tables pass {got / 3e4:.4f} of 30,000 at theta = 0, aim {aim / 3e4:.4f}" + (f"; one cell lower (control) {short / 3e4:.4f}" if key[1] == 2 else ""),
          abs(got - aim) / 3e4 < 0.009 and (key[1] == 3 or (short - aim) / 3e4 > 0.03))
    lean(Consts(key, 8, 12, 17, 12), 400000)
print("3. The number on all 1,081,575 pieces of 17 of 25")


def form(C, rng, value, m, plain):
    """The scaled form of a drawn value modulo m with that of its reply, as in an attempt, on 10,000 pieces at a time."""
    total = hat = 0 * value
    for at in range(0, C.pieces, 10000):
        r = rng.integers(0, m, (min(10000, C.pieces - at), len(value)))
        total, hat = (total + r.sum(0)) % m, (hat + scaled(r, m, C.m0, m // 2 + 0 * r if plain else rng.integers(0, m, r.shape)).sum(0)) % C.m0
    return (hat + scaled((value - total) % m, m, C.m0, m // 2 + 0 * value)) % C.m0


for key in ((44, 3), (44, 2), (87, 3), (87, 2)):
    C, rng, gap = Consts(key, 8, 12, 17, 12, pieces=1081575), np.random.default_rng(11), []
    K = Key(C, rng)
    a = Attempt.__new__(Attempt)
    a.x, wire = C.nonce(rng)
    a.u = form(C, rng, (star(wire & 255, K.s) + (star(wire >> 8, K.s) << 8)) % 2 ** C.ring, 2 ** C.ring, C.form == 3)
    a.gam = C.g * K.gam % C.P if C.form == 3 else form(C, rng, C.g * K.gam % C.P, C.P, False)
    while len(gap) < 200:
        c = C.S.sample_in_ball(rng.bytes(C.S.CT))
        cc = star(c, c)[:128]
        if (cc[1:] ** 2).sum() <= FILTER[C.S.name]:
            gap.append(abs((a.T(C, c, np.concatenate([cc[:1], 2 * cc[1:]])) / C.m0 + C.theta(a.x, times(c, K.s)) / C.L + .5) % 1 - .5) * C.L)
    check(f"ML-DSA-{key[0]}, {key[1]} rounds: T and theta differ by 2^{log2(max(gap)):.1f} nat at most, on one nonce under 200 admitted challenges (margin 2^{log2(C.margin):.1f})", max(gap) < C.margin)
sys.exit(1 if bad else 0)
