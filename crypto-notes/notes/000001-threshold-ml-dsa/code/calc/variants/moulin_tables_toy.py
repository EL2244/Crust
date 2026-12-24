"""A model of Frazil (proofs/frazil.md) at full size, under a stock verifier.

Run:  python3 moulin_tables_toy.py   (about three minutes)

Tables, shares in the two rings, noise on panels, the sums e and J, Pick with its shift, scaled pieces, the kit, the walk, lists, chains
and reclaim are real, and floats stand for exact Gaussians. 2,000 pieces stand for the sets of f. Gates run in the clear, pads are uniform
terms with the true sum, and keys and locks are left out (moulin_tables_points.py has them). Part 1 signs. Part 2 reads what the cheaters
see of a response, on values, with tables cut to 16 bits and a coin that rounds an exponential draw down. Part 3 computes by formulas what the roundings leave.
The last line of part 1 divides two responses that it forms from the key (frazil_more_moves.py plays this on messages). The controls leak.
"""
from math import exp, expm1, log

from _moulin_tables import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def split(rng, total, count, m):
    a = rng.integers(0, m, (count, len(total)))
    a[-1] = (total - a[:-1].sum(0)) % m
    return a


class Attempt:
    """A nonce, its scaled product with the key, and the opened commitment."""

    def __init__(a, C, K, rng):
        n, f = C.n, C.f
        a.x, a.tested = C.nonce(rng), 0
        r = rng.integers(0, 2 ** n, (C.pieces, 256))
        e = (K.u(a.x) - r.sum(0)) % 2 ** n
        coin = rng.integers(0, 2 ** n, r.shape) if C.form == 2 else 2 ** (n - 1) + 0 * r
        a.u = (scaled(r, 2 ** n, C.m0, coin).sum(0) + scaled(e, 2 ** n, C.m0, 2 ** (n - 1) + 0 * e)) % C.m0
        if C.form == 2:
            g = rng.integers(0, C.P, (C.pieces, 128))
            e = (C.g * K.gam - g.sum(0)) % C.P
            a.gam, a.kit = (scaled(g, C.P, C.m0, rng.integers(0, C.P, g.shape)).sum(0) + scaled(e, C.P, C.m0, C.P // 2 + 0 * e)) % C.m0, kit(C, rng)
        else:
            a.gam = C.g * K.gam % C.P
        a1, a2 = split(rng, C.k1 * a.x[:1280], C.T1, 2 ** n), split(rng, C.k2 * a.x[1280:], C.T2, 2 ** C.n2)
        y = np.rint(Q * a1 / 2 ** n + rng.normal(0, C.V1 ** .5, a1.shape)).astype(np.int64)
        yp = np.rint(Q * a2 / 2 ** C.n2 + rng.normal(0, C.V2 ** .5, a2.shape)).astype(np.int64)
        a.mu = rng.integers(0, Q, 1280)
        m1, m2 = split(rng, a.mu, C.T1, Q), split(rng, K.A.times(a.mu), C.T2, Q)
        sent, d = (y - m1) % Q, (yp + m2) % Q
        a.e, J = sent.sum(0) % Q, ((d << C.r) // Q).sum(0) % 2 ** C.r
        a.w = rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + K.A.times(a.e)) % Q)
        a.eH, a.yp = (sent[f:].sum(0) - m1[:f].sum(0)) % Q, yp[f:].sum(0)      # the first f of each panel are the cheaters
        a.omega = (d[f:].sum(0) + m2[:f].sum(0) + K.A.times(a.eH)) % Q
        a.wide = centre(y.sum(0), Q).std(), centre(yp.sum(0), Q).std()

    def T(a, C, c, w): return (int(c @ a.u) + sum(int(i) * int(j) for i, j in zip(w, a.gam))) % C.m0


def kit(C, rng):
    """The mask, its hidden rounding, and the verdict bits. No adder: o is drawn, and o - E_lo - rho opens."""
    m = rng.integers(0, C.m0, C.pieces)
    rho, o, (lo, hi) = int(scaled(m, C.m0, 2 ** RING, rng.integers(0, C.m0, m.shape)).sum()), int(rng.integers(2 ** RING)), C.coin(rng)
    e = (o - lo - rho) % 2 ** RING
    return (int(m.sum()) + (C.m0 * e + 2 ** (RING - 1) >> RING)) % C.m0, C.bits_of(o, hi)


def run(C, M, T, count, K_, seed):
    rng = np.random.default_rng(seed)
    K, pool, st = Key(rng), [], dict.fromkeys(("made", "tests", "passed", "bodies", "kits", "rounds", "ok", "refused", "wrong", "again", "gap", "bare", "walk", "model", "lists"), 0)
    for i in range(count):
        msg, done = b"m%d" % i, False
        mu = message_representative(K.pk, msg)
        while not done:
            while len(pool) < 16:
                pool.append(Attempt(C, K, rng))
            order, pool, coin, at, masked = pool[:16], pool[16:], rng.bytes(64), 0, {}
            st["lists"] += 1
            st["rounds"] += 1

            def value(j):      # the challenge of position j and its masked number
                a = order[j]
                p = K.pick(mu, a.w, coin + bytes([j]))
                r, bits = a.kit if C.form == 2 else kit(C, rng)
                st["kits"] += C.form == 3
                st["again"] += hasattr(a, "seen")
                a.seen = True
                return p, (a.T(C, p[3], p[4]) + r) % C.m0, bits
            if C.form == 3:
                masked = {j: value(j) for j in range(K_)}
                st["rounds"] += 1
            while at < 16:
                now = range(at, min(at + K_, 16))
                got = masked if C.form == 3 else {j: value(j) for j in now}
                st["rounds"] += 1
                st["bodies"] += len(now)
                masked = {j: value(j) for j in range(now[-1] + 1, min(now[-1] + 1 + K_, 16))} if C.form == 3 else {}
                for j in now:
                    a, ((pub, w1, ct, c, w), v, bits) = order[j], got[j]
                    a.tested += 1
                    assert a.tested == 1
                    nu = times(c, K.s)
                    th, index = C.theta(a.x, nu), C.first(v) if C.form == 3 else C.arc(C.walk(v))
                    for name, weights in (("gap", w), ("bare", -w)):      # the control turns the sign of the term in Gamma
                        st[name] = max(st[name], abs(((a.T(C, c, weights) / C.m0 + th / C.L + .5) % 1 - .5) * C.L))
                    st["walk"] = max(st["walk"], 0 if C.form == 3 else abs((C.walk(v) / C.last - v / C.m0 + .5) % 1 - .5) * C.last)
                    st["model"] += exp(-((index / C.G - v / C.m0) % 1) * C.L)
                    st["tests"] += 1
                    if bits[index]:
                        st["passed"] += 1
                        opened = (a.mu + nu[:1280]) % Q
                        st["wrong"] += int(((a.omega - K.A.times(opened + a.eH) + times_q(c, K.t) - a.yp - nu[1280:]) % Q != 0).sum())
                        sig = K.finish(msg, opened + a.e + pub, w1, ct, c)
                        st["ok"], st["refused"], done = st["ok"] + bool(sig), st["refused"] + (sig is False), bool(sig)
                        pool, at = order[j + 1:] + pool, 99      # reclaim
                        break
                at = max(at, now[-1] + 1)
    t = st["tests"]
    p, want = st["passed"] / t, st["model"] / t
    fit = count / st["passed"]
    rounds = (C.form - 1 + 1 / (1 - (1 - want) ** K_)) / fit
    print(f"   widths {a.wide[0]:.0f} and {a.wide[1]:.0f}; tested {t / count:.2f}, bodies {st['bodies'] / count:.2f}, kits {(st['kits'] or t) / count:.2f}, rounds {st['rounds'] / count:.2f} (model {rounds:.2f}); "
          f"test {p:.3f} (model {want:.3f}), format {fit:.3f}; {st['again']} listings under a second coin; T and theta differ by 2^{log2(st['gap']):.1f} nat at most (margin 2^{log2(C.margin):.1f}; control, with the term in Gamma turned 2^{log2(st['bare']):.1f})" + (f"; the walk is off by {st['walk']:.2f} steps at most" if C.form == 2 else ""))
    check(f"{C.form} rounds, {T} of {M} beside {C.f}: {st['ok']} of {count} verify, none refused, the second part follows from the opened sum in all {st['passed']} releases",
          st["ok"] == count and not st["refused"] and not st["wrong"] and abs(p - want) < 4 * sqrt(.25 / t) and st["gap"] < C.margin < st["bare"] and st["walk"] <= 2.5)
    return K, C, rng


def lean(C, count):
    """The lean of each part of a response along its shift, in deviations, for the longest of 200 shifts. The kit runs on integers."""
    rng = np.random.default_rng(8)
    K = Key(rng)
    cs = [c for c in (sample_in_ball(rng.bytes(48)) for _ in range(200)) if (star(c, c)[1:128] ** 2).sum() <= FILTER]
    size = lambda v: v[:1280] @ v[:1280] + WG * (v[1280:] @ v[1280:])
    pool = sorted((times(c, K.s) for c in cs), key=size)
    nu = pool[-1]
    look = [np.repeat(x.xs, np.diff(np.rint(np.concatenate([[0], np.cumsum(x.p)]) * 2 ** 16).astype(int))).astype(np.float32) for x in C.tab]      # the tables on 16 bits, for speed
    parts = nu[:1280], nu[1280:]
    t = np.array([np.concatenate([x[rng.integers(0, 2 ** 16, (2000, len(v)), np.uint16)] @ v.astype(np.float32) for _ in range(count // 2000)]) for x, v in zip(look, parts)], np.float64).T
    norm, step = np.sqrt([v @ v for v in parts]), np.array([C.d1, C.d2])

    def test(th):
        v = rng.integers(0, C.m0, count)
        index = np.array([C.first(int(x)) if C.form == 3 else C.arc(C.walk(int(x))) for x in v[:20000]])
        pickv = rng.integers(0, 20000, count)
        rho = np.floor(((v[pickv] / C.m0 + th / C.L) % 1) * 2 ** RING + rng.random(count)).astype(np.int64)
        E = np.floor(rng.exponential(size=count) / C.L * 2 ** RING).astype(np.int64)
        o = (rho + E % 2 ** C.low) % 2 ** RING
        aim = np.exp(th - ((index[pickv] / C.G - v[pickv] / C.m0) % 1) * C.L)
        return ((o >> C.low) - index[pickv] - C.k0 - 1) % C.G + C.k0 + 1 - C.G + np.minimum(E >> C.low, C.G) >= 0, aim
    theta = -(t[:, 0] + WU * t[:, 1] + size(nu) / (2 * C.d1)) / (C.var * C.d1)
    z = (t / norm + rng.normal(0, 1, t.shape) * np.sqrt(C.hid) + norm / step) / np.sqrt(C.vars + np.array(C.hid))
    ok, aim = test(theta)
    check(f"{C.form} rounds: the kit passes {ok.mean():.4f} of {count:,} draws, and its aim is {aim.mean():.4f}", abs(ok.mean() - aim.mean()) < 2 / sqrt(count))
    res = {"test": z[ok], "no test": z}
    out = {k: (v.mean(0), 1 / sqrt(len(v))) for k, v in res.items()}
    print("   lean of the two parts: " + "; ".join(f"{k} {m[0]:.4f}, {m[1]:.4f} +- {s:.4f}" for k, (m, s) in out.items()))
    check(f"{C.form} rounds: under the test neither part leans, and with no test both do", (abs(out["test"][0]) < 3.5 * out["test"][1]).all() and (out["no test"][0] > 4 * out["no test"][1]).all())
    rate = []
    for v in (pool[-1], pool[0]):
        rate.append(sum(np.log1p((x.p * (np.cosh(np.outer(y / (C.var * C.d1), x.xs)) - 1)).sum(1)).sum() for x, y in zip(C.tab, (v[:1280], WU * v[1280:]))))
    full = [r - size(v) / (2 * C.var * C.d1 ** 2) for r, v in zip(rate, (pool[-1], pool[0]))]
    check(f"ln of the pass rate for a long and a short shift: {full[0]:.1e}, {full[1]:.1e}; with no term in Gamma {rate[0]:.2e}, {rate[1]:.2e}", max(map(abs, full)) < 1e-12 and rate[0] - rate[1] > 1e-4)
    return K, cs


print("1. Signing")
K, C, rng = run(Consts(3, 8, 13, 17, 2000), 25, 17, 200, 3, 1)
run(Consts(3, 1, 3, 3, 2000, r=11), 4, 3, 100, 2, 2)
run(Consts(2, 8, 13, 17, 2000), 25, 17, 200, 4, 3)
run(Consts(2, 3, 5, 7, 2000, primes=SMALL), 10, 7, 200, 3, 4)
a, (c, c2) = Attempt(C, K, rng), (sample_in_ball(rng.bytes(48)) for _ in range(2))
found = centre(divide(((a.mu + times(c, K.s[:1280])) - (a.mu + times(c2, K.s[:1280]))) % Q, c - c2), Q)
check(f"control, a nonce that answers twice gives {int((found == K.s[:1280]).sum())} of 1,280 coefficients of s1", (found == K.s[:1280]).all())
print("2. What a response shows")
C3, C2 = Consts(3, 8, 13, 17, 2000), Consts(2, 8, 13, 17, 2000)
lean(C3, 500000)
K, cs = lean(C2, 500000)
print("3. Roundings of the hidden piece: the largest ln of the factor on the pass rate")
rng = np.random.default_rng(5)
two = lambda u, frac: np.log1p((1 - frac) * np.expm1(-u * frac) + frac * np.expm1(u * (1 - frac)))      # a two-valued error of mean 0
for C in (C3, C2):
    u, frac = C.L / 2 ** RING, rng.random(10000)
    fair, plain = two(u, frac).max(), u / 2
    check(f"{C.form} rounds, the kit on {RING} bits: 2^{log2(fair):.1f} with a coin in the rounding, 2^{log2(plain):.1f} with none (control)", fair < 2.0 ** -43 < 2.0 ** -30 < plain)
u, fair, plain = C2.L / C2.m0, [], []
exact = [(C2.g * int(x) % C2.P) * C2.m0 / C2.P for x in K.gam]
fixed = np.array([x - round(x) for x in exact])
for c in cs:
    w = np.concatenate([star(c, c)[:1], 2 * star(c, c)[1:128]])
    fair.append(two(u * np.concatenate([w, c]), rng.random(384)).sum())
    plain.append(u * (w @ fixed))
check(f"Gamma and u modulo M_0: 2^{log2(max(fair)):.1f} with coins; a lasting plain rounding of Gamma moves it by 2^{log2(np.std(plain)):.1f} with the challenge and the key (control)", max(fair) < 2.0 ** -42 < 2.0 ** -30 < np.std(plain))
sys.exit(1 if bad else 0)
