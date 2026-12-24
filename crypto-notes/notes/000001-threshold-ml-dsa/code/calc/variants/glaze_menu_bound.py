#!/usr/bin/env python3
"""The floor under Glaze's joint test at 2^44 attempts of each party, and the levers that do not pay (proofs/glaze-menu.md).
Run: python3 glaze_menu_bound.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about four minutes)

Controls: the bound returns two printed counts, the normal model returns six printed levels and misses them with no margin, both kinds of walks meet plain sampling,
the verifiers' bound is met by enumeration, the sign bound holds on all signs and fails with a negative diagonal, and the chance of a landing returns the rate of a pass.
"""
import itertools

from _glaze_menu_bound import *

by, ok = {r.no: r for r in ROWS}, True
half, ROOM = lambda h: 0.5, {"65": 0.87 * LN2, "87": 16.4 * LN2}
lack = lambda r, budget, **k: masked(r, half, None, budget, **k)
scaled = lambda r, x: r._replace(b5=round(1e5 * sqrt(x * r.fmt.tau * mean_gamma(r))))

if __name__ == "__main__":
    b, w = root["shift"](6.3, 1.41)
    seen = root["rests"](2.395, b, w.max(), equal=1, cuts=np.arange(7.6, 8.6, .05)), root["rests"](2.40, *root["row"](135000, 29000, 60000, 7.2, 1.475), "score", True, eps=2.0 ** -65.5, cuts=np.arange(7.8, 8.8, .05))
    gaps = [[abs(lack(by[n], MOST, edge=e) - by[n].level / 1e3) for n in (44, 57, 58, 45, 64, 65)] for e in (None, 0)]
    good = abs(seen[0] - 74.4) < 0.1 and abs(seen[1] - 57.4) < 0.1 and max(gaps[0]) < 0.008 < min(gaps[1])
    print("controls: %.1f and %.1f attempts (printed 74 and 57); the model of levels lies within %.3f nat of six rows, and %.3f or more off with no margin: %s" % (*seen, max(gaps[0]), min(gaps[1]), "hold" if good else "MISSED"))
    ok = ok and good

    r = by[44]
    m, each, fmt = lift(r), 0.6 / r.units, hints(r.fmt, RULE, r.dev2, r.dev0) * math.prod(boxes(r.fmt, r.dev1))
    x, y = levered(m, r.k, 16, 2, False, 1), levered(m, r.k, 32, 2, False, 1)
    coin, block, call = [(v - u) / (16 * r.k) for u, v in zip(x[0], y[0])], [u / r.k for u in x[1]], x[2]
    fixed_ = [u - 16 * r.k * c for u, c in zip(levered(m, r.k, 16, 1, False, 1)[0], coin)]
    ours = lambda n: [(n * (c + e) + a) / fmt / 1e3 for c, e, a in zip(coin, block, call)]
    print("1. Row 44: b_0 %.5f (%.3f of the reference), charge 2^%.1f for an attempt, format %.3f; an attempt: coin %.0f; %.0f B, block %.0f; %.0f; a call %.1f; %.1f kB; the fixed part of a session %.0f; %.0f kB"
          % (shift_of(r)[0], shift_of(r)[0] / 0.02028, log2(each), fmt, *coin, *block, call[0] / 1e3, call[1] / 1e3, fixed_[0] / 1e3, fixed_[1] / 1e3))
    print("   rests | latents; one score; the cut | kB at 750 B; at our cells | with coins and calls, sent; received | the same counts if the second deviation grows by 8%")
    for name, f, some in (("independent parts", 1, 0), ("some set, any exact rests", 2.209, 1), ("some set, groups of nine", 2.37, 1), ("some set, groups of five", 2.70, 1),
                          ("best sharing", 2.209, 0), ("2.40", 2.400, 0), ("groups of six", 2.568, 0), ("groups of five", 2.737, 0)):
        row = []
        for more in (1, 1.08):
            b, w = shift_of(r, more)
            row.append((some_set(f, b, w, each),) if some else (floor(f, b, w, each), floor(f, b, w, each, "score"), cut(17 * b * sqrt(f), each)))
        n = row[0][0]
        print("   %s | %s | %.1f; %.0f | %.0f; %.0f | %s" % (name, "; ".join("%.2f" % v for v in row[0]), n * 0.75, n * block[0] / 1e3, *ours(n), "; ".join("%.2f" % v for v in row[1])))
    b, w = shift_of(r)
    print("   at 2.40, error per pass 2^%.1f; at a charge of 0.32 nat: %.1f" % (
        log2(each * floor(2.4, b, w, each)), floor(2.4, b, w, 0.32 / r.units)))
    print("   on unequal rests, latents and one score: %s" % "; ".join("%.3f: %.1f, %.1f" % (f, floor(f, b, w, each, equal=False), floor(f, b, w, each, "score", False)) for f in (2.209, 2.400, 2.568, 2.737)))
    print("   with the whole room on one party, a charge of 0.6 / 2^44: some set %.1f; at 2.40 %.1f" % (some_set(2.209, b, w, 0.6 / 2 ** 44), floor(2.4, b, w, 0.6 / 2 ** 44)))

    rng = np.random.default_rng(1)
    g = spectrum(r, rng, 12)
    g /= g.mean(1, keepdims=True)
    sure = 1 + r.fmt.spread / 49 * g.std(1)
    far, tails, forms = np.array([longest(v, 49, r.fmt.spread, rng, 8) for v in g]), np.array([rare(v, 49, r.fmt.spread, rng, (10, 38))[0] for v in g]), np.array([normal_form(v, 49, rng, (38,))[0] for v in g])
    plain = []
    while len(plain) < 100000:
        at = rng.random((20000, 256)).argsort(1)[:, :49]
        p = np.abs(np.einsum("ct,ctz->cz", rng.choice([-1.0, 1.0], at.shape), ROOTS[at])) ** 2
        plain += list((p @ g[0] / 128 / 49)[((p - 49) ** 2).mean(1) <= r.fmt.spread ** 2])
    q10 = np.quantile(plain, 1 - 2.0 ** -10)
    good = abs(tails[0, 0] - q10) < 0.006
    ok = ok and good
    print("2. Shifts over their mean, on 12 drawn rests: the check's bound %.2f; the longest found %.2f (ratio %.3f); at 2^-38 %.2f (ratio %.3f); by the sign bound %.2f, over the check's bound on %d of 12; control at 2^-10: walks %.2f, sampling %.2f: %s"
          % (sure.mean(), far.mean(), (far / sure).mean(), tails[:, 1].mean(), (tails[:, 1] / sure).mean(), forms.mean(), (forms > sure).sum(), tails[0, 0], q10, "hold" if good else "MISSED"))
    edge, other = [], np.random.default_rng(7)
    for tilt in (0.06, 0.11, 0.14):
        many = sum(other.gamma(a, w_ / (1 - tilt * w_ / max(y for _, y in gamma_weights(r))), (4000, 128)) for a, w_ in gamma_weights(r)) / mean_gamma(r)
        bound_ = many.mean(1) + r.fmt.spread / 49 * many.std(1)
        top = np.argsort(-bound_)[:6]
        edge.append((bound_[top].mean(), np.mean([longest(many[i] / many[i].mean(), 49, r.fmt.spread, other, 8) * many[i].mean() / bound_[i] for i in top])))
    print("   on rests drawn with a tilt toward the edge of the check, the bound and the ratio of the longest found: %s" % "; ".join("%.2f, %.3f" % x for x in edge))
    nu2, om, room = r.fmt.tau * mean_gamma(r), 1 / (1 - float(r.omega2)), ROOM["65"] - 192 * LN2 / 2 ** 14
    now = r.big_b ** 2 / nu2
    keys, pair = over_keys(r, other, 171, 2.1), (over_keys(r, other, 30, 1.3, 6, 600)[0], by_draws(r, other, 30))
    good = abs(pair[0] - pair[1]) < 0.003
    ok = ok and good
    print("   the check on all rests: %.2f; the mean over keys at 2^-171: %.2f, carried by challenges with a peak near %.0f, where plain draws give %.2f; control at 2^-30: walks %.3f, draws %.3f: %s"
          % (now / om, keys[0], round(keys[1], -1), by_draws(r, other, 171), *pair, "hold" if good else "MISSED"))
    print("   samples for a count of zero at 2^-38 and 2^-154: 2^%.1f" % (38 + log2(154 * LN2)))
    at = lambda f, budget=room, **k: lack(scaled(r, f), budget, **k)
    print("   levels at the room: now %.2f; at the longest found %.2f; at the tail with the order 512 %.2f" % (at(now), at(now * (far / sure).mean()), at(now * (tails[:, 1] / sure).mean(), ROOM["65"] - 192 * LN2 / 512 - 0.03)))
    print("3. From the floor to row 44: step | B^2 over the mean shift; level; attempts for a pass | kB with no waste of blocks")
    for name, f, budget, e in (("no pad", 1, room, 0), ("smoothing", om, room, 0), ("all challenges", om * sure.mean(), room, 0), ("all rests", now, room, 0), ("margin", now, room, None), ("mu of 0.32", now, MOST, None)):
        v = at(f, budget, edge=e if e is not None else row_margin(r))
        print("   %s | %.2f; %.2f; %.0f | %.0f; %.0f" % (name, f, v, exp(v) / (1 - exp(-W)), *ours(exp(v) / (1 - exp(-W)))))
    n = (200e3 * fmt - call[0]) / (coin[0] + block[0])
    print("   200 kB sent hold %.0f attempts for a pass, a level of %.2f; row 44 has %.0f" % (n, log(n * (1 - exp(-W))), exp(r.level / 1e3) / (1 - exp(-W))))

    print("4. Masked sums: row | level with the room on mu | best level and order at shares 1 - w^2, (1 - w^2)/h and 0.01 | the level at the order 768 or 32 and the share (1 - w^2)/h")
    for no in (44, 57, 58, 45, 64, 65):
        r_, a0 = by[no], 768 if by[no].fmt == F65 else 32
        top, rm, orders = 1 - float(r_.omega2), ROOM[r_.fmt.name], (384, 512, 768, 1024, 2048, 4096) if r_.fmt == F65 else (14, 16, 24, 32, 64, 128, 256)
        best_ = lambda rho: min((masked(r_, rho, a, rm - 192 * LN2 / a), a) for a in orders)
        print("   %d %s | %.3f | %s | %.3f" % (no, r_.name, lack(r_, rm - 192 * LN2 / 2 ** 14), "; ".join("%.3f, %d" % best_(rho) for rho in (lambda h: top, lambda h: top / h, lambda h: 0.01)), masked(r_, lambda h: top / h, a0, rm - 192 * LN2 / a0)))
    price_ = lambda z: (best(firsts(z, True, js=range(1, 9), aheads=(1,), lever=(1, True)), 22), often(z, 7.5, js=range(1, 6), lever=True))
    for no, d in ((58, 14), (45, 65), (44, -25), (65, 60)):
        print("   row %d: %s and %s; with the level lower by %.3f: %s and %s" % (no, *map(show, price_(lift(by[no]))), d / 1e3, *map(show, price_(lift(by[no]._replace(level=by[no].level - d))))))

    miss = lambda t, s, v: Fraction(comb(t - 2, v), comb(s - 1, v))
    count = lambda t, s, v: Fraction(sum(set(range(v)) <= set(c) for c in itertools.combinations(range(s - 1), t - 2)), comb(s - 1, t - 2))
    good = all(miss(t, s, v) == count(t, s, v) for t, s in ((4, 5), (5, 8), (7, 10)) for v in range(t))
    ok = ok and good
    print("5. Verifiers: by enumeration %s. With 15 of them a false proof is missed with 2^%s at 18, 19, 21 and 25 signers; 0.01 nat asks for 2^%s on rows 57, 58 and 45; a proof takes %.1f kB"
          % ("hold" if good else "MISSED", ", ".join("%.1f" % log2(miss(17, s, 15)) for s in (18, 19, 21, 25)),
             ", ".join("%.0f" % log2(0.01 / max(by[n].units / h * mass(by[n], h, CUT_X)[1] for h in by[n].honest)) for n in (57, 58, 45)), (samples.smp.proof(sum(samples.counts(r)[:3]), 4)[0] + samples.ZED) / 1e3))

    signs, worst = np.array(list(itertools.product((-1.0, 1.0), repeat=10))), [0, 0]
    ratio = lambda c: np.exp(np.einsum("si,ij,sj->s", signs, c, signs)).mean() * sqrt(np.linalg.det(np.eye(10) - 2 * c))
    for i in range(300):
        a = rng.normal(size=(10, 10))
        c = (a + a.T) / 2 * (1 - np.eye(10)) + np.diag(np.abs(np.diag(a)) * (i % 2))
        worst[0] = max(worst[0], ratio(c * rng.uniform(0.05, 0.49) / np.linalg.eigvalsh(c)[-1]))
    worst[1] = ratio(np.kron(np.eye(5), [[-1.0, 1.0], [1.0, -1.0]]))
    good = worst[0] <= 1 < worst[1]
    ok = ok and good
    print("6. On all signs of ten places: the largest ratio is %.3f; with a negative diagonal %.3f" % tuple(worst))

    releases = log2(r.units) - r.level / 1e3 / LN2
    print("7. Long rests tested short: 2^%.1f releases bear a residual of 2^%.1f, or 2^%.1f of a shift, at the order 512 and 0.05 nat" % (releases, (log2(0.1 / 512) - releases) / 2, (log2(0.1 / 512) - releases) / 2 - log2(nu2) / 2))
    joint = om * (1 + r.fmt.spread / 49 * g.std(1).mean() / 4) * (1 + 5.5 * 0.033 / 4)
    v = at((now + 16 * joint) / 17, MOST)
    print("8. One pad on the sum: mean B^2 %.2f for %.2f; level %.2f for %.2f; %s and %s before its cost" % ((now + 16 * joint) / 17, now, v, r.level / 1e3, *map(show, price_(lift(r._replace(level=round(1e3 * v), k=8, chain=16))))))
    print("9. A chain whose bits above the fourth serve two attempts: %s and %s for %s and %s; share of a release that an edge cuts %.2f" % (*map(show, price_(lift(r._replace(chain=11)))), *map(show, price_(m)), 2 * r.big_b / sqrt(math.pi) / LN2))
    capped = (now + 16 * om * (1 + 6 * 0.0289) * tails[:, 1].mean()) / 17
    print("   with cheaters at a cap on the mean, on one spectrum, at a challenge of chance 2^-38: mean B^2 %.2f; level %.1f" % (capped, at(capped, MOST)))
    s = r.big_b * sqrt(17)
    under = lambda x: exp(log_ndtr(x / s + s / 2)) - exp(log_ndtr(x / s - s / 2) - x)      # the chance that the scores and an exponential sum to less than x
    lands = lambda k: under(r.level / 1e3 + W - k * LN2) - under(r.level / 1e3 - k * LN2)      # past bit k the rest of the coin is again an exponential
    good = abs(lands(0) * exp(r.level / 1e3) / (1 - exp(-W)) - 1) < 1e-6
    ok = ok and good
    print("   both attempts reach bit k and a named one lands in the window, log2: %s; control at k = 0, the rate of a pass: %s; a chain shorter by one bit: %s and %s"
          % (", ".join("%d: %.1f" % (k, log2(lands(k)) - 2 * k) for k in (12, 14, 15, 16)), "holds" if good else "MISSED", *map(show, price_(lift(r._replace(chain=17))))))
    flat = levelled(slacked(r._replace(m1=1, b5=round(r.b5 / sqrt(1 + r.wide)))))
    z = (r.level / 1e3 + 17 * r.big_b ** 2) / (r.big_b * sqrt(17))
    print("10. Row 44 with no widening: level %.3f for %.3f; first-order share for honest scores %.4f" % (flat.level / 1e3, r.level / 1e3, z * z / (1028 * 17)))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
