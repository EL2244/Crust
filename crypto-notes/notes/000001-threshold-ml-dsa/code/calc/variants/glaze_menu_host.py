#!/usr/bin/env python3
"""Rows, conditions and prices for a host that tests its own nonces first, and the forms of a local first stage that lose (proofs/glaze-menu.md, the host).
Run: python3 glaze_menu_host.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about eight minutes)

Controls: the count returns the printed prices of row 44; a level less 0.05, an M less 0.1 and a slack less 5% fail; part (a) of Lemma T1 holds on drawn rules at 320 steps and fails at 3 steps.
"""
from _glaze_menu_host import *
from glaze_joined_rows import centred, curvature, density, honest_failure, shifted, third_part

by = {r.no: r for r in sized.ROWS}
row = lambda no, *c, **k: by[no]._replace(**dict(zip(("dev1", "dev2", "dev0", "b5", "m1", "slack", "comb", "d0", "level", "chain", "k", "bar"), c)))
PAIRS = [
    (row(44, 127500, 31000, 60000, 14406, 219, 2136000000, 64, 0, 4360, 18, 20, 830), row(44, 127500, 30500, 60000, 14427, 225, 2177000000, 64, 0, 4236, 18, 13, 862), 1.5, 18),
    (row(57, 122500, 30000, 60000, 11704, 170, 1756000000, 64, 0, 3612, 16, 10, 900), row(57, 125000, 30000, 60000, 11627, 173, 1773000000, 64, 0, 3494, 16, 15, 894), 1, 14),
    (row(58, 120000, 29500, 55000, 8674, 114, 1338000000, 64, 0, 2850, 14, 8, 930), row(58, 122500, 29000, 60000, 8704, 103, 1362000000, 64, 0, 2795, 14, 7, 942), 1, 12),
    (row(68, 105000, 25500, 50000, 6212, 86, 1013000000, 64, 228, 1897, 11, 4, 994), row(68, 105000, 25500, 50000, 6212, 97, 1024000000, 64, 228, 1839, 11, 4, 994), 1, 6),
]
cells = lambda x: "; ".join(map(show, x["again"])) + " | " + "; ".join(map(show, x["often"]))


def conditions(r):
    b, hs, level = Level(r), list(r.honest), r.level / 1000
    z, tails, rip, fails = b.total(level, r.chain, hs), [b.tails(level, r.chain, h) for h in range(max(hs[0] - 1, 1), min(hs[-1], b.s) + 1)], sized.rippled(r), key_fails(r)
    own = [v / Fraction(r.share) for v in r.variances]
    n0 = sum(c * centred.divergence((v, 0)) for c, v in zip((r.sizes[0], r.sizes[1] - 256, 256), own))
    values = 133 + r.leaves * (257 + LIMBS) + 20 * (r.t - 1)
    iota, mark = r.units / r.k * values * (20 * (r.t - 1) + 1) * 2.0 ** -99.7, -64.7 + log2(20 * values * (r.t - 1))
    fail, less = honest_failure(r)[1], honest_failure(r, round(0.95 * r.slack))[1]
    theta = r.big_b * sqrt(r.t - 1) / 40
    ok = (z <= r.opt.mu < b.total(level - 0.05, r.chain, hs) and host_cost(r.nu, r.zeta, r.big) <= r.room < host_cost(r.nu, r.zeta, r.big - 0.1) and fail <= sized.goal_f(r) < less
          and fails(r.big_b)[0] <= r.opt.fail + 3 * fails(r.big_b)[1] and sized.ripple_cost(r, rip) <= RIPPLE and rip[0] <= -CUT_B - log2(200) and rip[1] + log2(r.most) <= -96
          and max(x[0] for x in tails) <= -191 and max(x[1] for x in tails) <= -240 and max(shifted(r.big_b, r.wide, 2 * theta), -third_part(r)) <= 12.4 and r.big_b + HIGH[-1] * r.wide < 0.18
          and r.derived[2] <= 45200 and r.zeta < 0.2 and r.nu < 0.3 and log(r.big) <= 1.36 and r.big * exp(-BAND) > 1 and clipped(r.nu, r.zeta, r.big * exp(-BAND)) <= 2.0 ** -15 and r.leaves <= 28 and 2.0 ** (36 - 26.74) / r.big > 221 * LN2 and r.units * r.leaves * n0 < 2.0 ** -20 and iota < 2.0 ** -33 and values < 2 ** 13 and r.variances[0] <= 6.2 ** 2 * r.variances[1])
    more, text = programs(r, z + sized.ripple_cost(r, rip))
    return ok and more, text + " | %.3f; %.2f; %.3f, %.3f | %.1f | %.1f; %.0f; %.4f | %.1f; %.1f; %.1f; %.1f" % (z, r.big, r.nu, r.zeta, log2(host_cost(r.nu, r.zeta, r.big)), rip[0], rip[1], sized.ripple_cost(r, rip), fail, log2(n0), log2(iota), mark)


def programs(r, z):
    """The conditions of glaze_sized_rows.py on samplers, words and the loss, at the widths of a remote signer."""
    env, (m0, s, b), (v1, v2, v0), (c1, c2) = centred.S[3], r.derived, r.variances, r.sizes
    s1, s2, s0, omega, d = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), lambda v: centred.divergence((v, 0))
    n0 = c1 * d(v1) + (c2 - 256) * d(v2) + 256 * d(v0) + 2 * 2.0 ** -118.1
    env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
    dg, e1, e2, _, _ = env["errors"](r)
    e1, e2, each = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1], env["asked_price"]([r])
    asked = r.units * (r.leaves * max(each, 2.0 ** -80.8) + (r.honest[-1] - 1) / 2 * c1 * 2.0 ** -105.1) + 2.0 ** -71.5
    loss = (z + asked + 2.0 ** -11 + 2.0 ** -33) / LN2 + 2 * 192 / ORDER + log2(1.0003)
    mix = 1 / r.fmt.tau + sqrt(254) / r.fmt.spread
    lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * ((765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * mix) / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
    score = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
    ok = (s2 <= s0 <= s1 and s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi) < env["width3"] and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -80.5 and each <= 2.0 ** -80 and s1 < 51430
          and s / 2 ** 64 * sqrt(1 + r.wide) < 2 ** 20.9 and log2(b * sqrt(mix / (1 - omega ** 2))) + 108 < 123 and log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)) < 21 and lack < -23 and loss < 0.5 and score < 0.12
          and curvature(r.big_b, r.wide, r.comb) < -20 and density(r.big_b, r.wide, r.comb) <= 7.5 and r.n1 + 2 ** 15 <= 1200000 and r.slack < 2 ** 32)
    return ok, "%.1f; %.1f; %.1f | %.3f" % (log2(e1), log2(e2), log2(each), loss)


def band_holds(rho, runs=4000, seed=1):
    """Firm gives yes and a refusal gives no, on one drawn rest and on drawn nonces and challenges with the threshold near the edges."""
    rng, tw, bad = np.random.default_rng(seed), np.exp(1j * np.pi * np.arange(256) / 256), 0
    f, g = (lambda x: np.fft.fft(x * tw.conj())), (lambda x: (np.fft.ifft(x) * tw).real)
    x = f(rng.normal(0, 0.17 / sqrt(49 * 2816), (11, 256)))
    xi = g((abs(x) ** 2).sum(0))
    hat = np.rint(xi[:128] / STEP_V * ([0.5] + [1] * 127))
    for _ in range(runs):
        c = np.zeros(256)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        alpha, cc = g((x.conj() * f(rng.standard_normal((11, 256)))).sum(0)), np.rint(g(abs(f(c)) ** 2))
        theta = -c @ alpha - cc @ xi / 2 * 1.0 - log(3.86)
        for gap, want in ((0.0, 1), (-2 * rho * STEP_V - 1e-12, -1)):
            phi = math.floor((gap - theta - log(3.86) + rho * STEP_V) / STEP_V) - c @ np.rint(alpha / STEP_V) - 49 * hat[0] - cc[1:128] @ hat[1:]
            bad += (phi >= 0) != (want > 0)
    return bad


if __name__ == "__main__":
    x = cells_of(lift(by[44]), sure=())
    ok = show(x["again"][2]).startswith("485; 317") and show(x["often"][0]).startswith("449; 235") and band_holds(RHO) == 0 < band_holds(3)
    print("controls: row 44 gives %s; misses of the band at 320 steps %d, at 3 steps %d" % (cells(x), band_holds(RHO), band_holds(3)))
    print("1. row | no host: first signature within 16; 18; 22; 26 rounds | later, within 7.5; 10 || the same for a remote signer beside a host | share, leaves; tried, kept | host: kB listed and handed in a call; nonces for a first signature")
    hosts = []
    for plain, new, share, leaves in PAIRS:
        r = hosted(new, share, leaves)
        y, (_, listed, handed) = cells_of(r, sure=()), host_bytes(r)
        hosts.append(r)
        print("%d | %s || %s | %g, %d; %.2f, %.3f | %.1f; %.0f" % (r.no, cells(cells_of(lift(plain), sure=())), cells(y), share, leaves, r.tried, r.keep, (listed + (r.t - 1) * handed) / 1e3, y["again"][2]["listed"] * leaves), flush=True)
    print("2. row | log2 eta_1; eta_2; an attempt | loss, bits | count times Z - 1; M; nu, zeta | log2 cost of the host | log2 ripple; event; nats | log2: failed proof; a nonce; samples in nats; a false mark in the host's longest call")
    for r in hosts:
        good, text = conditions(r)
        ok = ok and good
        print("%s %d | %s" % ("ok" if good else "FAIL", r.no, text), flush=True)
    r = lift(by[44])
    nu, coin, level = sqrt(r.fmt.tau * mean_gamma(r)), 900, lambda b: least(20, 9000, lambda x: Level(r._replace(b5=round(b), m1=max(4, round(r.m1 * b / r.b5)))).total(x / 1000, 80, [1]) <= MOST) / 1000
    one = lambda f: least(1001, 9000, lambda x: clipped(f * nu, 0.0, x / 1000) * r.units / 100 <= MOST) / 1000 if f else 1.0
    both_ = lambda f: exp(level((1 - f) * r.b5)) * (one(f) ** 17 * (r.cells + 54) + 2 * coin)
    print("3. All 17 test a part of the shift first, at its mean length, with one response for 100 attempts and coins only after a pass: bytes both ways over those with no first stage, at the parts 0.02, 0.05, 0.1, 0.2: "
          + ", ".join("%.2f" % (both_(f) / both_(0)) for f in (0.02, 0.05, 0.1, 0.2)))
    h = hosts[0]
    print("4. Two leaves with no proof: kept %.2f at M = %.2f, beside a level lower by %.2f; a second signer that sends eight cells for an attempt sends %.1f MB for a first signature"
          % (1 - (1 - 1 / h.big) ** 2, h.big, (by[44].level - h.level) / 1000, 8 * h.cells * cells_of(h, first=(22,), later=(), sure=())["again"][0]["attempts"] / 1e6))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if ok else 1)
