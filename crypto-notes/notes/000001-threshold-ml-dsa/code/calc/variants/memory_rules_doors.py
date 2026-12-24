"""The prices of the rules in section 4 of proofs/lower-bounds/memory-rules.md. They are estimates, and one control returns a printed figure.
Run: python3 memory_rules_doors.py   (from code/calc/variants; needs numpy, scipy and mpmath; about four minutes)"""
import json
from pathlib import Path

import small_pool_prices as small
from _memory_prices import *

rho = gs.TILT
# A full pool of row 213 of the joined form: MB sent by the count, and core-seconds at the rate of Glaze's engine on its longest stored chain (benchmarks/rows/glaze-engine.jsonl).
RUN = max((x for x in map(json.loads, (Path(__file__).parent / "../../../benchmarks/rows/glaze-engine.jsonl").read_text().splitlines()) if x["what"] == "cpu-party-pool"), key=lambda x: x["setting"]["chain"])
POOL = small.full(small.by[213], small.by[213].k)
POOL_MB, POOL_S = small.whole(small.by[213], "kinds", POOL // small.by[213].k)[0] / 1e6, POOL * RUN["value"] / RUN["setting"]["attempts"] / 1e3
print("1. Marks in memory that are sized for k starts of each party, pools of 8,190, groups of 9 | triples")
for k in (1, 16, 256, 1024):
    y = [settled(rho, lambda d: k * 8190 / d * np.ones(M), k * 8190.0 * SETS, h, pool=8190) for h in (M, 3)]
    print("  k %d, 2^%.1f attempts of a party: %s" % (k, log2(k * 8190 * C(N - 1, T - 1)), " | ".join("%s, factors %.2f, %.2f" % (gs.show(x), *f) for x, _, f, _ in y)), flush=True)
for k, a in ((487, 49112), (2920, 8190)):
    x, _, f, _ = settled(rho, lambda d: k * a / d * np.ones(M), float(k) * a * SETS, M, pool=a)
    print("  k %d on pools of %d, 2^%.1f attempts of a party: %s, factors %.2f, %.2f" % (k, a, log2(k * a * C(N - 1, T - 1)), gs.show(x), *f), flush=True)
x = settled(gs.WIDE, lambda d: 4 * 8190 / d * np.ones(M), 4 * 8190.0 * SETS, 3, pool=8190)[0]
check(0.85 < x["sent"] / 145 < 1, "control: four pools on triples at the widths (7.2, 1.475), printed 145; 481 with ledger and slots: " + gs.show(x))
w = np.sqrt(sets_with(T, N) / levels(T, N))
for top in (3, 4, 5):
    b = np.array([[x * C(M - x, d) for d in range(top)] for x in range(1, M + 1)], float) * w[:, None]
    print("   copies for sets of up to %d parties meet the budget only from r_S = %.1f on" % (top, ((w - b @ np.linalg.lstsq(b, w, rcond=None)[0]) ** 2).sum()))
print("   a clock in place of the bound on starts, for a life of three years: a span of %s days for k = 16, 256, 487, 1024" % ", ".join("%.1f" % (1096 / k) for k in (16, 256, 487, 1024)))
print("   a credit on releases: the first release, and under both credits the mean release of a lone set, takes 2^%.1f attempts at D = 96, %.0f GB and %.0f hours at %.1f MB and %.1f s for a pool of %d" % (log2(96 * C(N - 1, T - 1)), 96 * C(N - 1, T - 1) * POOL_MB / 1e3 / POOL, 96 * C(N - 1, T - 1) * POOL_S / POOL / 3600, POOL_MB, POOL_S, POOL))
print("   a credit on tosses, for pools of 8,190 or 49,112 attempts: the first release waits for %s" % " or ".join("2^%.1f attempts, %.0f TB and %.0f hours" % (log2(a * C(N - 1, T - 1)), a * C(N - 1, T - 1) * POOL_MB / 1e6 / POOL, a * C(N - 1, T - 1) * POOL_S / POOL / 3600) for a in (8190, 49112)))
print("2. With L parties live: a set of 17 named by a coin among the L | all L sign, with no rule")
for live in range(18, 26):
    each = lambda d: np.max([[M * Q * (16 + a) / (T * a) * C(a, t) * C(16, T - t) / C(16 + a, T) / sets_with(T, N)[t - 1] / d for t in range(1, M + 1)] for a in range(live - 16, M + 1)], 0)
    x, r, f, n = settled(rho, each, M * Q * live / (T * (live - 16))) if live in (21, 23, 25) else (None,) * 4
    y, s = fit(rho, (scale(rho, live)[1],) * 2, M * Q, live)
    hidden = gs.rippled(s._replace(k=max(2, round(y["attempts"] / y["blocks"])), m1=round(s.b5 / 1e5 * 1500)))
    check(hidden[0] < -29, "L %d: %s | %s, factor %.3f, ripple 2^%.0f" % (live, "%s, factors %.3f, %.3f" % (gs.show(x), *f) if x else "", gs.show(y), scale(rho, live)[1], hidden[0]))
print("3. A schedule by a clock, on triples, one pool for each set in a term: sets listed in a period for f parties down, at least; periods; signatures in honest use | 25 - f sign, at the same count of attempts")
x, r, f, _ = settled(rho, lambda d: 1.15 * 8190 / d * np.ones(M), 8190.0 * SETS, 3, pool=8190)
for down in (1, 2, 3):
    nu = 1
    for i in reversed(range(down)):
        nu = -(-(N - i) * nu // (N - T - i))
        nu = 17 if (down, i) == (3, 1) else nu  # the La Jolla tables give 17 for the pairs of 24 points in blocks of 7, and so 54 at f = 3, where Schoenheim's bound alone gives 14 and 44
    y, s = fit(rho, (scale(rho, N - down)[1],) * 2, 8190.0 * C(N - 1, T - 1) * M, N - down)
    print("  f %d: %d; %d; 2^%.1f at %s | %s, for 2^%.1f signatures" % (down, nu, SETS // nu, log2(SETS / nu * x["signed"]), gs.show(x), gs.show(y), log2(8190 * C(N - 1, T - 1) / y["attempts"])), flush=True)
print("all checks and controls hold" if not failed else "FAILED")
raise SystemExit(bool(failed))
