"""The prices of Table 3 of proofs/lower-bounds/memory-rules.md at 2^44 attempts of each party, and the figures under Corollary 4. They are estimates, and two controls return printed figures.
Run: python3 memory_rules_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about three minutes)"""
from _memory_prices import *

g = every(T, N, even(T, N, 1e-6))[3]
print("ML-DSA-65 at 17 of 25: kB sent; received (rounds)")
x, r = fit(gs.WIDE, (scale(gs.WIDE, T)[1],) * 2, 2.0 ** 72, most=0.255)
check(abs(x["sent"] / 2297 - 1) < 0.04, "control, row 213 at 2^72 (printed 2,297; 1,385, 6.9): " + line(x, r))
x, r, f, _ = settled(gs.WIDE, lambda d: 1.15 * 8190 / d * np.ones(M), 8190.0 * SETS, 3, pool=8190)
check(abs(x["sent"] / 102 - 1) < 0.08, "control, row 171 of the counted form, with 15%% for ledger and slots (printed 102; 461, 5.2; 0.895, 0.862): %s | %.3f, %.3f" % (line(x, r), *f))
t = levels(T, N)
duals = [g] + [seeds(T, N, h, even(T, N, 1e-6))[3] for h in range(3, M + 1)]


def lone(rho, x, r):
    """Corollary 4 at a D that lies 3% over the mean of this row."""
    d = 1.03 * x["attempts"] / x["calls"]
    small = max(float(v) * d / (M * Q * 49 * (w / 1000) ** 2) for w, v in zip(rho, seen(r)))
    return "a lone right at D = %.0f, on runs of %d releases or more: r = %.3g, a miss e_t / t is at most %.2e, and the factor falls by at most %s on all sharings and on groups of 3 to 9" % (
        d, min(Q / (round(d) * x * y) for x, y in zip(t, sets_with(T, N))), small, sqrt(1.01 * M * small), ", ".join("%.1e" % (1.01 * M * small * (y * y * t * t).sum()) for y in duals))


for rho in (gs.TILT, gs.WIDE):
    print(" widths %s" % (rho,))
    x0, r = fit(rho, (scale(rho, T)[1],) * 2, M * Q)
    print("  no rule on sets, replicated pieces (factor %.3f): %s\n    %s" % (scale(rho, T)[1], line(x0, r), lone(rho, x0, r)))
    share = lambda d: Q / C(N - 1, T - 1) / d * np.ones(M)
    for name, units, more in (("releases spread evenly", M * Q, {}), ("attempts too", Q * N / T, {}), ("attempts too, triples", Q * N / T, dict(h=3)), ("attempts too, all sharings", Q * N / T, dict(least=every)))[:4 if rho == gs.TILT else 2]:
        x, r, f, n = settled(rho, share, units, **more)
        print("  %s: %s | factors %.3f, %.3f; 2^%.1f releases a set | %.0f%%" % (name, line(x, r), *f, log2(n[0]), 100 * (x["sent"] / x0["sent"] - 1)), flush=True)
    for name, f in (("all sharings", g.sum() ** 2), ("triples", seeds(T, N, 3, even(T, N, 1e-6))[0] / 0.99))[:2 * (rho == gs.TILT)]:
        y = fit(rho, (f, f), M * Q)
        print("  no rule on sets, %s (factor %.3f): %s\n    %s" % (name, f, line(*y), lone(rho, *y)), flush=True)
print("all checks and controls hold" if not failed else "FAILED")
raise SystemExit(bool(failed))
