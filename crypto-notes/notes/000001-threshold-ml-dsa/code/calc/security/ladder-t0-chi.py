"""Learning t0 from signatures: Lemma 12.

Run: python3 ladder-t0-chi.py   (about five minutes)
Prints a lower bound on chi(t0), the chance over c and r0 of at most omega - 1 hints, for all but a stated share of keys."""
from _t0_chi import *
for name, bits in ((44, 128), (65, 128), (65, 192), (65, 256), (87, 128), (87, 192), (87, 256)):
    p = P(name); J = tail_integrals(p.tau); sl = slope(p.omega); typ = math.sqrt(p.tau * 2 ** 24 / 3)
    sig = min((round(typ * x) for x in (1.06, 1.1, 1.14, 1.18, 1.22, 1.26)), key=lambda s: (lambda C, G, c: (p.n * C / p.W + chernoff(G, p.n, 0, bits + 6)).b)(*parts(p, J, s)))
    C0, G, cq = parts(p, J, sig); worst = 0; z = {0: 0.0, **ZERO[p.name]}; used = [s for s in z if -z[s] < bits + 4]
    assert len(used) <= 20 and max(used) < max(z)
    for s in used:
        b = bits + 6 + z[s]; M = p.n * C0 / p.W + chernoff(G, p.n, p.k * s, b); o = over(p, s, b) if p.over else I(0)
        worst = max(worst, (sl * M + o).b)
        if s == 0: first = (float(M.b), float(o.b))
    print("ML-DSA-%d, all but 2^-%d of keys: chi >= %.3f (sigma %d, slope %.6f, quadratic constant %.4f, nu up to %d; at nu = 0 the mean of Lambda <= %.2f, overflow <= %.4f)" % (name, bits, math.floor(1000 * float((1 - I(worst)).a)) / 1000, sig, float(sl.b) + 5e-7, float(cq.b) + 5e-5, max(used), first[0] + 0.005, first[1] + 5e-5 * p.over))
    C0, G, cq = parts(p, J, round(typ)); print("  the bound on the mean of Lambda at a typical key: %.1f" % float((p.n * C0 / p.W + p.n * sum(c * g for c, g in zip(CNT, G)) / q).b))
