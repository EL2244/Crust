# The numerical facts used in Lemmas B2 to B5, at l = 163.
from math import cos, exp, log, log2, pi, sqrt
l = 163; e = l - 1
print("order of 2 modulo l:", next(i for i in range(1, l) if pow(2, i, l) == 1))
print("B2: log eps_key at H/d = 148, V = 35: %.1f" % log2(148*exp(-75) + e*35*exp(-78)))
passes = lambda gamma, t1, t2: (1.5 + 2*exp(-t1*t1*gamma**2/8) + .5*exp(-t1*t1*gamma**2/2))/(1 + cos(t2))**2
pi_ = {0: 1, 4: passes(4, .70, .74), 5: passes(5, .66, .70), 6: passes(6, .60, .64), 7: passes(7, .55, .59), 8: passes(8, .58, .612)}
print("B3: pi_gamma", {g: round(p, 4) for g, p in pi_.items()}, "; spacing %.4f" % (2*pi/200))
ends = sorted(pi_)
print("B3: log of the density of wraps", [round(23 - 98**2/(4*b*b)/log(2) + (e - 1)*log2(pi_[a]), 1) for a, b in zip(ends, ends[1:])])
C0 = sqrt(2*pi)/2*exp(.5 - pi/4); eta0 = C0**e/(1 - C0**e); kappa = ((1 + eta0)/(1 - eta0))**141
ups = sqrt(l**((l - 2)/e)/e); s = sqrt(e)
print("B4: C_0 %.4f, log eta_0 %.1f, kappa %.4f, exp(pi) kappa %.2f, upsilon %.4f, log normalizer %.0f" % (C0, log2(eta0), kappa, exp(pi)*kappa, ups, e*log2(s/ups) + log2(1 - eta0)))
print("B4: dual vectors at height N_0 have length %.3f sqrt(e)/2; (c) log %.1f" % (s/ups**2/2/(sqrt(e)/2), log2(kappa) + e/2*log2(2.05**2*exp(1 - 2.05**2))))
g0 = 2.05*sqrt(e/(2*pi))
print("B5: tau_0 %.1f against %.1f; %.2f against 2 gamma_0 = %.2f" % (3.6*e/sqrt(2*pi), sqrt(2*e/pi)*(1 + g0), sqrt(141*l*l/(2*e))/s, 2*g0))
f = lambda t: sum(exp(-pi*l*l*(n + t)**2/e**2) for n in range(-9, 10))
print("sampler: max f / min f %.4f" % (f(0)/f(.5)))
