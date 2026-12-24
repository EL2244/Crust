"""Sizes behind Lemma 1 of proofs/pingo-two-rounds.md: no equation wraps modulo P, and honest entries keep their bounds.

Run: python3 two_round_sizes.py
"""
from math import ceil, comb, log, log2, sqrt

d = log(2) / 256
vp = 2**14 / d
bits = lambda m, t, f: ceil(log2(2 * (9 * 2.0**(m + 43) * sqrt(8 + 1 / 6) * sqrt(comb(t - 1, f)) + 2.0**(m + 4))))
for t, f in ((5, 2), (17, 8), (21, 10)):
    e = lambda m: 2.0**(bits(m, t, f) - 1) + 17 * comb(t - 1, f) * 2.0**(m + 43) + 2.0**32
    rest = e(64)**2 + e(33)**2 + e(34)
    for B in (0.04, 0.12):
        for s in (0, 2):
            S, Bh, lam = vp * 2**s, 8 * vp * B, 2.0**(6 - s) * vp
            mu = next(m for m in range(40) if 2.0**(m + 4) >= 24.02 * S * B / 7 + 64)
            theta = 2**52 * vp * (0.00605 * B + 7.5e-5)
            H0, ut = (Bh**2 + 2**13) / 49, sqrt(e(2 * mu + 10))
            prod = 2**16.6 * sqrt(128 * H0) * 2**24.01 * 8201
            terms = dict(K1=256 * e(20)**2 + e(40), K2=2.0**82 * (Bh**2 + 49 * e(40)) + rest, K3=2.0**24 * ((100 * Bh**2)**2 + 2 * 4476**2 * 127 * H0**2) + rest,
                         K4a=e(60) + 255 * (lam * 2 * e(12 + s) + H0)**2, K4b=2.0**66 * (2.0**60 + e(60)) + rest, U1=e(2 * mu + 10) + 256 * e(mu)**2,
                         U2=theta**2 + (16 * 2.0**(52 - s) * ut + prod)**2 + rest)
            honest_e = 2**52 * vp * (64 / S + 128 / (8 * vp) * 24.02 * 1.001 + B / 4 * 1.01 * (24.02 * 8.02 / 8192 + 2**-13 * 1.001 + 2.1e-5 * 24.02 * 1.001) / 1.01)
            D = S * B * B / 32 + 64 * vp**2 * 4 / S**2 + 2 * 8 * vp * B / 4 * 128 + 128**2
            slack = (sqrt(e(34) / 2**24) / 100 + 2 * e(34) / 2**82) / Bh**2
            usum, umean = (24.02 * S * B / 4 + 64)**2 / 4**mu, 256 * S * S * B * B / 49 / 4**mu
            ok = max(terms.values()) < 2.0**254.9
            print(t, B, s, "m_u", mu, "terms", {k: ceil(log2(v)) for k, v in terms.items()}, "honest e / Theta %.4f" % (honest_e / theta), "D 2^%.1f" % log2(D),
                  "slack 2^%.1f" % log2(slack), "u %.0f %.0f" % (usum, umean), "y1 2^%.1f" % log2(theta), "ok" if ok else "wraps (control)")
            assert ok == (t <= 17) and honest_e <= theta and D < 2**29 and usum < 790 and umean < 114
            assert t > 17 or (slack < 2**-12.9 and e(34) < 2**94.8 and ut < 2**55.4 and 2.0**82 * Bh**2 < 4.0**64 * 1.01 and 2.0**24 * (100 * Bh**2)**2 < 4.0**64 * 1.01)
B = 0.12
print("mu0 needs", [round(7 * (0.00605 * B + 7.5e-5) + 0.00092 * B + 2e-5, 5) for B in (0.04, 0.12)], "has", [0.044 * B + 0.0006 for B in (0.04, 0.12)])
print("stop: 2^%.0f" % (-2 * 4 * 14 * 2**20 / 790**2 / log(2)))
