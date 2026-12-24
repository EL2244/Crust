"""Lemma 3 of proofs/dealt-noise.md: what one tested response shows when its term meets m values.

Run: python3 dealt_noise_terms.py

The table is the row 5 of 9 of variants/_dealt_noise_tables.txt (B = 0.11, rho = 3). Its Hermite coefficients are exact
sums over the edges of the cells, at 100 digits. The chi-squared distance is the sum of v^j R_j^2 for
v = (b/B)^2 (1 + (m - 1) rho) / (1 + m rho), or v = (b/B)^2 with no term. The orders past J add at most v^(J+1) times
what is left of the whole distance, and the script prints the upper end and checks that the lower end rounds alike.
"""
from pathlib import Path

from mpmath import exp, log, mp, mpf, ncdf, npdf, sqrt

mp.dps = 100
J, B, rho = 400, mpf("0.11"), mpf(3)
text = (Path(__file__).parent / "_dealt_noise_tables.txt").read_text().split("\n5 of 9; 0.11; 5; 4; 3\n")[1]
W = [mpf(int(x, 16)) / 2**64 for x in text.split()[:202]]
edge = [mpf(k - 100) / 10 for k in range(201)]
jump = [W[k + 1] - W[k] for k in range(201)]
p = W[0] + sum(d * ncdf(-e) for d, e in zip(jump, edge))

# w[i] is the mean of W(t) h_i(t), from the integral of h_i phi over (e, infinity), which is h_(i-1)(e) phi(e) / sqrt(i).
w = [p] + [mpf(0)] * J
for d, e in zip(jump, edge):
    a, b, f = mpf(0), mpf(1), d * npdf(e)
    for i in range(1, J + 1):
        w[i] += f * b / sqrt(i)
        a, b = b, (e * b - sqrt(i - 1) * a) / sqrt(i)
# R_j is the mean of W(t) h_j(t + B) / p, and h_j(t + B) is the sum over i of sqrt(j!/i!) B^(j-i)/(j-i)! h_i(t).
R = []
for j in range(J + 1):
    c, s = mpf(1), mpf(0)
    for i in range(j, -1, -1):
        s += c * w[i]
        c *= sqrt(i) * B / (j - i + 1)
    R.append(s / p)
cells = [ncdf(edge[0] - B)] + [ncdf(edge[k + 1] - B) - ncdf(edge[k] - B) for k in range(200)] + [ncdf(B - edge[200])]
whole = exp(B * B) * sum(x * x * c for x, c in zip(W, cells)) / p**2 - 1
rest = whole - sum(x * x for x in R[1:])
assert abs(R[0] - 1) < mpf(10) ** -80 and rest > 0


def bits(v):
    if v == 1:
        return log(whole, 2)
    low = sum(v**j * R[j] ** 2 for j in range(1, J + 1))
    high = low + v ** (J + 1) * rest
    assert log(high / low, 2) < 0.01
    return log(high, 2)


print("p = %.4f; all five accept once in %.1f attempts" % (p, p**-5))
for name, s in (("b = B", mpf(1)), ("longest shift at Sigma = 45 Sigma_0, b^2 = (1 - 2/45) B^2", 1 - mpf(2) / 45), ("b^2 = 0.72 B^2", mpf("0.72"))):
    row = [bits(s * (1 + (m - 1) * rho) / (1 + m * rho)) for m in (1, 2, 4)] + [bits(s)]
    print("%s: log2 chi^2 at m = 1, 2, 4 and with no term: %s" % (name, " ".join("%.1f" % x for x in row)))
