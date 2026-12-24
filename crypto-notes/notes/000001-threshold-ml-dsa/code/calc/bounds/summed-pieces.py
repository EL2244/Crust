"""Numbers for proofs/lower-bounds/summed-pieces.md.

Run:  python3 summed-pieces.py              prints the figures and checks each one
      python3 summed-pieces.py --controls   changes one constant in each check; each must then fail
"""
import sys
from itertools import combinations
from math import comb, cos, erf, exp, lgamma, log, log2, pi, sin, sqrt

import numpy as np

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def alt(real, control):
    return control if CONTROLS else real


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


q, n, tau, beta, G1, G2 = 8380417, 256, 49, 196, 2 ** 19, (8380417 - 1) // 32
g = G1 - beta - 1  # the test passes |z| <= g

print("1. Steps (Lemma 1)")
lam = 1 / (2 * (g - alt(246, 5000)))
sumL = 1 + lam * 2 ** 20
print(f"   1/lambda = {1 / lam:,.0f}, sum of the L_i at most {sumL:.5f}")
check("the bounds on steps sum to less than 2.001, and lambda (2g + 1) is under 1.001", sumL < 2.001 and lam * (2 * g + 1) < 1.001)
u = np.arange(-40, 41)
parts = [np.ones(81), np.exp(-u ** 2 / 162) * (abs(u) <= 30), alt(abs(u) <= 3, abs(u) == 30) * 1.0]  # a wide box, a cut Gaussian, a narrow box
whole = np.convolve(np.convolve(parts[0], parts[1]), parts[2])
given = [np.convolve(np.convolve(u * parts[i], parts[i - 1]), parts[i - 2])[whole > 0] / whole[whole > 0] for i in range(3)]
print(f"   three log-concave pieces: the means given the sum rise by {[round(float(m[-1] - m[0]), 2) for m in given]}")
check("no mean given the sum decreases", min(np.diff(m).min() for m in given) > -1e-9)

print("2. Good polynomials, and the smoothing (Lemma 2)")
LOW, VLO, VHI = 36, 1400, 2048  # at least LOW coefficients of each size 1 to 4, and a squared length in [VLO, VHI]
few = sum(comb(n, k) * 2 ** k * 7 ** (n - k) for k in range(LOW)) / 9 ** n
sq = np.zeros(16 * n + 1)
sq[0] = 1
for _ in range(n):
    new = sq / 9
    for a in range(1, 5):
        new[a * a:] += sq[:len(sq) - a * a] * 2 / 9
    sq = new
bad_poly = 4 * few + sq[:alt(VLO, 1600)].sum() + sq[VHI + 1:].sum()
print(f"   a polynomial is not good with chance at most {bad_poly:.5f}")
check("a polynomial is good but for a chance of 0.003", bad_poly < 0.003)


def most(val, a):
    """The largest mean of val[size] over the 254 coefficients that stay when one of size a and one of size 4 are taken out."""
    low = [0] + [LOW - (b == a) - (b == 4) for b in range(1, 5)]
    spare, need = 254 - sum(low), VLO - a * a - 16 - sum(b * b * low[b] for b in range(5))
    best = [spare * val[b] for b in range(5) if spare * b * b >= need]  # the vertices of the linear program
    for b, c in combinations(range(5), 2):
        x = (need - spare * b * b) / (c * c - b * b)
        if 0 <= x <= spare:
            best.append((spare - x) * val[b] + x * val[c])
    return (sum(low[b] * val[b] for b in range(5)) + max(best)) / 254


lcomb = lambda m, k: lgamma(m + 1) - lgamma(k + 1) - lgamma(m - k + 1)


def anywhere(th, a, k):
    """A bound on the mean product of k of the 254 cosines, at any angle."""
    cs = [cos(th * b) for b in range(5)]
    best = most([abs(x) for x in cs], a) ** k
    for rho in np.arange(0.05, 1.0, 0.01):
        top = max(most([1 + 2 * s * rho * x + rho * rho * x * x for x in cs], a) for s in (1, -1))
        best = min(best, exp(127 * log(top) - k * log(rho) - lcomb(254, k)))
    return best


def smooth(a):
    tot = 0.0
    for t in range(1, 257):
        th = 2 * pi * t / 512
        S = lambda b: sin(b * th) / (2 * sin(th / 2))
        A, B = 207 / 255 * (S(a) - a / 4 * S(4)), 48 / 255 * (cos(4 * th) * S(a) - a / 4 * cos(a * th) * S(4))
        if t <= 32:
            k = most([cos(th * b) for b in range(5)], a) ** 47 * max(abs(A + B), abs(A * cos(4 * th) + B))
        else:
            k = abs(A) * anywhere(th, a, 48) + abs(B) * anywhere(th, a, 47)
        tot += k * k * (1 if t == 256 else 2)
    return sqrt(392 * tot / 512)


sm = [smooth(a) for a in (1, 2, 3)]
print("   bounds on the distance of the kernels, for sizes 1, 2, 3:", [round(x, 4) for x in sm])
check("each is at most 0.016", max(sm) * alt(1, 2) <= 0.016)


def kernels(s):
    """The exact kernels K_a of a polynomial with the coefficients s, on Z modulo 512."""
    th = 2 * pi * np.arange(512) / 512
    out = {}
    for a in range(1, 5):
        rest = list(np.abs(s))
        rest.remove(a)
        e = np.zeros((49, 512))
        e[0] = 1
        for b in rest:
            e[1:] = e[1:] + e[:-1] * np.cos(th * b)
        p = np.fft.fft(e[48] / comb(255, 48)).real / 512
        out[a] = sum(np.roll(p, j) for j in range(-a, a)) / 2
    return out


rng = np.random.default_rng(1)
worst = 0
for trial in range(20):
    s = rng.integers(-4, 5, n)
    K = kernels(s)
    worst = max(worst, *(np.abs(K[a] - a / 4 * K[4]).sum() for a in (1, 2, 3)))
edge = np.repeat([0, 1, 2, 3, 4], [69, 60, 36, 37, 54])  # near the least squared length
K = kernels(edge)
worst_edge = max(np.abs(K[a] - a / 4 * K[4]).sum() for a in (1, 2, 3))
print(f"   exact distances: at most {worst:.4f} on 20 drawn polynomials, {worst_edge:.4f} at squared length {int((edge ** 2).sum())}")
check("the exact distances lie under the bound", max(worst, worst_edge) * alt(1, 4) <= max(sm))

print("3. The weights of a pass (Lemma 3)")
flip2 = 1280 * (20 / 3 + 48 * 48 / 255 * (20 / 9) ** 2)  # the mean square of half the change of J under one flip, over lambda^2
pair = 48 * 47 / (254 * 253)
moved = 1280 * (3 * 40 / 3 + (5 + 253 * 4 * pair) * (80 / 27) ** 2)
swapped = 8 * flip2
Theta, F = sqrt(flip2) * lam, sqrt(tau / 2 * max(moved, swapped)) * lam
Omega = exp(lam * 1280 * (50 + alt(28, 40)))
print(f"   root mean squares: Theta {Theta:.3e}, F {F:.5f} (moved {moved:,.0f}, swapped {swapped:,.0f}); W/EW at most {Omega:.5f}")
check("Theta^2 has mean under (2.45e-4)^2, F^2 under 0.00343^2, and W/EW is under 1.101",
      Theta < 2.45e-4 and F < 0.00343 and Omega < 1.101)


def box(margin):
    """A nonce uniform on [-g - margin, g + margin], known to one maker: ln pi, and psi for the onlooker and the maker."""
    d = np.arange(-beta, beta + 1)
    lo, hi = np.maximum(-g - d, -g - margin), np.minimum(g - d, g + margin)
    mid = (lo + hi) / 2
    return np.log(hi - lo + 1.0), mid + d, -mid


def draw(m):
    c = np.zeros((m, n))
    where = np.argsort(rng.random((m, n)), axis=1)[:, :tau]
    np.put_along_axis(c, where, rng.choice([-1.0, 1.0], (m, tau)), axis=1)
    return c, where


cyc = lambda s: np.array([np.concatenate((-s[n - e:], s[:n - e])) for e in range(n)], float)  # row e is X^e s
key = rng.integers(-4, 5, (5, n))
mats = [cyc(s) for s in key]
c, where = draw(40000)
shifts = [(c @ M).astype(int) + beta for M in mats]
ell0 = box(0)[0]
f = sum(ell0[d].sum(axis=1) for d in shifts)
flipped = c.copy()
flipped[np.arange(len(c)), where[:, 0]] *= -1
half = (f - sum(ell0[(flipped @ M).astype(int) + beta].sum(axis=1) for M in mats)) / 2
print(f"   a box with no margin, one key: root mean square of a half change {np.sqrt((half ** 2).mean()):.1e}, deviation of J {f.std():.1e}")
check("both lie under the root mean squares of the lemma", np.sqrt((half ** 2).mean()) * alt(1, 10) < Theta and f.std() < F)

print("4. Spread at one root (Lemmas 4 and 6)")
gen = 10  # a generator of the units modulo q
assert all(pow(gen, (q - 1) // r, q) != 1 for r in (2, 3, 11, 31))
zeta = pow(gen, (q - 1) // 512, q)
powers = np.array([pow(zeta, k, q) for k in range(n)], dtype=np.int64)
reps = np.array([pow(gen, k, q) for k in range((q - 1) // 512)], dtype=np.int64)
x = np.sin(pi * ((reps[:, None] * powers[None, :]) % q) / q)
fac = np.sort(np.log2(7 / 16 + 9 / 16 * np.minimum(1, 1 / (alt(8, 1) * x))), axis=1)[:, tau:].sum(axis=1)
eps_y = log2(512) + fac.max() + log2(np.exp2(fac - fac.max()).sum())
P2, P1, hid = 8 - 3 * log2(q), 9 - 4 * log2(q), 8 - 4 * log2(q)
print(f"   excess mass 2^{eps_y:.1f}; dependent triples 2^{P2:.3f}, pairs 2^{P1:.3f}; a key on a given line 2^{hid:.3f}")
check("a polynomial with 207 free coefficients takes a value at a root with chance at most (1 + 2^-113)/q", eps_y < -113)
check("five such factors stay under 1 + 2^-110, and a key lies on a given line at some root with chance under 2^-83.99",
      log2(5.001) - 113 < -110 and hid < alt(-83.99, -84))

print("5. The limit on hints (Lemma 5)")
W = 2 * (G2 - beta) - 1
low_pass = (16 * W / q) ** 1536
p = np.ones(1)
for _ in range(tau):  # the sum of 49 uniform values on 8,192 neighbours; the left half by sums with no cancellation, then mirrored
    m = len(p) + 8191
    cum = np.concatenate((np.cumsum(p), np.full(8191, p.sum())))
    left = (cum - np.concatenate((np.zeros(8192), cum[:-8192])))[:(m + 1) // 2] / 8192
    p = np.concatenate((left, left[:m // 2][::-1]))
v = np.abs(np.arange(len(p)) - (len(p) - 1) / 2) + 24.5
means = -np.log1p(-np.maximum(v - beta, 0) / W)
grid = np.arange(0.02, 2.5, 0.02)
moments = np.array([1536 / tau * log((p * np.exp(tau * th * means)).sum()) for th in grid])
tail = lambda x: min(1.0, exp((moments - grid * x).min()))  # the chance that the sum of the means passes x, for any challenge
within = lambda x: sum(exp(-x + k * log(x) - lgamma(k + 1)) for k in range(56))  # a Poisson value of mean x is at most 55
LAM = alt(75, 70)
eps0, share0 = tail(LAM), within(LAM)
# 1/within(x) - 1 lies under b exp(th x) on [0, LAM]: on each step of 1/16, compare its value at the right end with the left end
steps = np.arange(0, LAM, 1 / 16)
over = np.array([1 / within(x + 1 / 16) - 1 for x in steps])
Dbar = 1 + min((over * np.exp(-th * steps)).max() * exp(m) for th, m in zip(grid, moments))
print(f"   low bits pass with chance {low_pass:.4f}; the sum of the means has mean {1536 * (p * means).sum():.1f} or less, and passes {LAM}"
      f" with chance at most {eps0:.2e}; a Poisson value of mean {LAM} is at most 55 with chance {share0:.4f}; mean of D at most {Dbar:.4f}")
check("the chance is under 8e-8, the share over 1/105, the mean of D under 1.05, and c t0 stays under gamma_2",
      eps0 < 8e-8 and share0 > 1 / 105 and Dbar < 1.05 and tau * 4096 < G2)

print("6. The counts (Theorem, Corollaries, Limits)")
rms = sqrt(16 + 48 * VHI / 255)
terms = [0.016, 4 * 1.101 * 4 * 0.00343, 1.101 * 6 * 2.45e-4 * rms, 4.5 / 1024]
base = sum(terms)
print(f"   root mean square of a shift {rms:.2f}; terms {[round(x, 4) for x in terms]}, sum {base:.4f}")
check("smoothing, the two terms of the weights and the list sum to under 0.1133", base * alt(1, 1.01) < 0.1133)
sig0 = (g + 248) / sqrt(3)
V = lambda sig, L, M, share: sig ** 2 / tau + (201 * L) ** 2 + M * L / (3 * share)
onlooker = lambda share: sqrt(V(sig0, 1, 2 ** 20, share))
ranges = lambda share: onlooker(share) + 2 ** 20 * sqrt(V(0.5, lam, 1, share))  # L_i = lambda R_i, M_i = R_i, sigma_i = R_i / 2
upto25 = lambda share: onlooker(share) + sqrt(25 * V(G1 / sqrt(3 * 0.9), 1.001, 2 ** 21, share))  # the Cauchy-Schwarz inequality over makers
passes = lambda lists, D1, total, eta: log2(2.04 * log(1024 * lists) * D1 * total ** 2 / (0.85 * eta) ** 2)
left_out = lambda lists, D1, total, eta, lost: lost + 1 / 16 + 1 / 36 + lists * (
    0.004 + 256 * 2 ** -60.98 * D1 / low_pass * total ** 2 / (0.14 * eta) ** 2)
out = {}
for name, roots in (("ranges", ranges), ("up to 25", upto25)):
    for tests, eps, share, D, lost in (("low bits", 0, 1, 1, 0), ("hints", 25 * 8e-8, 1 / 105, 1 + 16 * 0.05, 1 / 25 + 1 / 16)):
        total, D1 = roots(share) * alt(1, 1.2), 1 + 1.101 * (D - 1)
        eta = 0.5 - 2.001 * (0.1133 + 432 * eps)
        for lists in (1, 5):
            Q, left = passes(lists, D1, total, eta), left_out(lists, D1, total, eta, lost)
            out[name, tests, lists] = (Q, left, total)
            print(f"   {name}, {tests}, {lists} polynomial(s): Sigma {total / G1:.3f} * 2^19, mu_+ {eta:.4f},"
                  f" passes 2^{Q:.2f}, share left out {left:.4f}")
got = lambda *k: (np.ceil(out[k][0] * 10) / 10, np.ceil(out[k][1] * 100) / 100)
check("ranges that add up to 2^20: 2^41.8 passes and a share of 0.10 left out under the tests on z and low bits,"
      " 2^42.7 and 0.21 with the limit on hints, 2^43 and 0.25 for five polynomials",
      got("ranges", "low bits", 1) == (41.8, 0.10) and got("ranges", "hints", 1) == (42.7, 0.21) and got("ranges", "hints", 5) == (43.0, 0.25))
check("up to 25 independent pieces: 2^44.2 and 0.12, 2^45.2 and 0.24, 2^45.5 and 0.39, with Sigma under 2^19",
      got("up to 25", "low bits", 1) == (44.2, 0.12) and got("up to 25", "hints", 1) == (45.2, 0.24)
      and got("up to 25", "hints", 5) == (45.5, 0.39) and max(v[2] for v in out.values()) < 2 ** 19)
check("five polynomials under the tests on z and low bits: 2^42.1 and 0.13, 2^44.5 and 0.20",
      got("ranges", "low bits", 5) == (42.1, 0.13) and got("up to 25", "low bits", 5) == (44.5, 0.20))
small = 2 ** -60.98 * 2.101 * 4 / 1e-14 + 256 * (105 ** 1.5 * 2 * 2 ** -30.49 / 1e-3) ** 2 + 2 ** -60.98 * 4 / 1e-6
lift = P2 + log2(1 + 2 ** (P1 - P2) * alt(105, 200) ** 2 * 4)
check(f"the small shares of step 3 sum to under 0.001 ({small:.5f}), and both terms of Lemma 4 to under 2^-60.98 (2^{lift:.4f})",
      small < 0.001 and lift < -60.98)
top = alt(1e-4, 1e-3)  # the largest epsilon_0
mass, most_mu = 1 - 1.101 * top - 1e-7, 0.5 - 0.1133  # the least N_A[w] / n, and the largest mu / L
drift, least_mu = 392 * 1.101 / (1 - 1.101 * top), 201 * (0.5 - 2.001 * (0.1133 + 432 * top)) / 2 ** 19
near, ratio = (0.14 + 4.2e-7 / 7e-5) / mass, (sqrt(1.001) + 0.0031) ** 2 * 1.001 / mass ** 2
fewest, thin = passes(1, 1, sig0 / 7, most_mu), exp(-2 * 2 ** 37 * 1e-6 / 104 ** 2)
ends = [512 * k * exp(-2.04 * 0.999 ** 2 / 2.02 * log(1024 * k)) + k * thin for k in (1, 5)]
print(f"   steps 2 to 4: {drift:.2f}, {4.1089 + 432 * top:.3f}, {least_mu:.2e}, {near:.4f}, {ratio:.4f}; passes at least 2^{fewest:.2f},"
      f" Hoeffding's term {thin:.1e}, a miss has chance at most {max(ends):.3f}")
check("the constants 432, 4.2, 201, 7e-5, 0.15, 0.06, 0.62, 0.0031, 1.01 and 2^37 hold, and step 4 ends over one half",
      drift < 432 and 4.1089 + 432 * top < 4.2 and 196 + 4.2 < 201 and least_mu > 7e-5 and near < 0.15 and 0.15 * most_mu < 0.06
      and 0.06 * sqrt(105.001) < 0.62 and 0.62 / 201 < 0.0031 and ratio < 1.01 and fewest > 37 and max(ends) < 0.5)
cands = [5 * log2(512 * (f + alt(1, 2))) for f in (1, 5)]
attempts = [out["ranges", "hints", 1][0] - log2(r) for r in (0.317, 0.195)] + [out["up to 25", "hints", 1][0] - log2(0.317)]
print(f"   candidates 2^{cands[0]:.2f} and 2^{cands[1]:.2f}; attempts 2^{attempts[0]:.2f}, 2^{attempts[1]:.2f} at the stock rate, and 2^{attempts[2]:.2f}")
check("2^50 candidates for one maker and 2^58 for five; over 2^44.3 attempts, 2^45 at the stock rate",
      cands[0] <= 50 and cands[1] < 58 and 1.001 * low_pass < 0.317 and attempts[0] > 44.3 and round(attempts[1]) == 45)
far = np.arange(1, g - 245.0)  # the points nearer the centre than an end of a window, on one side
gauss = (2 * g + 1) / (2 * np.exp(((g - 245) ** 2 - far ** 2) / (2 * (G1 / alt(3, 2.5)) ** 2)).sum())
boxes = (2 * g + 1) * (G1 + 1 - (g - 245)) / (G1 + 1) ** 2 / (1 - 2 * 443 ** 2 / G1 ** 2)
peak = (1.8808, onlooker(1 / 105), (1 - 0.03) / 2 - 0.1133 - 432 * 2e-6)
Qp, lp = passes(5, *peak), left_out(5, *peak, 1 / 25 + 1 / 16)
print(f"   a peaked nonce: theta {gauss:.4f} for a Gaussian of deviation gamma_1 / 3, {boxes:.4f} for two equal boxes;"
      f" at 0.03 passes 2^{Qp:.2f}, share left out {lp:.3f}")
check("both are under 0.03; 2^39.2 passes and 0.22 for five polynomials, under 2^44 attempts at pass rates over 1/27",
      max(gauss, boxes) < 0.03 and Qp < 39.2 and lp < 0.22 and 39.2 + log2(27) < 44)
wide = erf((g + 0.5 + beta) / (G1 / alt(3.1, 3.5)) / sqrt(2)) ** 1280 * 0.317
check(f"a Gaussian nonce of deviation gamma_1 / 3.1 or more passes with chance under 1/27 ({wide:.3f})", wide < 1 / 27)

print("7. A bent case: a box with a margin of 10, one key, 40,000 challenges")
ell, psi0, psi1 = box(10)
wt = np.exp(sum((ell[d] - ell[beta]).sum(axis=1) for d in shifts))
K = kernels(key[0])
at = np.arange(-beta, beta) % 512
worst_case = 0
for name, psi in (("onlooker", psi0), ("maker", psi1)):
    kappa = (np.diff(psi) * K[4][at]).sum() / 4
    vals = psi[shifts[0]] - psi[beta]
    full = np.fft.irfft(np.fft.rfft(np.concatenate((vals, -vals), axis=1)) * np.conj(np.fft.rfft(c, 512)), 512)[:, :n] / tau
    err = np.abs((wt[:, None] * full).sum(axis=0) / wt.sum() - kappa * key[0] * alt(1, 1.1)).max()
    worst_case = max(worst_case, err)
    print(f"   {name}: steps from {np.diff(psi).min():.2f} to {np.diff(psi).max():.2f}, slope {kappa:.3f}, largest departure {err:.3f}")
check("the weighted means are the slope times the key within 0.1, the error of sampling included", worst_case < 0.1)

print("8. The hidden commitment (Lemma 6)")
root = sqrt(18 * 2.0 ** (41 - 47))
cap = 2 * log2((root * 2 ** (23.5 - alt(83.99, 80) / 2) + 2 ** -136.5) / (1 - root))
check(f"an error of 2^-47 p leaves p under 2^-36 (2^{cap:.2f})", cap < -36)
kept = 18 * 2.0 ** 41 * (2 ** -23.5 + sqrt(alt(17, 2.0 ** 36)) * 2 ** -41.995) ** 2
check("and under 2^-272 if the draw has mass at most 17 p", kept < 0.3 and -273 - log2(1 - kept) < -272)
b2, loss = tau * 1280 * (20 / 3) / 124000 ** 2, 2 ** -alt(83.99, 14)
first = lambda j: 0.047 / (1 + 16 * (1 + (j + 1) * log(2)) / (2 * b2))  # Theorem 1 at T = 2 and p = 2^-j, in Hellinger distance
side = lambda e, j: 2 * e + 48 / sqrt(b2) * e * sqrt(1 + log(2.0 ** j / e))  # the right side of Theorem 2 at T = 25
void1 = min(j for j in range(1, 99) if loss * 2 ** j >= first(j))
void2 = min(j for j in range(1, 99) if side(loss / 2 * 2 ** j, j) >= 0.765)
print(f"   Theorem 1 at p = 1/2 gives 2^{log2(first(1)):.2f}; with mass 1 nothing follows from p = 2^-{void1} and 2^-{void2} down")
check("with mass 1 the figures 2^-23.9 and 2^-15.4 stand at p = 1/2, and nothing follows from 2^-57 and 2^-69 down",
      sqrt(first(1)) - sqrt(2 * loss) > 2 ** -11.95 and side(2 ** -15.4 + loss, 1) < 0.765 and (void1, void2) == (57, 69))
check("a filter that keeps one draw in 16 at an error under 2^-11 has mass at most 17 p, which adds under 2^-39.9 and 2^-80.9",
      16 * (1 + 2 ** -alt(5.5, 4)) ** 2 < 17 and sqrt(17 * 2 ** -83.99) < 2 ** -39.9 and 17 * 2 ** -84.99 < 2 ** -80.9)
rate, keys = 1280 * log2(124000 * sqrt(2 * pi)), 1280 * log2(9)
free = n - int(128 * log2(tau) / log2(q)) - int(128 * log2(n * 64) / log2(q))  # slots where neither c nor a' - a vanishes
wrong = keys + alt(6, 1) * free * log2((2 * beta + 1) / q)
print(f"   pieces that must sum to zero: p = 2^-{rate:,.0f}, mass 2^{keys - rate:,.0f}, {free} free slots, wrong keys kept 2^{wrong:,.0f},"
      f" Theorem 1 would give 2^{log2(first(rate)):.2f}")
check("the mass is under 1, the error under 2^-8700, and Theorem 1 would ask for 2^-36.6",
      round(rate) == 23355 and keys < rate and free == 148 and wrong < -8700 and first(rate) > 2 ** -36.6)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
