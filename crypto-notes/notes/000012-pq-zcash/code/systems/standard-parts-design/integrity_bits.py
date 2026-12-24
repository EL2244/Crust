"""Evaluate the integrity bounds of B.3, and Theorem Z of C.2."""
from math import expm1, factorial, floor, log1p, log2, sqrt

EPS, P = 2.0**-132, 2.0**-256


def bits(bound, target=1.0):
    """log2 of the number of queries at which the bound reaches the target, rounded down."""
    lo, hi = 0.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if bound(2**mid) > target else (mid, hi)
    return f"{floor(100 * lo + 1e-9) / 100:.2f}"


def two_budgets(T, Tc, w, eps=EPS):
    """The lemma on two budgets in the base design's B.11, at m = w.

    It counts the Tc classical calls one each, where Theorem C(d) counts blocks.
    """
    q = w * (Tc + T) * P
    e = sqrt(Tc * eps)
    u = T * (sqrt(6 * eps) + sqrt(6 * q))
    omega = Tc * q + 2 * sqrt(q * Tc * T)
    return (u + 2 * sqrt(e * u) + 4.24 * e + sqrt(omega)) ** 2


def col(T, Tc):
    """Lemma 3C of the quantum tower theorem, at unlimited depth and p0 = e0 = p."""
    e = sqrt(Tc * (1 + T + Tc) * P)
    growth = Tc**1.5 * expm1(1.5 * log1p(T / Tc))  # (T + Tc)^1.5 - Tc^1.5
    u = min(sqrt(6 * P) * (T + 2 / 3 * growth), T * sqrt((6 + 12 * (T + Tc)) * P))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e) ** 2


def lemma6(mu, a, n):
    """Gates per query in Lemma 6 of the quantum tower theorem, at error 2^-10."""
    r = 3 * mu + 28
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 27))
    k = r - mu
    return (2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * (k + a + n + 1) + 40)
            + 3 * mu + 2 * a + 11 * n + k + 64)


def show(name, bound):
    print(f"  {name:44} {bits(bound):>7} {bits(bound, 2.0**-20):>7}")


print("Classical: the bound reaches 1, and 2^-20")
for name, w in (("A", 92), ("P", 70)):
    kappa = lambda Q: Q * EPS + (w / 4 + 1 / 3) * Q * Q * P  # Theorem C(b)
    show(f"form 0, kappa alone, shape of {name}", kappa)
    show(f"form 0, with Col, shape of {name}", lambda Q: kappa(Q) + Q * Q * P / 2)
    show(f"form 1, with Col and Er, shape of {name}",
         lambda Q: kappa(Q) + Q * Q * P / 2 + Q * EPS + Q * Q * P)
for layers in (1, 19):  # Lemma D(a) of the base design's B.11, with m = 512
    show(f"coarser count, layers: {layers}", lambda Q: layers * (Q * EPS + 256 * Q * Q * P))
for form, layers in (("0", 1), ("1", 2), ("T", 19)):  # the same with m = 2, and Col
    show(f"form {form}, by blocks", lambda Q: layers * (Q * EPS + Q * Q * P) + Q * Q * P / 2)

print("Quantum: the bound reaches 1, and 2^-20")
# Tc estimates the classical work for 2^40 cells: 2^28 honest calls per cell, and
# for supply integrity also the extraction of every cell (2^31 steps from a P,
# 2^32 with a one-layer seal, and 2^34 from each of the tower's 18 ranks).
starts = []
for form, layers, w, supply in (("0", 1, 92, 2**71), ("1", 2, 92, 2**72), ("T", 19, 512, 18 * 2**74)):
    for event, Tc in (("spend authority", 2**68), ("supply integrity", supply)):
        bound = lambda T: layers * two_budgets(T, Tc, w)
        show(f"form {form}, {event}", bound)
        starts.append((f"form {form}, {event}", log2(layers * Tc * EPS), log2(bound(1))))
for layers in (1, 19):
    print(f"  constant 10, no honest calls, layers: {layers:<6}",
          f"{bits(lambda T: layers * (10 * T * T * EPS + 5 * 512 * T**3 * P)):>7}")

show("form T, supply integrity, at t_X = 2^44", lambda T: 19 * two_budgets(T, 18 * 2**84, 512))
MINING = 2**83  # the cap on the miners' calls in the quantum tower theorem
for event, Tc in (("spend authority", 2**68), ("supply integrity", 2**72)):
    show(f"form 1, {event}, with mining", lambda T: 2 * two_budgets(T, Tc + MINING, 92))

print("log2 of the bound after one query: classical, quantum")
for name, c, q in starts:
    print(f"  {name:44} {c:7.1f} {q:7.1f}")

print("log2 of one collision term (Col or CR), which the quantum columns leave out")
for T, Tc in ((2**54, 2**68), (2**40, 18 * 2**74)):
    print(f"  two budgets at m = 1, T = 2^{log2(T):.0f}, Tc = 2^{log2(Tc):.1f}: {log2(two_budgets(T, Tc, 1, 0.0)):.1f};",
          f"one budget, Tc^3 p: {log2(Tc**3 * P):.1f}")
print(f"  Lemma 3C, T = 2^54, Tc = 2^83 for mining: {log2(col(2**54, MINING)):.1f}")

# Lemma MU. A forgery is priced as a search for a 256-bit key, and each PRF term
# by part (a) of the lemma on readings of PRF+.
N = 2**31
print("Lemma MU: classical", bits(lambda T: 3 * N * T * P))
print("  quantum, forgery term", bits(lambda T: N * 4 * T * T * P))
print("  quantum, PRF terms", bits(lambda T: N * 2 * 4 * T * sqrt(P)))
print(f"  log2 of another key meeting the hidden one, 8 N^2 p: {log2(8 * N * N * P):.1f}")
print("  log2 of the PRF terms with the honest work priced as quantum queries:",
      ", ".join(f"{log2(N * 2 * 4 * T * sqrt(P)):.1f} at 2^{log2(T):.1f}" for T in (2**68, 18 * 2**74)))
# The oracle simulated in quantum RAM, at 2^15 gates a call. Bits in and out: the sizes of
# that theorem, and the root of A (8 * 46 words) with a whole answer (30 blocks, H.1).
simulated = [2**68 * lemma6(68, a, n) / 2**15 for a, n in ((826, 256), (23552, 15360))]
print("  the same with the 2^68 honest calls simulated by Lemma 6:",
      ", ".join(f"{log2(N * 2 * 4 * T * sqrt(P)):.1f} at 2^{log2(T):.1f}" for T in simulated))

nA, leaves, q = 2**45, 2**20, 2**76 + 2**64  # the counts of C.7
print("Theorem Z, log2 of twice each term:",
      f"statistical {log2(2 * sqrt(2 * nA * leaves * P)):.0f},",
      f"reprogramming {log2(2 * nA * q * 2.0**-384):.0f} classical,",
      f"{log2(2 * nA * (sqrt(q * 2.0**-384) + q * 2.0**-385)):.0f} quantum")
