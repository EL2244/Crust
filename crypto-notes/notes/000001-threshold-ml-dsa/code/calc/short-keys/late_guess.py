"""The numbers that proofs/short-keys-steps.md prints.

Run: python3 late_guess.py
"""
from math import e, exp, floor, lgamma, log, log1p, log2, pi, sqrt

Q, N, BASE, GAMMA2 = 8380417, 256, 12.8, 261888
NILAS_65 = {  # largest T: weights of y1, weights of y2, bits, cap on nonces
    3: ((1, 7, 49, 346, 949), (1, 7, 49, 277), 9, 4640), 5: ((1, 7, 49, 346, 949), (1, 7, 49, 277), 10, 4640),
    9: ((1, 7, 49, 346, 949), (1, 7, 49, 277), 11, 4640), 17: ((1, 7, 49, 346, 631), (1, 7, 49, 195), 11, 2357),
    33: ((1, 7, 49, 346, 363), (1, 7, 49, 133), 12, 1151), 67: ((1, 7, 49, 346), (1, 7, 49, 85), 12, 553),
    128: ((1, 7, 49, 243), (1, 7, 49, 51), 13, 277)}
NILAS_87 = {
    3: ((1, 7, 49, 246), (1, 7, 49, 154), 9, 3963), 9: ((1, 7, 49, 246), (1, 7, 49, 154), 10, 3963),
    17: ((1, 7, 49, 246), (1, 7, 49, 154), 11, 3963), 33: ((1, 7, 49, 156), (1, 7, 49, 93), 11, 1680),
    67: ((1, 7, 49, 113), (1, 7, 49, 64), 12, 956), 128: ((1, 7, 49, 66), (1, 7, 49, 21), 12, 423)}


def width(w):
    return BASE * sqrt(sum(x * x for x in w))


def tail(c):
    """ln of Banaszczyk's factor (c sqrt(2 pi e) exp(-pi c^2))^256."""
    return N * (log(c * sqrt(2 * pi * e)) - pi * c * c)


def gauss_sum(least, r):
    """ln bounds on rho_r(L) and rho_r(L - 0) for a lattice of rank 256 and minimum least."""
    here, whole = least / (r * sqrt(N)), float("inf")
    for k in range(3000):
        c = max(here, 0.4) + k / 1000
        if tail(c) < -1e-9:
            whole = min(whole, N * log(r * c * sqrt(N) / least) - log1p(-exp(tail(c))))
    rest = tail(here) - log1p(-exp(tail(here))) if here > 0.399 and tail(here) < 0 else float("inf")
    return whole, rest


def ideal_sum(s, sigma):
    """The same for the lift to Z^256 of an ideal with s free slots, at the dual width q/(sigma sqrt(2 pi))."""
    r = Q / (sigma * sqrt(2 * pi))
    whole, rest = gauss_sum(Q ** ((N - s) / N), r)
    dual, _ = gauss_sum(Q ** (s / N) / Q, 1 / r)
    return min(whole, N * log(r) - (N - s) * log(Q) + dual), rest


def theta(s1, s2, l, k):
    """log2 of a bound on the mean over a k by l matrix of the dual sum Theta, as in Flurry's Lemma 6 (c)."""
    terms = []
    for s in range(1, N + 1):
        g, _ = ideal_sum(s, s1)
        f, rest = ideal_sum(s, s2)
        part = min(k * f, log(k) + rest + (k - 1) * f)
        terms.append(lgamma(N + 1) - lgamma(s + 1) - lgamma(N - s + 1) - l * s * log(Q) + l * g + part)
    top = max(terms)
    return (top + log(sum(exp(t - top) for t in terms))) / log(2)


def add(*bits):
    top = max(bits)
    return top + log2(sum(2.0 ** (b - top) for b in bits))


def mass(bits, k):
    """log2 of 16 (n_w/q)^(256 k), the largest mass of a point for a uniform vector."""
    return 4 + N * k * log2((2 * floor(2 * GAMMA2 + Q / 2**bits + 1) + 1) / Q)


print("Nilas: set, largest T, nonce widths, log2 of the mean of Theta at sqrt(2) times these widths, log2 (L + 1)")
for name, rows, l, k in (("65", NILAS_65, 5, 6), ("87", NILAS_87, 7, 8)):
    th = {t: theta(sqrt(2) * width(r[0]), sqrt(2) * width(r[1]), l, k) for t, r in rows.items()}
    for t, r in rows.items():
        print(f"  {name} {t}: {width(r[0]):.0f}, {width(r[1]):.0f}; {int(th[t])}; {log2(r[3] + 1):.1f}")
    wide = [t for t in rows if th[t] < 0]
    print(f"  rows that smooth: T up to {max(wide)}; log2 of the distance, summed over them {add(*((th[t] + 1) / 2 - 1 for t in wide)):.1f};"
          f" log2 of the mass of a point at 9 bits {mass(9, k):.1f}")
print(f"control, Flurry's row for 128 makers at its own widths: {int(theta(width((1, 7, 49, 346, 672)), width((1, 7, 49, 65)), 5, 6))} (-765 there)")

u, q, qc = 40, 128, 80
s = add(q, qc)
print(f"the step to the published problem in Theorem A at U = 2^{u} and L = 4640: {2 * q - 384 + log2(1.004) + u + log2(4641):.1f}")

print(f"collision of a 48-byte hash: classical {2 * q - 385}", end="")
for depth in (40, 64):
    x = 2 * sqrt(2) * 2.0 ** ((depth + q) / 2)
    print(f"; depth 2^{depth}: {log2(min((x + 2.0**qc) ** 2, 4 * (x + 2.0 ** (qc / 2)) ** 2)) + s - 384:.1f}", end="")
print()
