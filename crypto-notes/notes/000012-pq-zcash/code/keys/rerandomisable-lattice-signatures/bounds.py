# What the page's bounds give at its parameters, read from key_law.out, sizes.out and tables_full.out. All values are base-2 logarithms unless marked.
import os, re
from math import log, log2, sqrt

here = os.path.dirname(os.path.abspath(__file__))
read = lambda name: open(os.path.join(here, name)).read()
law, sizes, tables = read("key_law.out"), read("sizes.out"), read("tables_full.out")
num = lambda pattern, text: float(re.search(pattern, text).group(1))
n = 256

# Section 1: one bimodal step at our pass rate, for a challenge of weight 128
M = num(r"1/p0 ([\d.]+)", tables)
V0 = num(r"V0,Vlo ([\d.]+)", tables)
bimodal, ours = sqrt(128 / (2 * log(M))), 1 / sqrt(V0)
print(
    f"bimodal step: width {bimodal:.2f} steps, ours {ours:.3f}, " f"extra bits a coefficient {log2(bimodal / ours):.2f}"
)

# Section 4: the worst of G seeds of the matrix, 2^30 keys, 2^64 shifted keys
X = num(r" X (-[\d.]+)", law)
pok = num(r"p_ok ([\d.]+)", law)
cap = num(r"over the pass rate (-[\d.]+)", sizes)
for G in (128, 256):
    print(
        f"worst of 2^{G} seeds: 2 q_c e_U {65 + (X + 30 + G) / 2 - log2(pok):.2f}, "
        f"its term for the cap {65 + G + 30 + cap:.1f}"
    )

# Section 5: theta expanded from h states of 32 bytes
for h in (0, 30):
    step = log2(2.0 ** (2 + 64 + h / 2 - 128) + 2.0 ** (2 * h - 256))
    print(f"2^{h} states, 2^64 queries: {step:.1f}; void from {126 - h / 2:.0f}")

# Section 7: success t / 2^(0.292 b) in time t, Q = T, and the T at which a bound reaches 1/2
sis = num(r"new point host (\d+) \d+ third", sizes)
search = num(r"key search (\d+)", sizes)
cost = lambda b: 0.292 * b
half = lambda lg: (-lg - log2(34) - 2) / 2  # sqrt(34 T^2 2^lg) = 1/2
print(f"classical cost at {sis:.0f}: {cost(sis):.1f}")
print(f"Theorem 9, no seed opened: {half(-cost(sis)):.1f}")
print(f"Theorem 9, 2^30 seeds opened: {half(-cost(sis)) - log2(2.72) - 30:.1f}")
for b in (search, 863):
    both = log2(2.0 ** -cost(sis) + 2.0 ** (60 - cost(b)))
    print(f"Theorem 10, search instance at {b:.0f}: {half(both):.2f}")
print(f"32-byte digests: T^2 2^-257 reaches 1/2 at {(257 - 1) / 2:.0f}")
print(f"32-byte seeds, 2^30 keys: T times {30 - 256}")

# Appendix A: Theorem 12 with advantage t / 2^(0.265 b) in time t, Q = Q' = T, without e_T
b = num(r"l \+ 1 samples (\d+)", sizes)
loss, quantum = log2(1.35) + 4.3, 0.265 * b
print(f"quantum cost at {b:.0f}: {quantum:.1f}")
print(f"time 50 sqrt(Q) T at 2^64: {log2(50) + 96:.1f}")
print(f"e* at 2^64: {(loss + log2(50) + 96 - quantum) / 1.5:.1f}")
print(f"void from, by the instance: {(quantum - loss - log2(50)) / 1.5:.1f}")
print(f"void from, by the term in 2^-n: {(n - loss - log2(34)) / 2:.1f}")
