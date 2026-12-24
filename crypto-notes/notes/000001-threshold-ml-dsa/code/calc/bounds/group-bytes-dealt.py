"""Numbers for proofs/lower-bounds/group-bytes-dealt.md.

Run:  python3 group-bytes-dealt.py              prints the figures and checks them
      python3 group-bytes-dealt.py --controls   changes one input of each figure; each check must then fail
"""
import sys
from math import comb, e, floor, log2, pi, sqrt

import numpy as np

CONTROLS = "--controls" in sys.argv
Q = 8380417
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def share(rows, t, f, g):
    m, h = 1280 / rows, t - f
    return (m + f) / (m * t) + max([(m - u) / u * comb(h - g, u - g) / comb(h, u) for u in range(g, floor(m) + 1)] + [0]) / m


def bits(sigma, d, noise):
    ratio = Q**6 / ((2 * sigma * sqrt(pi)) ** 5 * (2 * noise * sqrt(pi)) ** 6)
    return 1536 * log2(Q / sqrt(2 * pi * e * (d * d + noise * noise + 1 / 12))) - 256 * log2(1 + ratio) - 40


least = [min(share(rows, 17 + CONTROLS, 8, g) for rows in range(143, 1281)) for g in (1, 2, 3)]
check(f"Theorem 1 at T = 17, f = 8, least over 143 to 1,280 rows: {least[0]:.4f}, {least[1]:.4f}, {least[2]:.4f} for g = 1, 2, 3",
      all(0 <= x - y < 0.001 for x, y in zip(least, (0.210, 0.135, 0.124))))
size, base, errors = 2**18, np.arange(-200, 201), []
mass = np.exp(-base**2 / (2 * 12.8**2))
for weights in [(1, 7, u) for u in (42, 45, 47, 48)] + [(1, 7, 49, u) for u in (12, 37, 43, 52, 55, 61, 76, 109, 148)]:
    spectrum = np.ones(size)
    for w in weights:
        grid = np.zeros(size)
        grid[(w * (9 if CONTROLS else 1) * base) % size] = mass / mass.sum()
        spectrum = spectrum * np.abs(np.fft.fft(grid))
    errors.append(abs(np.mean(spectrum**2) * 2 * 12.8 * sqrt(sum(w * w for w in weights) * pi) * (9 if CONTROLS else 1) - 1))
check("two sums of base draws on each of 13 lists of weights agree with chance 1 / (2 sigma sqrt(pi)), to nine places", max(errors) < 1e-9)
table = {12000: ((545, 5550, 11038), (600, 5250, 11068), (608, 5200, 11072), (947, 3950, 11175), (1532, 2920, 11242)),
         15000: ((545, 5900, 10620), (600, 5550, 10643), (608, 5500, 10646), (947, 4170, 10722), (1532, 3050, 10771))}
more = 1000 * CONTROLS
for d in table:
    found = [floor(bits(s, d + more, n)) for s, n, _ in table[d]]
    check(f"Table 1 at d = {d}: " + ", ".join(map(str, found)), found == [x for _, _, x in table[d]])
holders = bits(545, 12000, 5550) / (3840 + 2000 * CONTROLS)
check(f"a message of 480 bytes needs {holders:.2f} holders or more, so three", 2 < holders <= 3)
each = [bits(608, 12000 + more, 5200) / 72, bits(947, 12000 + more, 3950) / 72]
check(f"the commitment takes {each[0]:.1f} and {each[1]:.1f} bytes from each of nine signers", [floor(x) for x in each] == [153, 155])
response = [1280 * log2(s * sqrt(2 * pi * e)) for s in (608, 947, 1532)]
sums = [response[0] / 72 + each[0], response[1] / 72 + each[1], (response[2] + bits(1532, 12000 + more, 2920)) / 128]
left = [response[0] / 72 - each[0], response[1] / 72 - each[1]]
check(f"with the response {sums[0]:.0f}, {sums[1]:.0f} and, at f = 1, {sums[2]:.0f} bytes; left {left[0]:.0f} and {left[1]:.0f}",
      [round(x) for x in sums + left] == [355, 367, 214, 47, 57])

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
