"""The work of one extraction, and the honest work per cell (Section 4 of cell-transfer-bounds.md).

The unit is one hash call. A product of two 64-bit words, with two additions and
its memory accesses, is charged one unit, and an addition alone 1/16 of a unit.
A product in the cubic extension takes 9 products of words.
Shapes and verifier counts are read from the prototype's counts.out and
counts-keyed.out. Both modes are charged the glue matrices of registry_sizes.out.
"""
import re
from math import ceil, log2
from pathlib import Path

HERE = Path(__file__).parent
ADD, EXT = 1 / 16, 9


def fft(n):
    """An additive transform on n = 2^j points."""
    return n // 2 * (n.bit_length() - 1)


def locator(n):
    """The product of up to n linear factors by a tree, its values and those of its derivative, inverted."""
    tree = sum(n // (2 << j) * (3 * fft(2 << j) + (2 << j)) for j in range(n.bit_length() - 1))
    return tree + 2 * fft(n) + ADD * fft(n) + 4 * n


def erasures(n, m):
    """One row: multiply by the locator, interpolate, differentiate, evaluate, divide, read 2^m coefficients."""
    return 2 * n + 2 * fft(n) + ADD * fft(n) + fft(1 << m)


class Shape:
    def __init__(s, text, calls, mul, dot, log_tweaks):
        head, _, pin = text.partition("@")[0].partition("/")
        v = [int(x) for x in head.split(",")]
        s.name, s.nb, s.R, s.zk = "@" + text.partition("@")[2], v[0], v[1], v[3]
        s.levels = [v[i:i + 4] for i in range(7, len(v), 4)]
        s.A = int(pin.split(",")[1])
        s.verifier = int(calls) + EXT * (int(mul) + 8 * int(dot))
        s.tweaks = 2**float(log_tweaks) if log_tweaks else None

    def tree_calls(s):
        """Hash calls in all the Merkle trees: 64 bytes a call, an index word or a seal, binary nodes."""
        if s.tweaks:                        # keyed data: one call per tweak
            return s.tweaks
        total = 0
        for l, (k, d, t, _) in enumerate(s.levels):
            words = 3 << k if l else s.R + 11 * s.zk
            total += (t << d) * (ceil(words / 8) + 2)
        return total

    def extractor(s):
        """From the last level to the first: find the agreement set, and interpolate every row on it."""
        total, m = 0, s.nb + 8
        for l, (k, d, t, _) in enumerate(s.levels):
            m -= k
            n = t << d
            size = 1 << (n - 1).bit_length()
            rows = 3 << k if l else s.R
            if l == len(s.levels) - 1:      # pinned: test the pin, then run Gao's decoder on A points, 4 A^2 a row
                total += (rows + 1) * fft(size) + n * rows + rows * 4 * s.A**2
                continue
            fold = n * (EXT << k) if l else n * (3 * s.R + EXT * s.zk)
            unmask = n * (s.R + 3) * 8 if s.zk and not l else 0
            total += unmask + 3 * fft(size) + fold + locator(size) + rows * erasures(size, m)
        return total

    def alone(s):
        """Everything but the child's claims. Decoding is charged one unit per word of the trace."""
        return s.verifier + s.tree_calls() + s.extractor() + (256 << s.nb)


def claims(child, registry):
    """Two hints and an accumulator. The block matrices are taken as dense; an entry of glue costs 3 products."""
    block = 3 * 2**28 * 3 * ADD
    tables = EXT * (2**19 + 2**17 + 2**14)
    return 2 * block + 3 * EXT * (child + registry) + 3 * tables


def shapes(name):
    counts = (HERE / "../../shared/cell-prototype" / name).read_text()
    line = r"^(\S+@\d+) .*hash: (\d+), mul: (\d+), dot: (\d+).*?(?:2\^([\d.]+) tweaks in trees)?$"
    return [Shape(*x) for x in re.findall(line, counts, re.M)]


stored = [int(x) for x in re.findall(r"^\d+ @\d+ \S+ (\d+)", (HERE / "registry_sizes.out").read_text(), re.M)]

print("log2 of the work of one extraction")
for name in ("counts.out", "counts-keyed.out"):
    print(name)
    print("shape  verifier  tree calls  extractor  with this registry  with 255 circuits")
    for s in shapes(name):
        small, large = (s.alone() + (0 if s.zk else claims(max(stored), r)) for r in (sum(stored), 255 * max(stored)))
        print(f"{s.name:5} {log2(s.verifier):9.1f} {log2(s.tree_calls()):11.1f} {log2(s.extractor()):10.1f}"
              f" {log2(small):19.1f} {log2(large):18.1f}")
print(f"glue entries: 2^{log2(sum(stored)):.1f} in this registry, 2^{log2(max(stored)):.1f} in its largest circuit")

# A compression has 7 * 8 * 14 operations on 32-bit words. Take 16 lanes, two instructions a cycle, 4 GHz.
rate = 4e9 * 16 * 2 / (7 * 8 * 14)
print(f"\nlog2 of honest work, at 2^{log2(rate):.1f} compressions per core-second")
# Seconds allowed for each step, above the times in Appendix E of cell-design.md in either hash mode.
per_cell = {"proving a cell": 0.16, "merging it": 0.015, "validating it": 0.024 / 512,
            "absence and insertion, two nullifiers": 2 * 0.0016}
for name, seconds in per_cell.items():
    print(f"  {name:40}{log2(seconds * rate):6.1f}")
print(f"  {'one version of a cell, in all':40}{log2(sum(per_cell.values()) * rate):6.1f}")
print(f"  {'one block proof, with the steps below it':40}{log2(3 * rate):6.1f}")
print(f"  {'one wallet scanning one cell':40}{log2(144e-6 * rate):6.1f}")
