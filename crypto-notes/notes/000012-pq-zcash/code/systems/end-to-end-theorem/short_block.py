"""The short block proof's parameters for batches of 64 to 8,192 cells, and the quantities that Theorem S reads.

Statements are those of notes/short-proofs/short-block-proof.md. The opening and the keel come from its shapes.py.
An error d / 2^128 is brought to the target by grinding alone. The other errors are evaluated here.
"""
import sys
from functools import lru_cache
from math import ceil, log2
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.append(str(Path(__file__).resolve().parent.parent.parent / "short-proofs" / "short-block-proof"))
from shapes import TAG_BITS, TARGETS, full_shape, lbinom, m_term, tail

Q = 2.0 ** -128
SLOTS = [2 ** i for i in range(6, 14)]
SHAPE = {100: 100, 112: 112, 120: 128, 124: 128}
# The outer commitment PP: k, r, A*, mu, positions, bits of a node. Positions are ground by 22 bits.
OUTER = {100: (2304, 543, 3861, 64, 21, 224), 112: (2816, 667, 4338, 64, 25, 256), 128: (3072, 737, 4591, 64, 28, 256)}
OUTER_GRINDING = 22


def pin(field_bits, points, k, r, threshold):
    assert threshold >= k + 2 * r + 1
    return 2.0 ** (lbinom(points, k + 2 * r + 1) - lbinom(threshold - r - 1, k + r) - field_bits * (r + 1))


def plain(k, n, t):
    return ((1 + k / n) / 2 + 1 / n) ** t + Q


def grinding(d, target):
    return max(0, ceil(log2(d)) + target - 128)


def outer(shape):
    """The largest error of Lemma 2 and Theorem PP after grinding, and the grinding for zeta."""
    k, r, threshold, mu, t, _ = OUTER[shape]
    target, a = TARGETS[shape][0], max(threshold, k + r + 7 * mu) - 1
    sizes = [2 ** (17 - node.bit_length()) for node in range(t, 2 * t)]
    positions = 2.0 ** (sum(log2(a / t / size) for size in sizes) - OUTER_GRINDING)
    degrees = (2, 15, k // mu + r)
    return (max(pin(32, 2 ** 16, k, r, threshold), positions, *(d * Q * 2.0 ** -grinding(d, target) for d in degrees)),
            grinding(degrees[-1], target))


@lru_cache(None)
def inner(shape, n):
    """(eps, S, keel terms, largest grinding) for n slots, with cuts."""
    target, _, g, b, _, _ = TARGETS[shape]
    s = full_shape(shape, n)
    alpha = [((k + e - 1 + x) / size) ** t for k, size, t, e, x, *_ in s["levels"]]
    level0 = plain(s["k0"], s["n0"], s["t0"])
    # One challenge draws the positions of the opening's level 0, which count twice, and of the keel's level 1.
    errors = [(2 * level0 + alpha[0]) * 2.0 ** -s["g0"]] + [a * 2.0 ** -g for a in alpha[1:]]
    # Front end and cuts, fixed constraints, layers, Lemma S, the keel, folds of level 0.
    degrees = [4 * n, log2(n) + 8, 2 ** 14, 381, 254, 64, 58, 9, 4, s["n0"] + 6]
    for _, k, size, t, _, r, threshold in s["upper"]:
        if r:
            errors += [2 * pin(128, size, k, r, threshold) * 2.0 ** -b,
                       2 * ((threshold / size) ** t + Q) * 2.0 ** -g]
            degrees.append(2 * 3)
        else:
            errors.append(2 * plain(k, size, t) * 2.0 ** -g)
            degrees.append(2 * (size + 2))
    errors += [d * Q * 2.0 ** -grinding(d, target) for d in degrees]
    trees = (s["m"] + m_term(n // 8, n // 8)) * 2.0 ** -b  # the last tree holds the weights of the cuts
    keel = [(2.0 ** (-32 * s["j"] - 2 - b) / (e + 1), 2.0 ** (tail(size, 2.0 ** -TAG_BITS, x) - b))
            for _, size, _, e, x, *_ in s["levels"]]
    return max(errors), trees, keel, max(s["g0"], g, b, *(grinding(d, target) for d in degrees))


@lru_cache(None)
def worst(name):
    """The largest value of each quantity over all sizes of batch."""
    shape = SHAPE[name]
    rows = [inner(shape, n) for n in SLOTS]
    return dict(eps=max(row[0] for row in rows), S=max(row[1] for row in rows),
                junk=max(j for row in rows for j, _ in row[2]), tags=max(l for row in rows for _, l in row[2]),
                outer=outer(shape)[0], node=OUTER[shape][5], b=TARGETS[shape][3], b_h=TARGETS[shape][4])


if __name__ == "__main__":
    for shape, (target, _, g, b, b_h, _) in TARGETS.items():
        k, r, threshold, mu, t, node = OUTER[shape]
        print(f"shape {shape}: target 2^-{target}; grinding {b} after a root, {b_h} after a hidden word, "
              f"{g} at positions")
        print(f"  outer commitment: k {k}, r {r}, A* {threshold}, mu {mu}, {t} positions, {node}-bit nodes; "
              f"error 2^{log2(outer(shape)[0]):.2f}, grinding {outer(shape)[1]} for zeta")
        for n in SLOTS:
            s, (eps, trees, keel, most) = full_shape(shape, n), inner(shape, n)
            upper = ", ".join(f"{u[3]} of {u[2]}" + (f" (pinned: k {u[1]}, r {u[5]}, A* {u[6]})" if u[5] else
                                                     f" (k {u[1]})") for u in s["upper"])
            print(f"  n = {n}: level 0 opens {s['t0']} of {s['n0']} after {s['g0']} bits; then {upper}; "
                  f"J {s['j']}, keel opens {[level[2] for level in s['levels']]} "
                  f"at rates 1/{[level[1] // level[0] for level in s['levels']]}")
            print(f"      eps 2^{log2(eps):.2f}, S 2^{log2(trees):.2f}, "
                  f"J_i term Q^2 2^{log2(max(j for j, _ in keel)):.1f}, L_i term Q 2^{log2(max(l for _, l in keel)):.1f}, "
                  f"largest grinding {most}")
