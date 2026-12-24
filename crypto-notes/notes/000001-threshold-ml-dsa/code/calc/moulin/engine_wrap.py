#!/usr/bin/env python3
"""What a batch of unaided Moulin shows once the numbers of its samples wrap (proofs/moulin-engine-modules.md, section 11; proofs/block-sessions.md, section 1).

Run: python3 engine_wrap.py

A number of a sample has 16 bits, so ciphertexts j and j + 1,024 stand on the same vectors, and n_a has one byte. The layout is the true one of engine_layouts.py, with room for more stacks.
C1's test on n_a keeps a layout within the caps of L1. The play drops this test, and a build that tests the caps again refuses the long batches below.
The play runs on slots at the true P. It is handed the difference of two slots on one vector, which variants/modules_inputs.py reads from the samples of its toy.
It also sees the opened squares of sources and the opened differences of first and later keys (entries 1 and 3 of Table 6 of specs/moulin-unaided-engine.md).
"""
import random
import sys

from engine_layouts import Layout, N, finish

P = 240 * 8380417 * 2**13 + 1
WRAP = 1024


def batch(tries):
    """The count of ciphertexts, the places of each test row, and the ciphertexts whose slots all hold sources of signs."""
    out, rows, grid = Layout(32 * N), [], (tries + 2) // 12 + 1
    out.lay(("keys",), 982, 9, list(range(2946)))
    for i in range(tries):
        start = N * ((i + 3) // 12) + 1363 * ((i + 3) % 12)
        rows.append(range(start, start + 1067))
        out.lay(("test", i), 1, 3201, list(rows[-1]))
        out.lay(("cell", i), 1, 120, list(range(start + 1067, start + 1107)))
        out.lay(("digits", i), 256, 3, list(range(start + 1107, start + 1363)))
    out.lay(("tag",), 1, 2946, [v for v in range(32 * N) if not out.taken[v]][:982])
    left = [v for v in range(N * grid) if not out.taken[v]]
    over = max(0, 429 * tries - len(left))
    at = left[:429 * tries] + [N * grid + v for v in range(over)]
    for i in range(tries):
        out.lay(("covers", i), 429, 1, at[429 * i:429 * (i + 1)])
    signs = 21 * 11264 * (tries // 4)
    count, pairs, free = finish(out, [3] * grid + [1] * -(-over // N), [(11264 * (tries // 4), "plain"), (11264 * (tries // 4), "sign")], 2946, signs + (764 + 1165) * tries, 3)
    new = max(b for a, b in pairs if a != b) + 1
    return count, rows, {k for k in range(new, count) if free - (count - k - 1) * N <= signs}


def root(x):
    """A square root modulo P, where P - 1 has the factor 2^17."""
    q = (P - 1) >> 17
    m, c, t, r = 17, pow(7, q, P), pow(x, q, P), pow(x, (q + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, m) if pow(t, 1 << i, P) == 1)
        b = pow(c, 1 << (m - i - 1), P)
        m, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return r


def play(rows, sources, rng):
    """The test rows whose keys the adversary finds at all places. A key ciphertext that meets no sources gives no difference."""
    found = 0
    for row in rows:
        right = True
        for l in range(3):
            key, a = [rng.randrange(P) for _ in row], [rng.randrange(1, P) for _ in row]
            met = 6 * (row[0] // N) + l + WRAP in sources
            gap = [(x - k) % P if met else 0 for x, k in zip(a, key)]
            square, link = [x * x % P for x in a], [(key[0] - k) % P for k in key]
            first = [k for k in ((u * root(square[0]) - gap[0]) % P for u in (1, -1)) if pow(k - link[1] + gap[1], 2, P) == square[1]]
            right = right and len(first) == 1 and [(first[0] - x) % P for x in link] == key
        found += right
    return found


if __name__ == "__main__":
    rng, seen = random.Random(1), []
    for tries in (32, 200, 252):
        count, rows, sources = batch(tries)
        seen.append(play(rows, sources, rng))
        print("%sbatch of %d: %s ciphertexts, %d of them on the vectors of another; the keys of %d of %d test rows show"
              % ("" if count > WRAP else "control, ", tries, format(count, ","), 2 * max(0, count - WRAP), seen[-1], tries))
    sys.exit(0 if seen == [0, 0, 252] else 1)
