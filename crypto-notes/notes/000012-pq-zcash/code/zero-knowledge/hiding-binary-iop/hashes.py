#!/usr/bin/env python3
"""Times the crate code/short-proofs/blake3-leaf-proof/hashes on each hash, on one core.

Build it first with hashes.py build. Round errors are those of Theorem 1, in the wider formats of Section 3.5.
"""

import os, re, subprocess, sys
from math import ceil, comb, log2, sqrt
from statistics import median

import quiet
from quiet import num

CRATE = os.path.dirname(os.path.abspath(__file__)) + "/../../short-proofs/blake3-leaf-proof/hashes"
# name, cargo features, words per call, index bits per call, w, wallet shape, children, merge shape
# A shape is nb, rows, lanes, hiding, salt words, binary trees, then (k, d, t, g) for each level.
ROWS = [
    (
        "P1, keyed BLAKE3",
        "",
        196,
        1.5,
        8,
        "11,49,1,1,8,0,6,12,48,18,4,12,29,15",
        2,
        "12,52,2,0,0,0,6,13,48,18,4,13,28,19,3,12,24,17",
    ),
    (
        "P1, TurboSHAKE256",
        "k12",
        312,
        2,
        9,
        "11,39,1,1,8,0,6,12,58,17,5,12,29,15",
        3,
        "12,42,2,0,0,0,6,14,48,18,4,12,36,17,3,12,25,20",
    ),
    (
        "P1, BLAKE2s",
        "b2s",
        266,
        1,
        9,
        "11,67,1,1,8,0,7,12,48,18,4,11,32,17",
        3,
        "13,35,1,0,0,0,6,14,57,19,4,14,32,16,4,13,23,19",
    ),
    (
        "P1, SHAKE256",
        "k24",
        616,
        2,
        10,
        "11,77,1,1,8,0,7,12,58,17,5,12,29,15",
        2,
        "12,40,1,0,0,0,6,14,57,19,4,13,36,17,4,11,28,19",
    ),
    (
        "P1, BLAKE2b-256",
        "b2b",
        612,
        2,
        10,
        "11,77,1,1,8,0,7,13,48,18,5,12,30,10",
        3,
        "12,40,1,0,0,0,6,15,48,18,4,13,36,17,4,12,25,20",
    ),
    (
        "P1, SHA-256's compression",
        "sha",
        395,
        1,
        9,
        "11,99,1,1,8,0,7,12,48,18,4,11,32,17",
        3,
        "13,50,1,0,0,0,6,15,48,18,4,14,32,16,4,12,25,20",
    ),
    (
        "P2, BLAKE2b-384",
        "p2,b2b",
        616,
        1.5,
        10,
        "11,77,1,1,10,0,7,12,102,18,4,11,68,16",
        2,
        "13,80,1,0,0,0,7,14,102,18,4,14,60,19,3,13,50,15",
    ),
    (
        "P2, TurboSHAKE256",
        "p2,k12",
        324,
        1,
        9,
        "11,81,1,1,10,0,7,11,103,15,4,9,78,11",
        3,
        "14,84,1,0,0,0,7,14,102,18,4,13,67,20,3,12,54,20",
    ),
    (
        "P2, SHAKE256",
        "p2,k24",
        628,
        1,
        10,
        "11,79,1,1,10,0,7,11,123,14,4,11,68,16",
        2,
        "14,80,1,0,0,0,7,14,121,19,4,14,67,20,4,12,54,20",
    ),
]
P2_LOW_RATE = "11,77,1,1,10,0,7,13,87,20,4,14,50,15"
P2_WRAP = "12,80,1,0,0,1,7,17,60,19,4,15,49,21,3,16,36,19"


def bits(shape, w, log_q):
    """The least round error, in bits, with the best M for each level."""
    a = list(map(int, shape.split(",")))
    nb, lanes, levels = a[0], a[2], [a[i : i + 4] for i in range(6, len(a), 4)]
    m, worst = nb + w, []
    for l, (k, d, t, g) in enumerate(levels):
        before, m = m, m - k
        n, D, best = t << d, (1 << m) - 1, 0
        for M in (2**i for i in range(2, 13)):
            A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
            L, B = n * (A - D) // (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D
            counts = [B + 2 * L] + (
                [2**31 * L, (lanes + 1) * 2 ** (nb + w - 6) * L] if l == 0 else [comb(L, 2) << before]
            )
            # The next list has fewer than 2^20 members, which bounds the second term of a query round.
            query = g - log2(((A - 1) / n) ** t + (t + 1) * 2.0 ** (20 - log_q))
            best = max(best, min(query, log_q - log2(max(counts))))
        worst.append(best)
    return min(worst)


def run(features, program, *args):
    return quiet.run([f"{CRATE}/target/{features or 'b3'}/release/{program}", *args])[0]


def wallet(features, per_call, w, shape):
    runs = [p[shape] for p in passes]
    f = lambda key: [num(key, re.search(r"\bn \d+ ok.*", o)[0]) for o, _, _ in runs]
    t = median(f("prove"))
    print(
        f"  wallet {shape}: bits {bits(shape, w, 320 if 'p2' in features else 192):.2f}, calls {f('n')[0]:.0f}, prove {t:.0f} ms,"
        f" {1e3 * t / f('n')[0] / per_call:.0f} us per index bit, {f('bytes')[0]:.0f} bytes, memory {runs[0][1]:.0f} MB,"
        f" verify {min(f('verify')):.1f} ms, verifier's calls {f('hash')[0]:.0f}, multiplications {f('mul')[0]:.0f}"
    )
    return t


def merge(label, line, shape, w, features):
    print(
        f"  {label} {shape}: bits {bits(shape, w, 320 if 'p2' in features else 192):.2f}, calls {num('hash', line):.0f},"
        f" prove {num('prove', line):.0f} ms, bytes with accumulator {num('bytes', line) + num('acc', line):.0f},"
        f" verify {num('verify', line):.0f} ms"
    )


if sys.argv[1:] == ["build"]:
    for row in ROWS:
        subprocess.run(
            ["cargo", "build", "-q", "--release", "--features", row[1], "--target-dir", f"target/{row[1] or 'b3'}"],
            cwd=CRATE,
            env=dict(os.environ, RUSTFLAGS="-C target-cpu=native"),
            check=True,
        )
    sys.exit()

print(quiet.processor())
print(
    "Wallet proofs: median of 5 runs, each the fastest of 5 proofs. Merges: the fastest of 6 proofs, of children of the merge's own shape"
)
shapes = [(row[1], row[5]) for row in ROWS] + [("p2,b2b", P2_LOW_RATE)]
passes = [{shape: run(features, "leaf", shape) for features, shape in shapes} for _ in range(5)]
base = None
for name, features, words, per_call, w, shape, k, node in ROWS:
    print(f"{name}: {words} words and {per_call} index bits per call")
    t = wallet(features, per_call, w, shape)
    wrap = [f"4:2:1:2:1:{P2_WRAP}"] if features == "p2,b2b" else []
    lines = run(features, "aggregate", shape, f"2:1:0:2:{k}:{node}", f"3:2:1:2:{k}:{node}", *wrap)[0]
    lines = re.findall(r"\bid \d+ k .*", lines)
    own = min(lines[1:3], key=lambda x: num("prove", x))
    merge(f"merge of {k}", own, node, w, features)
    work = num("prove", own) / (k - 1)  # a tree has 1/(k - 1) merges for each wallet proof
    base = base or (t, per_call, work)
    print(
        f"  against the first row: proving {t / base[0]:.2f}, per index bit {t / per_call / base[0] * base[1]:.2f}, merging work per wallet proof {work / base[2]:.1f} ({work:.0f} ms)"
    )
    if wrap:
        merge("final wrap", lines[3], P2_WRAP, w, features)
        wallet(features, per_call, w, P2_LOW_RATE)
