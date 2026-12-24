#!/usr/bin/env python3
"""Times the programs leaf, aggregate and bench of code/shared/blake3-proof.

Usage: timings.py wallet | merge | parallel K. Each program runs on one thread unless a line says otherwise.
"""

import os, re, sys
from statistics import mean, median

from quiet import num, processor, run

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = HERE + "/../../shared/blake3-proof/target/release/"
MAIN = "11,49,1,1,8,0,512,6,12,48,18,4,12,28,19"
M148 = "11,49,1,1,8,0,512,6,12,55,18,4,12,33,16"
FIXED = "11,49,1,1,8,2,512,6,12,48,18,4,12,28,19"
WALLET = [  # nb, rows, lanes, hiding, salt words, binary trees, n_fin, then (k, d, t, g) for each level
    ("703", "10,49,1,1,8,0,192,6,11,45,18,4,12,25,15"),
    ("831", "10,49,1,1,8,0,224,6,13,35,18,4,12,25,18"),
    ("831, slower", "10,49,1,1,8,0,224,6,14,31,18,4,15,19,20"),
    ("959", "10,49,1,1,8,0,256,6,11,48,18,4,12,25,20"),
    ("959, faster", "10,49,1,1,8,0,256,6,10,57,19,4,10,32,16"),
    ("1,471", "11,49,1,1,8,0,384,6,12,44,21,4,12,27,18"),
    ("main", MAIN),
    ("main, plain", "11,49,1,0,0,0,512,6,12,48,18,4,12,28,19"),
    ("main, ordinary salts", "11,49,1,1,0,0,512,6,12,48,18,4,12,28,19"),
    ("1,983, lower rate", "11,49,1,1,8,0,512,6,13,40,22,4,13,25,20"),
    ("1,983, slower", "11,49,1,1,8,0,512,6,15,31,21,4,12,28,19"),
    ("1,983, binary nodes", "11,49,1,1,8,1,512,6,12,48,18,4,12,28,19"),
    ("1,983, fixed key", FIXED),
    ("1,983, 148 bits", M148),
    ("4,031", "12,49,1,1,8,0,128,6,13,48,19,4,13,28,19,3,12,24,13"),
]
PAIR = "12,52,1,0,0,0,400,6,14,39,19,5,13,24,21"
FAST = "12,52,1,0,0,0,512,6,11,70,19,5,11,32,17"
W128 = "15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15"
W148 = "15,51,1,0,0,0,448,6,12,122,20,4,11,63,18,4,11,36,16"
TREE128 = [
    MAIN,
    "2:1:0:2:16:" + W128,
    "3:2:1:2:8:" + W128,
    "4:2:1:2:1:12,52,1,0,0,0,404,6,15,33,24,5,15,20,22",
    "8:4:0:3:1:11,52,1,0,0,1,344,6,18,21,24,4,17,17,21",
]
# 148 bits for the wallet and merge proofs, of which there are many; the block's two wraps have 130
TREE148 = [
    M148,
    "2:1:0:2:16:" + W148,
    "3:2:1:2:8:" + W148,
    "4:2:1:2:1:12,52,1,0,0,0,456,6,15,34,24,5,15,21,20",
    "8:4:0:3:1:11,52,1,0,0,1,360,6,18,22,21,4,17,17,23",
]
MERGE = [  # wallet shape, then id:child:two:id bits:children:shape for each merge
    ("pairs", [MAIN, "2:1:0:2:2:" + PAIR, "3:2:1:2:2:" + PAIR, "4:2:1:2:1:11,52,1,0,0,1,400,6,16,26,24,4,15,20,22"]),
    ("pairs, higher rate", [MAIN, "2:1:0:2:2:" + FAST, "3:2:1:2:2:" + FAST]),
    ("wrap of a wallet proof", [MAIN, "2:1:0:1:1:11,52,1,0,0,1,400,6,14,34,19,4,14,22,21"]),
    ("128-bit tree", TREE128),
    ("148-bit tree", TREE148),
    ("fixed-key children", [FIXED, "2:1:0:2:16:15,51,1,0,0,0,472,6,12,113,19,4,12,47,19,4,10,36,15"]),
]


def merges(outs):
    """One line for each merge of a tree, over several runs; returns the mean proving times."""
    rows = list(zip(*[re.findall(r"^.*?bits .*$", o, re.M) for o in outs]))
    for r in rows:
        t = [num("prove", x) for x in r]
        print(
            f"  id {num('id', r[0]):.0f}, height {num('height', r[0]):.0f}, {num('k', r[0]):.0f} children: calls {num('hash', r[0]):.0f},"
            f" prove mean {mean(t):.0f} ms (runs {min(t):.0f} to {max(t):.0f}), verify {min(num('verify', x) for x in r):.1f} ms,"
            f" bytes with accumulator {mean(num('bytes', x) + num('[+]acc', x) for x in r):.0f}, bits {num('bits', r[0])}"
        )
    return [mean(num("prove", x) for x in r) for r in rows]


def tree(t):
    t16, t8, wraps = t[0], mean(t[1:3]), t[3] + t[4]
    print(
        f"  per wallet proof T16/16 + T8/112 = {t16 / 16 + t8 / 112:.0f} ms; wraps {wraps / 1e3:.1f} s;"
        f" 1,024 wallet proofs with a core for each merge {(t16 + 2 * t8 + wraps) / 1e3:.1f} s"
    )


print(processor())
what = sys.argv[1]
if what == "wallet":
    print(run([HERE + "/rates/target/release/rates"])[0][0], end="")
    print("Wallet proofs: 5 runs of 21 proofs; the first proof of a run is timed as cold, the others give its mean")
    passes = [[run([BIN + "leaf", shape])[0] for _, shape in WALLET] for _ in range(5)]
    for (name, shape), runs in zip(WALLET, zip(*passes)):
        f = lambda key: [num(key, o[o.index("bits") :]) for o, _, _ in runs]
        commit = median(num("commit0", o) for o, _, _ in runs)
        print(
            f"  {name}: {shape}\n    calls {f('n')[0]:.0f}, bits {f('bits')[0]}, prove median {median(f('mean')):.0f} ms"
            f" (runs {min(f('mean')):.0f} to {max(f('mean')):.0f}), cold {median(f('cold')):.0f} ms, committing level 0 {commit:.0f} ms,"
            f" memory {median(m for _, m, _ in runs):.0f} MB, largest {max(f('bytes')):.0f} bytes,"
            f" verify {min(f('verify')):.1f} ms, verifier's calls {f('hash')[0]:.0f}"
        )
    print("True randomness from RDSEED, in a fresh process: median of 3")
    for name, shape in (WALLET[6], WALLET[1]):
        runs = [run([BIN + "leaf", shape], TAPE="1")[0] for _ in range(3)]
        f = lambda key: median(num(key, o) for o, _, _ in runs)
        print(
            f"  {name}: {f('tape'):.0f} bytes, draw {f('draw'):.0f} ms, prove {f('prove [(]cold[)]'):.0f} ms,"
            f" whole process {median(c for _, _, c in runs) * 1e3:.0f} ms"
        )
    print("A payment with two inputs and two outputs, at 132 bits")
    for load in "SL":
        print("  " + run([BIN + "bench", load, "2", "2", "auto"])[0][0].strip())
elif what == "merge":
    print("Merge proofs: 6 runs, each the mean of 4 proofs of one input; verifying includes deciding the accumulator")
    passes = [[run([BIN + "aggregate"] + args)[0] for _, args in MERGE] for _ in range(6)]
    for (name, args), runs in zip(MERGE, zip(*passes)):
        print(f"{name}: memory {median(m for _, m, _ in runs):.0f} MB")
        t = merges([o for o, _, _ in runs])
        if len(t) == 5:
            tree(t)
else:
    k = int(sys.argv[2])
    for name, args in MERGE[3:5]:
        print(f"{name}, alone on one core: 2 runs")
        alone = merges([run([BIN + "aggregate"] + args)[0][0] for _ in range(2)])
        tree(alone)
        print(f"{name}, {k} jobs at once, one core each")
        jobs = merges([o for o, _, _ in run([BIN + "aggregate"] + args, jobs=k)])
        tree(jobs)
        print(f"  wide merges take {(jobs[0] + jobs[1]) / (alone[0] + alone[1]):.2f} times as long as alone")
        print(f"{name}, one job on {k} cores: 2 runs")
        many = merges([run([BIN + "aggregate"] + args, threads=k)[0][0] for _ in range(2)])
        tree(many)
        print(
            f"  core time of the wide merges is {k * (many[0] + many[1]) / (alone[0] + alone[1]):.2f} times that of one core"
        )
