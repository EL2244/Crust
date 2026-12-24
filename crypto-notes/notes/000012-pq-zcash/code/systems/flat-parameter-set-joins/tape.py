#!/usr/bin/env python3
"""Uploads with the signature's chains on a tape, and the terms of Lemma 6.

A row block has 64 strips. The plain circuit has 770 strips of chains. A tape with G networks has
31 G + 2 strips of chains and one strip for each network. One more block holds the rest of the
payment, and has room for two of these strips.
The misfit probabilities are inputs, from ../../short-proofs/shorter-proofs-priced/signature-tape/run.out.
"""

import sys

sys.path[:0] = ["../../shared/flat-counts", "../../shared/ledger-readings"]
from math import ceil, log2, sqrt
from joint_set import lv, opt, whole

opt.grid = whole
print("upload in kB on set A at K = 128, 256, 512")
for name, strips in (("plain", 770), ("tape, G = 18", 31 * 18 + 2 + 18), ("tape, G = 16", 31 * 16 + 2 + 16)):
    blocks = ceil((strips - 2) / 64) + 1
    sizes = [lv(K, 23, blocks, 17088, 111.5, E1=119.5, po=1152, nx=32)["body"] / 1e3 for K in (128, 256, 512)]
    print("  %-13s %3d strips, %2d blocks:" % (name, strips, blocks), " ".join("%.1f" % s for s in sizes))

INDICES, ACCOUNTS = 66, 30
print("log2 of the terms of Lemma 6")
for name, cor in (("G = 18, offset 45", -199.81), ("G = 18, offset 43", -207.80)):
    mis = cor + INDICES  # union bound over the indices of the hypertree
    # 2^63 queries and the standard load, at 8 units a step
    time = log2(8 * (2**63 + 2**38 * 2**26 + 2**37))
    print(
        "  %s: cor %.1f, mis %.1f, U mis %.1f, T cor at T = 2^122 %.1f, (2T+1)^2 cor at T = 2^%.1f %.1f"
        % (name, cor, mis, mis + ACCOUNTS, cor + 122, time, cor + 2 * (time + 1))
    )
print("  G = 16: cor -67.9, planned payments at which C_k cor is 2^-20: 2^%.1f" % (67.89 - 20))
print("log2 of the quantum term for accounts chosen after the seed, at q = 2^63 and q_c = 2^60.5")
for name, cor in (("G = 18, offset 45", -199.81), ("G = 18, offset 43", -207.80)):
    print("  %s: %.1f" % (name, cor + INDICES + 2 * log2(2 * 2**63 + sqrt(2**60.5 + 1))))
