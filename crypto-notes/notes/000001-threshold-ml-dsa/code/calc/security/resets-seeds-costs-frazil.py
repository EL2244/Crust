"""Costs and terms of the sealed engine (proofs/resets-seeds.md, section 8) for Frazil.

Run:  python3 resets-seeds-costs-frazil.py   (a second)

On slots each round from 2 on has packed places. All seal them, or only the rounds with a lifted mask, e_u or e_o, while the others take a fresh label.
With no slots all preparers send each kept place, and e_o and Open move from a panel of f + 1 to all. After the message the tags ride on terms.
The rounds and senders are those of the programs of a build.
Control: the shape returns the tags that were counted on Serac's built batch of nonces, and one round fewer does not.
"""
import sys
from math import comb, log2

TAG, LABEL = 32, (0.4 / comb(24, 12), 1.0 / comb(24, 12))      # core-seconds for one more label on one seed, as for the signers on cores
sealed = lambda m, rounds: TAG * (m - 1) * rounds
ok = sealed(13, 64) == TAG * 768 and sealed(13, 63) != TAG * 768
print("control: 64 sealed rounds among 13 give the 768 tags of Serac's batch, and 63 do not:", ok)
# T, M, f; for three and two rounds the printed kB on deep and short circuits, attempts a signature (variants/moulin_tables_costs.out) and rounds that must be sealed; attempts a batch
for t, m, f, three, two, size in ((3, 4, 1, (59, 63, 1.75, 6), (78, 82, 1.89, 6), 36), (5, 7, 2, (42, 45, 1.77, 6), (60, 63, 1.91, 6), 36), (7, 10, 3, (34, 36, 1.77, 6), (52, 54, 1.90, 6), 36),
                                  (9, 13, 4, (29, 31, 1.77, 6), (49, 51, 1.90, 6), 35), (13, 19, 6, (24, 25, 1.78, 6), (46, 47, 2.09, 7), 35), (17, 25, 8, (22, 23, 1.78, 6), (47, 48, 2.11, 7), 36)):
    for name, (kb, short, a, must) in (("3.2", three), ("2.15", two)):
        out = []
        for depth, plain, rounds, gated in (("deep", kb, 59, must), ("short", short, 12, 5)):
            x, y = (a / size * sealed(m, r) / 1e3 for r in (rounds, gated))
            out.append("%s: sealed +%.2f kB (%.1f%%), fresh +%.2f (%.1f%%) with %d labels a batch, %.3f to %.3f core-seconds" % (
                depth, x, 100 * x / plain, y, 100 * y / plain, rounds - gated, *(a / size * (rounds - gated) * comb(m - 1, f) * z for z in LABEL)))
        print("%d of %d on slots, %s rounds, %d kB, or %d on short circuits | %s" % (t, m, name, kb, short, " | ".join(out)))
print("no slots: the busiest party adds nothing, and one outside the panel %.0f bytes a signature (Open in two rings, e_o on 6.5 kits)" % (1.8 / 36 * (32 + 704) + 6.5 * 22 / 8))
print("a list: no byte, and 2(T - 1) calls of F; a seal on each step would add %s bytes at T = 3, 9, 17" % ", ".join(str(sealed(t, 1)) for t in (3, 9, 17)))
Qh, Qs, M = 128, 72, 25
print("terms at 2^128 calls and 2^72 attempts and kits among 25: seals %d, seeds of owners %d, private seeds %.1f in place of %.1f, messages %d as before" % (
    Qh - 256, Qh - 256, log2(M) + Qs + Qh - 512, log2(M) + Qs + Qh - 384, Qh - 254))
sys.exit(0 if ok else 1)
