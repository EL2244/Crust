#!/usr/bin/env python3
"""A block on the profile of 35 directions beside one on 18, in rows 0, 1 and 3 (proofs/block-sessions.md, section 9).

Run: python3 block_35_directions.py
The layout is that of the rule in moulin/block.py, the fields are counted as in _carries_forms.py, and the attempts are those of block_attempts.out, where each signer draws the whole dither.
Counts of points, lines and attempts come from Table 1 of specs/signs-on-lines.md. Both profiles take the scales (5, 20), the only ones at which the rejection theorem has a row for 35 directions,
and the constants of the row with its chance that own checks fail. MB is 10^6 bytes sent by one party."""
import sys
from fractions import Fraction
from importlib import import_module

F = import_module("_carries_forms")
B, C, K = F.B, F.C, F.K
PROFILES = {18: (B.POINTS, B.LINES, B.BLOCK, B.tries("lines")), 35: (93 * 139**2, 675840, 240, B.tries("35 directions"))}
CAPS = {"ring, 164 bits": (6, 656, Fraction(21, 5)), "ring, 166 bits": (21, 648, Fraction(28, 5)), "degree 256": (21, 648, Fraction(28, 5))}
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def price(row, directions, t, how, tried=None):
    """MB for a block and for a later signature, with blocks made again."""
    (base, _, _, cell, more, own), (points, lines, size, attempts) = F.ROWS[row], PROFILES[directions]
    count, pairs, copies = LAID[row, directions]
    opened = points + 2 * lines + (2816 + 764) * size

    def engine(s, layout, shown, _=114):
        m, old, new = list(base(s, layout, shown, cell)), K.old(s, len(pairs), shown), how(s, len(pairs), shown)
        m[2] = tuple(x - a + b + more for x, a, b in zip(m[2], old, new))
        return tuple(m)
    C.engine = engine
    sent = B.session(t, count, len(pairs), opened, 8835 + 3 * 2946 + copies + 2 * lines + (2816 + F.EACH) * size, size, 68)[0] / (1 - own) ** t
    C.engine, a = F.RING, tried or attempts[t]
    return sent / 1e6, (sent * a / size + C.online(1)[0] * a * (1 - F.VOID)) / 1e6


LAID = {(row, d): B.layout(size, group, lines, points + 2 * lines) for row, (group, _, _) in CAPS.items() for d, (points, lines, size, _) in PROFILES.items()}
check("control: 18 directions return the layouts and the prices of _carries_forms.py", all(
    LAID[row, 18][0] == F.ROWS[row][1] and abs(price(row, 18, t, how, F.ATT[t][0])[1] * 1e6 / F.later(row, t, how)[0] - 1) < 1e-9 for row in CAPS for t in (2, 17) for how in (K.old, K.new)))
for row, (_, cap, norm) in CAPS.items():
    count, pairs, _ = LAID[row, 35]
    upper = B.norm(count, pairs)[2]
    check(f"{row}: 35 directions take {count} ciphertexts and {len(pairs)} pairs for {LAID[row, 18][0]} and {len(LAID[row, 18][1])}, with the norm under {-int(-upper * 1000 // 1) / 1000}, within L1'",
          count <= cap and len(pairs) <= 728 and len(set(pairs)) == len(pairs) and upper <= norm)
change = {}
for name, how in (("Multiply of Table 5", K.old), ("by carries", K.new)):
    for row in CAPS:
        cells = {t: (price(row, 18, t, how), price(row, 35, t, how)) for t in PROFILES[35][3]}
        change.update({(name, row, t): 100 * (b[1] / a[1] - 1) for t, (a, b) in cells.items()})
        print(f"{name}, {row}: block at 17 signers {cells[17][0][0]:.0f} and {cells[17][1][0]:.0f}; later signature " + "; ".join(f"{t}: {a[1]:.2f} and {b[1]:.2f} ({change[name, row, t]:+.1f}%)" for t, (a, b) in cells.items()))
for t in PROFILES[35][3]:
    x = [v for k, v in change.items() if k[2] == t]
    print(f"{t} signers, {PROFILES[18][3][t]} and {PROFILES[35][3][t]} attempts: from {min(x):+.1f}% to {max(x):+.1f}%")
check("control: at the attempts of 18 directions the profile would save at 17 signers too", all(price(row, 35, 17, K.old, PROFILES[18][3][17])[1] < price(row, 18, 17, K.old)[1] for row in CAPS))
sys.exit(0 if good else 1)
