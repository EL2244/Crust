"""Key generation for Graupel's table with no key cycle in four long runs.

Run: python3 acyclic_keygen_four.py   (about a minute)
It lays the keys, squares and groups of _acyclic_keys.txt on four runs by the rule of acyclic_keygen.py, holds each run against the caps
of a block in row 0 (proofs/block-sessions.md, L1'), and counts the bytes beside those of the 13 short runs. It is rough: no proof covers
this layout, and fields keep their widths. A long run draws twelve candidates, one in range for each tested bit. The chance that own checks
fail and the fixed fields come from variants/block_layout_rows.out and moulin/engine_modules.out. Controls: two runs exceed the caps, and
six candidates end most sessions.
"""
import re
import sys
from math import comb, prod

import acyclic_keygen as A

CAPS, NORM = (656, 728), 4.2
stored = lambda name, pattern: [float(x) for x in re.search(pattern, (A.HERE.parent / name).read_text()).groups()]
own, = stored("variants/block_layout_rows.out", r"control, row 0: .* own ([0-9.]+)")
ring, modules = stored("moulin/engine_modules.out", r"fixed fields of the engine: ring (\d+) bytes, modules (\d+) bytes")
inside = A.PM / 2 ** 44
short_of = lambda need, drawn: sum(comb(drawn, k) * inside ** k * (1 - inside) ** (drawn - k) for k in range(need))


def dealt(short, count):
    """Tested bits are dealt evenly from the last run down, with the key bit in run 0. Keys with no square fill the runs up evenly."""
    squared = [a for a, _ in short["products"]]
    others = [k for k in short["keys"] if k not in squared]
    groups = sum((r["groups"] for r in short["runs"]), [])
    most, size = -(-(len(squared) + 1) // count), -(-len(short["keys"]) // count)
    runs = []
    for i in reversed(range(count)):
        some = [squared.pop() for _ in range(most if i else len(squared))]
        more = [others.pop() for _ in range(size - len(some) if i else len(others))]
        runs.insert(0, dict(keys=some + more, prods=[(k, k) for k in some], first=int(i == 0), groups=groups[i::count]))
    return runs


def laid(lines, short, count):
    rule, A.place = A.place, lambda *_: dealt(short, count)
    f, A.place = A.figures(lines), rule
    shapes = [A.shape(r, len(r["groups"]), f["D"]) for r in f["runs"]]
    return f, shapes, all(x[0] <= CAPS[0] and x[1] <= CAPS[1] and x[2] <= NORM ** 2 for x in shapes)


ok = []
check = lambda text, good: (ok.append(good), print(("ok   " if good else "FAIL ") + text))
lines = (A.HERE / "_acyclic_keys.txt").read_text().splitlines()
short = A.figures(lines)
S = [A.shape(r, len(r["groups"]), short["D"]) for r in short["runs"]]
print(f"{short['R']} short runs: {sum(x[0] for x in S)} ciphertexts, {sum(x[1] for x in S)} pairs")
four, L, fits = laid(lines, short, 4)
for i, (r, x) in enumerate(zip(four["runs"], L)):
    print(f"run {i}: {len(r['keys'])} keys, {len(r['prods']) + r['first']} tested bits, {len(r['groups'])} groups; {x[0]} ciphertexts, {x[1]} pairs, row sum {x[2]}, long row {x[5]}")
check(f"four runs: {sum(x[0] for x in L)} ciphertexts and {sum(x[1] for x in L)} pairs, each run within {CAPS[0]}, {CAPS[1]} and a norm of {NORM}",
      fits and sorted(sum((r["keys"] for r in four["runs"]), [])) == sorted(short["keys"]) and sum(len(r["prods"]) for r in four["runs"]) == len(short["products"]))
fewer = short["R"] - four["R"]
print(f"{fewer} runs fewer save {fewer * ring / 1e6:.1f} MB of fixed fields")
for t, n in ((3, 5), (17, 25), (128, 128)):
    gain = [[a - b for a, b in zip(A.sent_received(short, t, n, rule, 1), A.sent_received(four, t, n, rule, 1))] for rule in (A.C.old, A.C.new)]
    ends = 1 - (1 - A.lay.own_checks(n)) ** short["R"], 1 - (1 - own * 1e-4) ** (n * four["R"])
    print(f"{t} of {n}: four runs save {gain[0][0] / 1e6:.1f} MB sent and {gain[0][1] / 1e6:.1f} received, with carries {gain[1][0] / 1e6:.1f} and {gain[1][1] / 1e6:.1f}; "
          f"own checks end {100 * ends[1]:.1f}% of sessions for {100 * ends[0]:.1f}%, {100 * (1 - ends[1] / ends[0]):.0f}% fewer; "
          f"modules add {short['R'] * (modules - ring) / 1e6:.0f} MB, and in four runs {', '.join('%.0f' % ((four['R'] * (modules - ring) - g[0]) / 1e6) for g in gain)} with carries")
print(f"at the constants of short runs: up to {four['masks']} projection masks a run (cap {A.CAP_MASKS}); room under P/2 {A.down(four['room'], 2)} bit for {A.down(short['room'], 2)}; "
      f"mu {A.up(four['mu'])} over the base's {A.up(A.mu)}; shifts {A.up(four['shift'])} for {A.up(short['shift'])}")
bits = lambda f: [len(r["prods"]) + r["first"] for r in f["runs"]]
few = lambda f, least, drawn: 1 - prod(1 - short_of(max(b, least), drawn) for b in bits(f) if b)
check(f"too few candidates in range end a session with {A.up(few(four, 0, 12))}, and on short runs with {A.up(few(short, 2, 6))}", few(four, 0, 12) < few(short, 2, 6))
check(f"control: six candidates in a long run end {100 * few(four, 0, 6):.0f}% of sessions", few(four, 0, 6) > 0.5)
two, x, fits = laid(lines, short, 2)
check(f"control: two runs exceed the caps, with up to {max(y[0] for y in x)} ciphertexts and {max(y[1] for y in x)} pairs", not fits)
sys.exit(0 if all(ok) else 1)
