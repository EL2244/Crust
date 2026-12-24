#!/usr/bin/env python3
"""Bytes and rounds of one block per session in rows 0 to 4 (proofs/block-sessions.md, Tables 2, 5 and 6 and sections 7 and 8; ideas/test-hidden/block-sessions.md, Tables 1 and 2).

Run: python3 block_costs.py   (about a minute, 1 GB)
Bytes are counted field by field by moulin/costs.py, block.py, engine_modules.py and engine_sizes.py, on layouts that are placed slot by slot. The chance that a party's own checks fail
comes from block_layout_rows.py and engine_sizes.py. Attempts for a signature come from block_attempts.out, with one deviation, or for a centred row as a mean over nine files with their range. All parties are honest, and no framing is counted.
The stored rows of the crate moulin-block control row 0, and the runs of prototypes/moulin-modules rows 2 to 4. No run reaches row 1, 67 signers or a centred row. MB is 10^6 bytes that one party sends, unless a line says received.
"""
import json
import re
import sys
from math import ceil
from pathlib import Path

import numpy as np

import _block_walk as W
import block_layout_rows as L
import engine_sizes as S

HERE = Path(__file__).resolve().parent
B, EM, N = L.B, L.EM, L.N
C, VOID = B.costs, B.VOID
RING, CHECKS = C.engine, C.own_checks
ONLINE, good = C.online(1)[0], True
LINES, CENTRED, PLAYED = B.tries("lines"), B.tries("centred"), (HERE / "block_attempts.out").read_text()
runs = [(int(t), float(p), float(e)) for t, p, e in re.findall(r"(\d+) signers: p = (\S+) \(one deviation (\S+)\)", PLAYED)]
SPREAD = {t: min((abs(1 / p - a), e / p) for s, p, e in runs if s == t)[1] for t, a in LINES.items()}      # one deviation over the count, from the run that gave it
FILES = {int(t): (float(a), float(b)) for t, a, b in re.findall(r"(\d+) signers: .* files from (\S+) to (\S+)\)", PLAYED)}
OWN = {row: L.column(**form)[0]["own"] / 1e4 for row, form in ((0, L.ROW0), (1, L.ROW1), (3, L.ROW3))}
WIDER = 2 * 128 * (42 + 2 * 28) // 8                     # two more bits in Cm, in the claims modulo Q_1 and in their first moves
ENGINE = {0: (RING, 114, 0), 1: (RING, 116, WIDER), 3: (EM.engine, 114, 0)}
for row in (2, 4):
    f = S.figures(*S.ROWS[row], S.BLOCK)[0]
    OWN[row], ENGINE[row] = float(f["own"]), (S.engine(*S.ROWS[row], [67] + f["bits"][1:], 0), 114, 0)      # the last bit of pr_1 is added below, as in the other rows


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def engine(row, more=0):
    """The five messages of the row's engine."""
    base, bits, wider = ENGINE[row]
    def fields(t, layout, opened, _=114):
        m = list(base(t, layout, opened, bits))
        m[2] = C.add(m[2], (wider + more, wider + more))
        return tuple(m)
    return fields


def block(row, t, lay):
    """Sent and received in one block on this layout, and the factor for blocks that are made again. Layouts differ in their openings by the ties of copies alone."""
    C.engine = engine(row)
    x = B.session(t, lay[0], lay[1], SQUARES, sum(ROUNDS.values()) - RULE[2] + lay[2], B.BLOCK, 68)
    C.engine = RING
    return x, (1 - OWN[row]) ** -t


def later(row, t, lay, attempts):
    x, again = block(row, t, lay)
    return x[0] * again * attempts / B.BLOCK + ONLINE * attempts * (1 - VOID)


def keys(row):
    """Key generation at 25 and a resharing at 17 of 25, on the constants of the row's column, with 68 bits for pr_1."""
    C.engine, C.own_checks = engine(row, 32), lambda t: 1 - (1 - OWN[row]) ** t
    r = C.cell(17, 25, "small", C.HASHED)
    C.engine, C.own_checks = RING, CHECKS
    return r


def layout(group, skip=False):
    """Ciphertexts, pairs and ties of copies, and the list of pairs. With skip, step 5 of the rule does not see the last triple."""
    s = W.Layout(group)
    count, pairs = s.count, s.pairs
    if skip:
        fixed, last = s.right.max() // N + 1, set(np.unique(s.copies // N)[-3:])
        empty = N - np.bincount(np.concatenate(s.cells) // N, minlength=fixed)
        asked, need, have, squared = set(s.left[W.LINES:] // N), len(s.free), 0, []
        for c in range(fixed):
            if c not in last and (c in asked or (empty[c] >= 5461 and have < need)):
                squared.append(c)
                have += empty[c]
        more = max(0, -(-(need - have) // N))
        count, pairs = fixed + more, [p for p in pairs if p[0] != p[1]] + [(c, c) for c in squared + list(range(fixed, fixed + more))]
    return (int(count), len(pairs), len(s.copies)), pairs, s


def by_round(s):
    """Values that rounds 4 to 11 open, from a walk of all formulas of the block. Round 11 leaves out void attempts."""
    tally, opens = {}, W.Walk.opens
    def count(w, entry, rnd, x, mask=None):
        tally.setdefault(id(w), {})
        tally[id(w)][rnd] = tally[id(w)].get(rnd, 0) + x.lat.size
        return opens(w, entry, rnd, x, mask)
    W.Walk.opens = count
    last = W.walk(s)
    W.Walk.opens = opens
    out = dict(tally[id(last)])
    out[11] *= 1 - VOID
    return out


mb = lambda x, n=2: f"{x / 1e6:.{n}f}"
(RULE, _, walked), (FOUR, _, _) = layout(21), layout(6)
LAY, SQUARES, ROUNDS = {0: FOUR, 1: RULE, 2: RULE, 3: RULE, 4: RULE}, len(walked.opened), by_round(walked)

print("Controls")
rows = [json.loads(line) for line in (HERE.parents[2] / "benchmarks/rows/block-sessions-ring.jsonl").read_text().splitlines()]
first = {r["setting"]["t"]: r["low"] for r in rows if r["what"] == "bytes-first"}
def off(t, lay):
    """The shortest first signature of a row, less one or two attempts online and the count of a block at the nearest whole number of void attempts, each of which saves 121 + 768 values."""
    return min(((first[t] - a * ONLINE - block(0, t, lay)[0][0] - 5.5 * 889 * (B.BLOCK * VOID - v), v, a) for v in range(9) for a in (1, 2)), key=lambda x: abs(x[0]))
check("row 0: " + "; ".join(f"at {t} signers the row has {first[t]:,} bytes, {off(t, FOUR)[0]:+.1f} from the count at {off(t, FOUR)[1]} void attempts and {off(t, FOUR)[2]} online" for t in first), all(abs(off(t, FOUR)[0]) < 10 for t in first))
check("plant, four more openings: it misses these rows", all(abs(off(t, (*FOUR[:2], FOUR[2] + 4))[0]) > 10 for t in first))
ran = re.findall(r"^\$ modules ([234]) block (\d+) \d+\nseed 0: sent (\d+) B.* of (\d+) attempts that", (HERE.parents[1] / "prototypes/moulin-modules/runs.txt").read_text(), re.M)
gap = lambda lay: [(row, t, int(x) - block(int(row), int(t), lay)[0][0] - 5.5 * 889 * (B.BLOCK * VOID - B.BLOCK + int(live))) for row, t, x, live in ran]
check("rows 2 to 4, bytes of a run less the count at its void attempts: " + ", ".join(f"row {row} at {t} {x:+.1f}" for row, t, x in gap(RULE)), len(ran) == 6 and all(abs(x) < 10 for *_, x in gap(RULE)))
check("plant, four more openings: it misses these runs", all(abs(x) > 10 for *_, x in gap((*RULE[:2], RULE[2] + 4))))
C.EXPECTED["here"] = RULE[:2]
second = S.engine(*S.ROWS[3], [67] + S.figures(*S.ROWS[3], S.BLOCK)[0]["bits"][1:], 0)
check("row 3 at 2, 17 and 67 signers: engine_sizes.py sends the bytes of engine_modules.py in each message", all(a[0] == b[0] for t in (2, 17, 67) for a, b in zip(second(t, "here", SQUARES), EM.engine(t, "here", SQUARES))))
ring = C.cell(17, 25, "small", C.HASHED)
C.engine = EM.engine
modules = C.cell(17, 25, "small", C.HASHED)
C.engine = RING
print(f"batches of 32 at 17 of 25: {mb(ring['runs'][32][0], 1)} a batch and {mb(ring['one'][0])} a signature on the ring, {mb(modules['runs'][32][0], 1)} and {mb(modules['one'][0])} at rank 64")
print("attempts at 2, 17 and 67 signers " + ", ".join(f"{LINES[t]:.3f} ({CENTRED[t]:.3f})" for t in (2, 17, 67)) + "; own checks fail in rows 0 to 4 with " + ", ".join(f"{OWN[row]:.2e}" for row in range(5)))

print("Table 2, fields at rank 64")
D, R = EM.D, EM.RANK
fields = {"samples": RULE[0] * C.size(N, 114), "Ka, Kb": C.size(EM.PACKED * D, 118), "Uc": C.size(EM.ROWS_UC * D, 104 + 99), "Ko": C.size(EM.TRI * D, 75 + 70),
          "Ua, Ub": C.size((EM.ESCROW + 2 * R) * D, 2 * 68), "Ca, Cb, Cm": C.size(R * D + 128 * EM.PARTS, 2 * 68) + C.size(128 * EM.PARTS, 164),
          "projections, claims, responses": 32 * (68 + 21 + 22 + 16 * 23 + 27 + 23) + 170752 + C.size((EM.ESCROW + R) * D, 14)}
C.EXPECTED["here"] = RULE[:2]
up, key, products, moves, response = EM.engine(17, "here", SQUARES)
product = C.size(RULE[1] * N, 40 + (15 * 17).bit_length())
fixed = C.add(up, key, products, moves, response)[0] + 32 - fields["samples"] - product      # the first projection takes 68 bits in a block
check(", ".join(f"{k} {mb(v)}" for k, v in fields.items()) + f"; the fixed part is {mb(fixed)}", sum(fields.values()) - fields["samples"] == fixed)

print("A block at 17 signers in row 3")
(sent, got), again = block(3, 17, RULE)
c, opened, load = C.HASHED, 5.5 * sum(ROUNDS.values()), 5.5 * (5895 + 768 * B.BLOCK * (1 - VOID))
echo = C.echo(17, c["opening"])[0]
small = 64 + 3 * c["toss"] + 3 * echo + C.echo(17, 0)[0] + C.mac_check(17, c)[0]
check(f"ciphertexts {mb(fields['samples'], 1)}, products {mb(product, 1)}, openings {mb(opened, 1)}, fixed part {mb(fixed, 1)}, loading {mb(load, 1)}, tosses and tags {mb(small, 3)}; "
      f"sum {mb(sent)}, received {mb(got, 1)}; the coordinator takes in {17 * sent / 1e9:.2f} GB", abs(fields["samples"] + product + opened + fixed + load + small - sent) < 1)
split = {"0": 64, "1": up[0] + 3 * c["toss"], "2": key[0] + echo, "3": products[0] + 32, "4, 5": 5.5 * (ROUNDS[4] + ROUNDS[5]), "6 to 11": 5.5 * sum(ROUNDS[r] for r in range(6, 12)),
         "12 to 19": C.final_check(17, c, moves, response)[0] + load + C.mac_check(17, c)[0]}
check("by rounds: " + "; ".join(f"{k}: {mb(v, 1)}" for k, v in split.items()), abs(sum(split.values()) - sent) < 1)
print(f"  values opened by round: 3: {SQUARES:,}, " + ", ".join(f"{r}: {v:,.0f}" for r, v in sorted(ROUNDS.items())))
print(f"  signatures of a block {B.BLOCK / LINES[17]:.2f}, or {B.BLOCK / CENTRED[17]:.2f} with a centred row; rounds after the message {4 * LINES[17] * (1 - VOID):.2f}, or {4 * CENTRED[17] * (1 - VOID):.2f}")
print(f"  a batch of 32 yields {32 / C.ATTEMPTS['small', 17]:.1f} signatures, and the fixed part adds {mb(fixed * C.ATTEMPTS['small', 17] / 32, 1)} to each; the vectors A of a block fill {RULE[0] * N * R * 20.5 / 1e9:.1f} GB")
print(f"  a block sends {sent / modules['runs'][32][0]:.1f} times a batch of 32 at rank 64 and {sent / ring['runs'][32][0]:.1f} times one on the ring; eight sessions with fresh keys would send "
      f"{mb(sent + (ceil(B.BLOCK / 32) - 1) * fixed, 0)} at least, by seven more fixed parts and with no loss in their layouts")

print("Table 5: later signature at 2, 17 and 67 signers with one deviation (with a centred row); a block at these sizes; first signature, key generation and resharing at 17 of 25; signatures that match batches")
price = {}
plain = lambda row, t: mb(later(row, t, LAY[row], LINES[t]), 4) + " +- " + mb(later(row, t, LAY[row], LINES[t]) * SPREAD[t], 4)
centred = lambda row, t: " ({}, files {} to {})".format(*(mb(later(row, t, LAY[row], a), 4) for a in (CENTRED[t], *FILES[t]))) if row else ""
for row in (1, 0, 2, 3, 4):
    price[row] = later(row, 17, LAY[row], LINES[17])
    x, again = block(row, 17, LAY[row])
    r, on = ring if row == 0 else keys(row), ONLINE * LINES[17] * (1 - VOID)
    print(f"  row {row}: " + ", ".join(plain(row, t) + centred(row, t) for t in (2, 17, 67))
          + "; " + ", ".join(mb(block(row, t, LAY[row])[0][0]) for t in (2, 17, 67)) + f"; {mb(x[0] * again + on, 1)}, {mb(r['key'][0])}, {mb(r['old'][0])}; "
          + f"{ceil(x[0] * again / (ring['one'][0] - on))} on the ring, {ceil(x[0] * again / (modules['one'][0] - on))} at rank 64")
print(f"  rows 2 and 3 cost {100 * (price[2] / price[1] - 1):.0f}% and {100 * (price[3] / price[1] - 1):.0f}% more than row 1; the centred row saves {100 * (1 - CENTRED[17] / LINES[17]):.1f}% at 17 signers")
print("  an attempt at 17 signers in rows 0 to 4: " + ", ".join(mb(price[row] / LINES[17], 4) for row in range(5)))
print(f"  row 0 against row 1: ciphertexts {100 * (1 - 114 / 116):.1f}% shorter and {100 * (FOUR[0] / RULE[0] - 1):.1f}% more")

print("Table 6: stacks for a triple; ciphertexts, pairs, row sum, norm and an exact bound on it, ties of copies, a block at 17 signers in row 3")
for group, skip in ((21, 0), (7, 0), (6, 0), (5, 0), (5, 1), (4, 0), (4, 1)):
    lay, pairs, _ = layout(group, skip)
    total, lower, upper = B.norm(lay[0], pairs)
    M = np.zeros((lay[0], lay[0]))
    for a, b in pairs:
        M[a, b] += 1
        M[b, a] += 1
    top = np.linalg.eigvalsh(M).max()
    check(f"{group}{', last triple not squared' if skip else ''}: {lay[0]}, {lay[1]}, {total}, {top:.3f} under {-int(-upper * 1000 // 1) / 1000}, {lay[2]:,}, {mb(block(3, 17, lay)[0][0])}",
          lower <= top <= upper and len({tuple(sorted(p)) for p in pairs}) == len(pairs) and (skip or (lay[0], pairs, lay[2]) == B.layout(B.BLOCK, group, B.LINES, B.POINTS + 2 * B.LINES)))
check("control: where the last triple is well filled, the switch changes nothing", all(layout(g, True)[:2] == layout(g)[:2] for g in (21, 7, 6)))
print(f"  four triples add {mb(block(3, 17, FOUR)[0][0] - sent, 1)}")
sys.exit(0 if good else 1)
