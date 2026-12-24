#!/usr/bin/env python3
"""Traffic and memory of the coordinator of Moulin on a quorum among 128 parties, and the rate of wraps in key generation.

Run: python3 quorum-sizes.py

The lengths of all messages and replies of a batch come from the forms of rounds in machine/quorum-65/moulin/ref/moulin.py
and machine/quorum-87/moulin/ref/moulin.py. One step on the coordinator's link carries the replies to a round and the messages
of the next. Memory counts the bytes written in the large arrays of moulin/caller. During a round (coord_rounds.h) these are
messages, opened texts, values and returned vectors at 8 bytes a value, replies, the private parts of replies that are kept up
to the commit point, and two copies from the round before: the replies in the buffers of the links (coord_tool.c) and the
symbols held for claims (coord_judge.h). After a round they are the replies, the kept parts and the new copies.
All holders take part, with no helpers."""
import importlib, subprocess, sys
from math import erfc, sqrt
from multiprocessing import Pool
from pathlib import Path

MACHINE = Path(__file__).resolve().parents[3] / 'machine'
COMMIT = 17  # kept parts are freed after this round
DEGREES = (1, 2, 4, 8, 16, 32, 42, 62, 63)  # values of f


def batch(case):
    """The largest step on the link, and the largest memory up to the commit point and after it, in bytes."""
    f, m, kappa = case
    T = R.Task(2, 32, kappa, m, range(m), (5, f + 1, f, 128, f + 1), None, bytes(64), bytes(32), [0] * ROWS_T)
    B = lambda n: R.lenP(n[0]) + 3 * n[1]
    E = lambda e: 2 + sum(9 + B(n) for n in e.values() if n != (0, 0))
    step = down = kept = held = 0
    memory = [0, 0]
    for r in range(2, 21):
        F = T.form(r)
        g, fields = len(F.G), [getattr(F, k).get(i, (0, 0)) for k in ('sum', 'entry', 'tell', 'give') for i in F.G]
        up = sum(map(B, fields)) + sum(R.ET * len(F.tags_to(i)) + (192 * (T.Kc * (i in T.D) + m - 1) if r == 2 else R.VT * g + 64 * F.seeds.get(i, 0)) for i in F.G)
        w = F.word
        common = 8 + B(F.nsum()) + E(F.shown()) + 1 + (0 if w[0] == 0 else 64 if w[0] == 1 else 4 + (3 * w[1] if w[0] == 2 else R.lenP(w[1])))
        tail = g * (R.VT * (r > 2) + 64 * g)
        private = tail + sum(4 + E(F.syms(j)) + 16 + R.lenP(F.gS.get(j, 0)) + B(F.gW.get(j, (0, 0))) + 2 + (1 + R.ET) * len(F.tags_from(j)) for j in F.G)
        step, before, down = max(step, down + up), down + held, g * common + private
        given = sum(F.gS.get(j, 0) + sum(F.gW.get(j, (0, 0))) for j in F.G)
        held = tail + sum(E(F.syms(j)) + (1 + R.ET) * len(F.tags_from(j)) for j in F.G) if r in (3, 11) or r >= COMMIT else 0
        kept += private * (r < COMMIT)
        during = up * (1 + (r > 2)) + 8 * sum(map(sum, fields)) + 8 * given + down + before
        now = max(during, 2 * down + held) + kept * (r <= COMMIT)
        memory[r > COMMIT] = max(memory[r > COMMIT], now)
    return max(step, down), memory[0], memory[1]


def one(name):
    global R, ROWS_T
    sys.path.insert(0, str(MACHINE / ('quorum-' + name) / 'moulin' / 'ref'))
    R, ROWS_T = importlib.import_module('moulin'), {'65': 1536, '87': 2048}[name]
    most = lambda f, m: max(1, min(64, (m + 1) // 2 - f))  # the packing that coord picks
    picked = sorted({(f, m, most(f, m)) for f in DEGREES for m in (2 * f + 2, 128)})
    flat = [(f, 128, 1) for f in DEGREES]
    with Pool(4) as pool:
        size = dict(zip(picked + flat, pool.map(batch, picked + flat)))
    top = lambda cases, k: '%.2f GB at f = %d, m = %d, kappa = %d' % ((max(size[c][k] for c in cases) / 1e9,) + max(cases, key=lambda c: size[c][k]))
    print('ML-DSA-' + name)
    print('  largest step on the link, packing as picked:', top(picked, 0))
    print('  largest step on the link, kappa = 1:', top(flat, 0))
    print('  memory up to the commit point, kappa = 1:', top(flat, 1))
    print('  memory after the commit point:', top(flat, 2))
    # A wide mask is Chain(9; 9437184) on draws of variance 174.24 (SPEC.md, sections 1 and 5). A wrap needs a sum of N masks near P/2.
    a = [1, 6]
    while len(a) < 9:
        a.append(7 * a[-1] - a[-2])
    width, masks = sqrt(174.24 * (sum(x * x for x in a) + 9437184 ** 2)), {'65': 2902, '87': 3926}[name]
    for n in (25, 64, 128):
        z = R.P / 2 / (width * sqrt(n))
        print('  wrap in the conversion of the key, N = %d: %d sums, %.2f deviations, chance %.1e under a normal law' % (n, masks, z, masks * erfc(z / sqrt(2))))


if len(sys.argv) > 1:
    one(sys.argv[1])
else:
    for name in ('65', '87'):
        sys.stdout.flush()
        subprocess.run([sys.executable, __file__, name], check=True)
