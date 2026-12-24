#!/usr/bin/env python3
"""bench.py DIR RECORDS [large]: sizes and one-core times from wallet proofs to validated block proofs.

DIR is set up by ../run.sh, and RECORDS holds 4,096 distinct wallet proofs, each after its item. Times are medians of three
warm runs, in processor time. With "large", also the closes over 512 batches and over 256 early merges, on copies."""
import os, re, subprocess, sys
from statistics import median
from close import *
BATCH = HERE + '/../../../shared/wallet-proof/batch/bin/prove'
os.environ['OMP_NUM_THREADS'] = '1'
records = open(sys.argv[2], 'rb').read()
os.chdir(sys.argv[1])
P = Provers()
rec = int.from_bytes(open('prog', 'rb').read()[12:16], 'little')
RUNS = 3


def batch(kind, first, n, runs=1):
    """(items | proof, median ms, ms a slot)"""
    f = P.tmp + 'r'
    open(f, 'wb').write(records[rec * first:rec * (first + n)])
    r = subprocess.run([BATCH, kind + '.kf', f, f + 'o', str(runs)], capture_output=True, text=True, check=True)
    out = open(f + 'o', 'rb').read()
    os.remove(f), os.remove(f + 'o')
    return out, 1e3 * float(re.search(r'median ([\d.]+) s', r.stderr)[1]), float(re.search(r'([\d.]+) ms a slot', r.stderr)[1])


def items(first, n):
    return b''.join(records[rec * i:rec * i + 32] for i in range(first, first + n))


def timed(f, runs=RUNS):
    """medians of the provers' times over runs after one to warm up, and the last result"""
    t = []
    for _ in range(runs + 1):
        P.ms = {}
        x = f()
        t.append(P.ms)
    t = t[1:] or t
    return x, median(sum(a.values()) for a in t), {k: median(a[k] for a in t) for k in t[0]}


def closing(name, parts, it, runs=RUNS):
    b, ms, by = timed(lambda: close(P, parts, it), runs)
    v = [P.validate(it, b) for _ in range(7)]
    assert all(x[0] for x in v) and not P.validate(it[32:], b)[0]
    print(f'close over {name}: {ms / 1e3:.2f} s (' + ', '.join(f'{k} {x / 1e3:.2f}' for k, x in by.items())
          + f'); block proof {len(b)} bytes for {len(it) // 32} items, checked in {median(x[1] for x in v):.1f} ms', flush=True)
    closing.check = median(x[1] for x in v)
    return ms


def apply(n):
    """ms for the block's rules and items, from the transactions in DIR/all.txs"""
    txs = open('all.txs', 'rb').read()
    open(P.tmp + 't', 'wb').write(txs[:len(txs) // 4096 * n])
    a = ['bin/cell', 'apply', '1', '4096', open('fd').read().strip(), 'mints.4096', P.tmp + 't', P.tmp + 'i']
    t = [float(re.search(r'([\d.]+) ms', subprocess.run(a, capture_output=True, text=True, check=True).stdout)[1]) for _ in range(7)]
    assert open(P.tmp + 'i', 'rb').read() == items(0, n)
    os.remove(P.tmp + 't'), os.remove(P.tmp + 'i')
    return median(t)


print(f'wallet proof {rec - 32} bytes')
open(P.tmp + 'r', 'wb').write(records[:rec * 512])
r = subprocess.run([BATCH, 'large.kf', P.tmp + 'r'], capture_output=True, text=True, check=True)
among = float(re.search(r'([\d.]+) in groups', r.stderr)[1])
r = subprocess.run(['bin/check', 'prog', '-t', P.tmp + 'r', '3'], capture_output=True, text=True, check=True)
alone = float(re.search(r'([\d.]+) ms', r.stdout + r.stderr)[1])
print(f'checking a wallet proof: {among:.2f} ms among others, {alone:.2f} ms alone')
small, large = [batch('small', 128 * i, 128, RUNS) for i in range(4)], [batch('large', 1024 * i, 1024, RUNS) for i in range(4)]
S, L = median(x[2] for x in small), median(x[2] for x in large)
for n, x, t in ((128, small, S), (1024, large, L)):
    print(f'batch of {n}: {len(x[0][0])} bytes with its list; {t:.2f} ms a slot with that check, {t - among:.2f} ms without')
small, large = [x[0] for x in small], [x[0] for x in large]
m, ms, _ = timed(lambda: merge16(P, large))
print(f'merge of 16: {ms / 1e3:.2f} s, {len(m[0])} bytes')
P.stop('merge16')
per = {}
for n, kind, bs, slots, t in ((1, 'small', small[:1], 128, S), (75, 'small', small[:1], 128, S), (512, 'small', small, 128, S),
                              (2048, 'large', large[:2], 1024, L), (4096, 'large', large, 1024, L)):
    c = closing(f'{len(bs)} batch(es) of {slots}', [(kind, bs)], items(0, n))
    per[n] = (c + t * slots * len(bs)) / n
    if n >= 512:
        print(f'validating a block of {n} payments: {apply(n) + closing.check:.1f} ms')
closing('16 batches of 1024 (copies)', [('large', large * 4)], items(0, 4096) * 4)
closing('two parts', [('small', small), ('large', large[1:])], items(0, 512) + items(1024, 3072))
for n, x in per.items():
    print(f'block of {n} payments: {x:.1f} ms a payment, {x + alone:.1f} ms with a second check on arrival')
if sys.argv[3:]:
    P.stop()
    closing('512 batches of 1024 (copies)', [('large', large * 128)], items(0, 4096) * 128, 1)
    P.stop()
    last, ms, _ = timed(lambda: P.prove('merge256', [m[0]]), 1)
    print(f'merge of 256: {ms / 1e3:.2f} s, {len(last)} bytes')
    P.stop()
    c = closing('256 merges made in advance (copies)', [('merged', [m] * 256, last)], m[1] * 256, 1)
    print(f'with the last merge: {(c + ms) / 1e3:.1f} s')
P.stop()
print('sizes of the steps, without their statements: ' + ', '.join(
    f'{n} {int.from_bytes(open(n + ".check", "rb").read()[64:68], "little") - 16 * s}' for n, s in (
        (n, {'c': 2 + 4 * k, 'p': 2 + 4 * k, 't': 6, 'j': 6, 'u': 2 + 4 * k, 'l': 2 + 6 * k, 'm': 2 * k, 'b': 4}[TREE[n][0]])
        for n, k in ((n, 1 << P.g[n]) for n in TREE))))
print('one core of', processor())
