#!/usr/bin/env python3
"""large.py DIR BATCHES JOBS: one block of BATCHES * 1,024 distinct payments, from wallets to validator.

DIR is set up by ../run.sh. JOBS provers run side by side, each on one core; a twentieth of the payments are cut at the
close. The batches stay in DIR/large, so that a run can be resumed. Times are processor times, added up."""
import os, re, subprocess, sys
from multiprocessing import Pool
from close import *
os.environ['OMP_NUM_THREADS'] = os.environ['RAYON_NUM_THREADS'] = '1'
W, n, jobs = os.path.realpath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
MAKE, BATCH = HERE + '/../cell/proofs.sh', HERE + '/../../../shared/wallet-proof/batch/bin/prove'
os.makedirs(W + '/large', exist_ok=True)
os.chdir(W)


def batch(i):
    f = f'{W}/large/{i}'
    if not os.path.exists(f + '.ms'):
        subprocess.run(['sh', MAKE, 'make', W, str(1024 * n), str(1024 * i), '1024', f], check=True, capture_output=True)
        r = subprocess.run([BATCH, 'large.kf', f + '.rec', f + '.batch', '2'], capture_output=True, text=True, check=True)
        assert 'admitted 1024,' in r.stdout
        open(f + '.ms', 'w').write(re.search(r'([\d.]+) ms a slot', r.stderr)[1])
        for x in ('.rec', '.items'):
            os.remove(f + x)
    return 1024 * float(open(f + '.ms').read())


def merges(part):
    P, out = Provers(), []
    for i in part:
        P.ms = {}
        out.append((merge16(P, [open(f'large/{j}.batch', 'rb').read() for j in range(16 * i, min(n, 16 * i + 16))]), P.ms['merge16']))
    P.stop()
    return out


t_batch = batch(0)
with Pool(jobs) as pool:
    t_batch += sum(pool.imap_unordered(batch, range(1, n)))
    m = -(-n // 16)
    done = [x for part in pool.map(merges, [range(i, m, jobs) for i in range(jobs)]) for x in part]
t_merge = sum(x[1] for x in done)
size = os.path.getsize('large/0.txs') // 1024
with open('large/txs', 'wb') as o:
    for i in range(n):
        t = open(f'large/{i}.txs', 'rb').read()
        o.write(b''.join(t[size * j:size * (j + 1)] for j in range(1024) if (1024 * i + j) % 20 != 7))
r = subprocess.run(['bin/cell', 'apply', '1', str(1024 * n), open('fd').read().strip(), f'mints.{1024 * n}', 'large/txs', 'large/items'], capture_output=True, text=True, check=True)
t_apply = float(re.search(r'([\d.]+) ms', r.stdout + r.stderr)[1])
items = open('large/items', 'rb').read()
P = Provers(keep=False)
block = close(P, [('merged', [x[0] for x in done])], items)
t_close, k = sum(P.ms.values()), len(items) // 32
v = [P.validate(items, block) for _ in range(5)]
assert all(x[0] for x in v) and not P.validate(items[32:], block)[0]
P.stop()
t_check = sorted(x[1] for x in v)[2]
total = t_batch + t_merge + t_close
print(f'{1024 * n} distinct payments in {n} batches and {m} merges, {k} of them in the block; {jobs} provers side by side')
print(f'batches {t_batch / 1e3:.0f} s, merges {t_merge / 1e3:.0f} s, close {t_close / 1e3:.1f} s ('
      + ', '.join(f'{a} {x / 1e3:.1f}' for a, x in P.ms.items()) + f'): {total / 1e3:.0f} s, {total / k:.2f} ms a payment in the block')
print(f'block proof {len(block)} bytes; applying the block {t_apply / 1e3:.2f} s, checking its proof {t_check:.0f} ms: '
      f'{(t_apply + t_check) * 1e3 / k:.1f} us a payment')
print('cores of', processor())
