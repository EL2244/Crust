#!/usr/bin/env python3
"""What the shapes hold: the greatest steady load, and the number of blocks of junk that overflow a window or an epoch."""
import os, re, subprocess
K = os.path.dirname(os.path.abspath(__file__))
KINDS = 'payments memo129 memo215 memo-long entries actions small memo1 wide-small memo23 mints'.split()


def window(shape, rate, junk, n, **env):   # its status is 1 if the shape overflows
    r = subprocess.run([K + '/../bin/window', K + '/shapes.txt', shape, '-', str(rate), '0', junk, str(n)], capture_output=True, text=True,
                       env={**os.environ, **env})
    if not r.stdout.endswith({0: ': fits\n', 1: ': overflow\n'}.get(r.returncode, '-')):
        raise SystemExit(f'bin/window failed: {r.returncode} {r.stdout}{r.stderr}')
    return r.stdout


def run(shape, rate, junk='none', n=0):
    o = window(shape, rate, junk, n)
    return [a for a, x, y in re.findall(r'(\w+) (\d+)/(\d+)', o) if int(x) > int(y)]


def least(f, lo, hi):   # least integer in (lo, hi] at which f is nonempty, or None
    if not f(hi):
        return None
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if f(m) else (m, hi)
    return hi


for shape, rate in (('three', 3), ('ten', 10)):
    m = least(lambda x: run(shape, x / 100), 0, 1300)
    print(f'shape {shape}: holds {(m - 1) / 100} payments per second; at {m / 100} it runs out of', *run(shape, m / 100))
    for j in KINDS:
        n = least(lambda x: run(shape, rate, j, x), 0, 412)
        print(f'  at {rate} per second, junk "{j}":', f'{n} blocks, which run out of ' + ' '.join(run(shape, rate, j, n)) if n else 'no overflow')
    print('  with no payments, one block of each kind fits:', not any(run(shape, 0, j, 1) for j in KINDS))


def counts(junk, n):
    o = window('ten', 0, junk, n, COSTS='1')
    return {a: int(x) for a, x in re.findall(r'(\w+) (\d+)/', o)}, {a: float(x) for a, x in re.findall(r'(\w+) costs ([\d.]+)', o)}


base, cost = counts('none', 0)
print('hash calls of a gadget, with its share of the list:', *[f'{k} {v:g}' for k, v in cost.items()])
block = {j: {k: (v - base[k]) / 16 for k, v in counts(j, 16)[0].items()} for j in KINDS}
calls = lambda b: sum(cost[k] * b[k] for k in cost)
print('thousands of calls to open a full block, and rows of 32 kB:', *[f'{j} {calls(b) / 1e3:.0f}, {b["rows"]:.0f};' for j, b in block.items()])
top = {k: max(b[k] for b in block.values()) for k in cost}
print(f'pools that fit a block of any of these kinds: {calls(top) / 1e3:.0f} thousand calls, '
      f'{calls(top) / calls(block["payments"]):.1f} times a full block of payments')
most = 2 ** 21 // 72   # words in a block of nothing but actions, at 64 bytes each and 32 for a group of four
for leaves, rate in ((21, 3), (22, 10)):   # the last leaf has index size // 3, and a payment records four words
    room, mean = 3 * 2 ** leaves - 1, 4 * 75 * rate
    print(f'Files with 2^{leaves} leaves: holds {room} words, or {room / (4 * 75 * 4096):.2f} payments per second; '
          f'at {rate} per second, {int((room - 4096 * mean) // (most - mean)) + 1} blocks of {most} words overflow it')
