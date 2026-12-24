#!/usr/bin/env python3
# table.py costs.out times.out : the page's table. The time of a block adds its batches (full ones, then the rest), from
# the times.out of shared/wallet-proof/batch, to its block proof. A batch fills the next power of two of slots.
import re, sys
text = open(sys.argv[1]).read()
part = lambda name: text.split('== ' + name)[1].split('\n== ')[0]
line = r'(\d+) bytes, (\d+) ms .* ([\d.]+) GB\n  check: accepted, ([\d.]+) ms .*portable: accepted, ([\d.]+) ms'
timed = {int(n.replace(',', '')): float(s) for n, s in re.findall(r'prover, ([\d,]+) .*\nmedian ([\d.]+) s', open(sys.argv[2]).read())}
batch = lambda n: timed.get(n) or timed[1 << (n - 1).bit_length()]
batches = lambda n: n // 1024 * batch(1024) + (batch(n % 1024) if n % 1024 else 0)
total = {}
print('payments, kB, block proof s, ms a payment with batches, GB, check ms, portable ms')
for n, size, ms, gb, check, portable in re.findall(r'(\d+) payments\n.*?: ' + line, part('sizes')):
    n = int(n)
    total[n] = batches(n) + int(ms) / 1000
    print(f'{n}, {int(size) / 1000:.1f}, {int(ms) / 1000:.2f}, {1000 * total[n] / n:.1f}, {gb}, {check}, {portable}')
print(f'50,000 payments a second: {50000 * total[49152] / 49152:.0f} core-seconds a second')
unit = total[6144]
print(f'remakes, as shares of the {unit:.1f} s for 6,144 payments')
for name, body in re.findall(r'\n(\d[^\n]*)\n((?:  batch.*\n)*format.*)', part('remake')):
    new = body.count('batch:')
    s = (batch(75) if new == 1 else new * batch(1024)) + int(re.search(r'bytes, (\d+) ms', body)[1]) / 1000
    print(f'{name}: {s:.1f} s, {s / unit:.2f}')
