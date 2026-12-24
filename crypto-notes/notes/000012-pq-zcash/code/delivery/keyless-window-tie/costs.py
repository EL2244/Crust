#!/usr/bin/env python3
"""The page's costs, summed from times/*.out, and an estimate for a shape that holds any window."""
import os, re
K = os.path.dirname(os.path.abspath(__file__))
text = lambda n: open(f'{K}/{n}').read()


def run(n):
    t = text(f'times/{n}.out')
    part = {a: float(x) for a, x in re.findall(r'^([\w ,]+): ([\d.]+) processor seconds', t, re.M)}
    part.update({a: float(x) for a, x in re.findall(r'^(link \w+ \d): \d+ bytes, ([\d.]+) processor', t, re.M)})
    u = re.search(r'inputs: ([\d.]+) user, ([\d.]+) system', t)
    part['tables'] = float(u[1]) + float(u[2]) if u else 0
    part['calls'] = {a: int(x) for a, x in re.findall(r'^(\w+): \d+ runs, (\d+) hash calls', t, re.M)}
    part['all'] = part['total'] + part['tables']
    part['elapsed'] = float(re.search(r'total: .*, ([\d.]+) elapsed', t)[1])
    part['bytes'] = int(re.search(r'tie of (\d+) bytes', t)[1])
    part['check'] = sum(map(float, re.findall(r'[\d.]+', re.search(r'milliseconds:(.*)', t)[1])))
    part['cores'] = int(re.search(r'(\d+) threads', t)[1])
    return part


R = {n: run(n) for n in ('three', 'ten', 'epoch-three', 'epoch-ten')}
for n, p in R.items():
    print(f'{n}: {p["all"]:.0f} processor seconds, {p["elapsed"]:.0f} s on {p["cores"]} cores, {p["bytes"] / 1e3:.1f} kB, checked in {p["check"]:.0f} ms')
for n in ('three', 'ten'):
    p = R[n]
    s = lambda *k: sum(p.get(x, 0) for x in k)
    links, hashes = s('hints and links'), s('B0', 'B1', 'O', 'X', 'TW', 'TN')
    print(f'{n}: hints and links {links:.0f}, hash side {hashes:.0f} for {sum(p["calls"].values()) / 1e6:.1f} million calls '
          f'({hashes / sum(p["calls"].values()) * 1e6:.1f} us each), tables and inputs {p["tables"]:.0f}, upper levels {p["total"] - links - hashes:.0f}; '
          f'a range every 8 blocks keeps {p["all"] / 600:.2f} cores busy')
cap, p = text('hash/capacity.out'), R['ten']
pool = 512e3 * float(re.search(r'these kinds: (\d+) thousand', cap)[1])
rows = 512 * max(int(x) for x in re.findall(r' \d+, (\d+);', cap))
call = (p['B0'] + p['B1']) / (p['calls']['B0'] + p['calls']['B1'])
bodies = p['X'] + p['link bodies 0'] + p['link bodies 1']
# Words grows to 2^15 rows of 8,192 bytes: a link like one of Bodies, and eight times TW
rest = p['all'] - p['B0'] - p['B1'] - p['O'] - bodies + p['link bodies 0'] - p['link words 0'] + 7 * p['TW']
est = pool * call + rows / 2 ** 15 * bodies + rest
print(f'a shape for any window: {pool / 1e6:.0f} million calls in pools, {rows} rows of Bodies, about {est:.0f} processor seconds, '
      f'{est / p["all"]:.1f} times the shape for ten; a range every 8 blocks keeps {est / 600:.1f} cores busy')
# a send joins the range at the tip with 1 to 8 closed windows, of which it reads only Words
rel = text('release.out')
size = lambda n, k: int(re.search(n + r': rank 128.*statement (\d+) bytes', rel)[1]) - 32 * k
final, j4, j8 = size('final', 1), size('J4', 4), size('J8', 8)
only = int(re.findall(r'tie of (\d+) bytes', text('times/ten.out'))[1]) - final
send = sum((j4 if c < 4 else j8 if c < 8 else j8 + final) + p['bytes'] - final + c * only for c in range(1, 9)) / 8
print(f'final proof {final} bytes, joins of four and eight {j4} and {j8}; a wallet that reads only Words adds {only}; '
      f'a send takes {send:.0f} on average, or {(send - p["bytes"]) / 4.5:.0f} for each closed window')
