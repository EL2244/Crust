#!/usr/bin/env python3
"""table.py [--write]: the two tables of calls with pauses in README.md, from results/*/pauses.csv.  Fails if README.md has others."""
import csv, os, re, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
IFMA = 'small small-unfenced small-no-routines small-ifma128 small-ifma256 small-ifma512 small-ifma512-loops small-avx2 small-mulx small-mulx-routines aws-lc'
HOSTS = (('Ice Lake, Xeon 8375C, 3.5 GHz', 'ice-lake-8375c', IFMA.replace('small-unfenced ', '').replace('small-ifma256 ', '')),
         ('Cascade Lake, 8259CL, 3.1 GHz', 'cascade-lake', 'small small-no-routines small-avx2 small-avx2-routines aws-lc'),
         ('Sapphire Rapids, 8488C, 3.2 GHz', 'sapphire-rapids', IFMA), ('Emerald Rapids, 8559C, 3.2 GHz', 'emerald-rapids', IFMA),
         ('Granite Rapids, 6975P-C, 3.9 GHz', 'granite-rapids-counted', IFMA))
fences = ['| | other thread | P-384: small | programs | P-521: small | programs |', '|---|---|---|---|---|---|']
out = ['| | build | P-384 [k]G | P-384 ECDH | P-521 [k]G | P-521 ECDH |', '|---|---|---|---|---|---|']
for name, folder, builds in HOSTS:
    path = f'results/{folder}/pauses.csv'
    rows = list(csv.DictReader(l for l in open(path) if l[0] != '#'))
    take = lambda *scenarios: {(r['library'], r['curve'], r['op'], r['pause_us']): float(r['kcycles']) for r in rows if r['scenario'] in scenarios}
    v = take('warm', 'scalar')
    for other, w in (('idle', v), ('AWS-LC', take('busy-ecdh')), ('bash', take('busy-shell'))) if builds == IFMA else ():
        cells = (' / '.join(f'{w[a, c, "ecdh", t] / w[b, c, "ecdh", t]:.2f}' for t in ('0', '3000'))
                 for c in ('P-384', 'P-521') for a, b in (('small-unfenced', 'small'), ('small-ifma256', 'small-no-routines')))
        fences.append(f'| {name.split(",")[0] if w is v else ""} | {other} | ' + ' | '.join(cells) + ' |')
    for i, b in enumerate(builds.split()):
        cells = (' / '.join(f'{v[b, c, o, t]:,.0f}' for t in ('0', '500', '3000')) for c in ('P-384', 'P-521') for o in ('mul_base', 'ecdh'))
        out.append(f'| {"" if i else f"[{name}]({path})"} | {b} | ' + ' | '.join(cells) + ' |')
old = new = open('README.md').read()
for mark, lines in (('pauses', out), ('fences', fences)):
    new, n = re.subn(f'(?s)(<!-- {mark} -->\n).*?(<!-- /{mark} -->)', lambda m: m[1] + '\n'.join(lines) + '\n' + m[2], new)
    assert n == 1, mark
if '--write' in sys.argv:
    open('README.md', 'w').write(new)
elif new != old:
    sys.exit('README.md differs from the results')
