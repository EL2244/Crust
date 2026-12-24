# entries.py P OUTDIR < states.txt: writes one input file of descent.cpp for every entry of the list, numbered from 1.
# An entry with a coefficient whose denominator is divisible by P is left out and named on stderr.
import os, sys
P = int(sys.argv[1]); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
n = 0
for line in sys.stdin:
    if not line.startswith('STATE '): continue
    n += 1
    weights = line.split(' w=')[1].split(':')[0].strip().split(',')
    try:
        rows = []
        for seg in line.strip().split('|')[1:]:
            row = []
            for term in seg.split('=')[1].split():
                c, m = term.split('*'); num, _, den = c.partition('/')
                c = int(num) * pow(int(den or 1), -1, P) % P
                if c: row.append('%d*%s' % (c, m))
            rows.append(' '.join(row))
    except ValueError:
        print('left out:', line.split(' w=')[0], file=sys.stderr); continue
    with open('%s/%03d.txt' % (out, n), 'w') as f: f.write(' '.join(weights) + '\n' + '\n'.join(rows) + '\n')
