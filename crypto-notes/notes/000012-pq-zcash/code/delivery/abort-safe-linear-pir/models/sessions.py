# Figures derived from the sessions with circular keys in box/bytes.out: row lengths, digits in an answer, error terms,
# the cost of sending r' and the challenges in full, the saving from the late share, and break-even counts of reads.
import os, re
from math import ceil, log2
text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../box/bytes.out')).read()
sym = log2(61441) / 8
num = lambda pat, s: [float(x) if '.' in x else int(x) for x in re.search(pat, s).groups()]
total = {}
for part in text.split('# ')[1:]:
    title, *lines = part.strip().split('\n')
    if 'NCK' in title or title.startswith(('keywords', 'records')): continue
    print(title)
    for i, x in enumerate(lines):
        y = ' '.join(lines[i:i + 2]); full = late = nu = None
        if x.startswith('table'):      # rows a, columns b
            a, b = num(r'a (\d+) b (\d+)', x); Q, J, c, t = num(r'Q (\d+) J (\d+) k \d+ K \d+ c (\d+).* sum (\d+)', y); row = b
            if J: full, late, nu = 2 * J * a + 2 * c - 64, 2 * Q * b, num(r'any ([\d.]+)', y)[0]
        elif x.startswith('ANY'):
            a, b, Q, J, nu = num(r'a (\d+) b (\d+).* Q (\d+) J (\d+).* any ([\d.]+)', x); t = num(r'total (\d+)', y)[0]; row = b; late = 2 * Q * b
        elif x.startswith('SELF'):     # r'_j = u_j (x) u'_j with lengths v and a / v; a sample is two points and a weight for each block of 4,096 symbols
            a, b, Q, J, c, pi2, t = num(r'rows (\d+) cols (\d+).* Q (\d+) J (\d+) k \d+ c (\d+).* pi2 (\d+).* total (\d+)', y); row = b - 224
            v, m = pi2 // (2 * J * c), ceil(b / 4096); full = 2 * J * (v + a // v) + c * (4 + 2 * m) - 96
            nu = -c * log2(1 - (1 - min(b, 4096) / 16384) * (1 - v / 8 / 2 ** ceil(log2(v))) + 1 / 61441)
        elif x.startswith('SUMS'):
            a, b, Q, J, t = num(r'rows (\d+) cols (\d+).* Q (\d+) needs \d+ J (\d+).* total (\d+)', y); row = b - 240 * (J > 0)
        else: continue
        total[title] = t
        print('  bytes %d, row %.1f kB, digits 2^%.1f' % (t, row * sym / 1e3, log2(Q * b))
              + (', nu 2^-%.1f' % nu if nu else '') + (', in full +%.1f kB = %d' % (full / 1e3, t + full) if full else '')
              + (', late share saves %.1f%%' % (100 * late / (t + late)) if late else ''))
# verifiable ReinsPIRe, its Table 4: 274 MB of setup, then 0.29 MB a read
for k in ('two levels, any root, CIRCULAR', 'self-checking rows, true root, CIRCULAR'):
    print('break-even reads, %s: %.0f' % (k, 274e6 / (total[k] - 0.29e6)))
