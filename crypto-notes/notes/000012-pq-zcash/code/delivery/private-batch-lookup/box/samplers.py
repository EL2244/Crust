# reads the output of ./samplers and compares its cumulative tables with 400-bit values
import sys
from mpmath import mp, mpf, exp, log

mp.prec = 400
for l in sys.stdin:
    if l[0] != 'T':
        print(l, end='')
        continue
    _, h, i, x = l.split()
    h = int(h)
    i = int(i)
    d = 128 if h else 1311
    w = lambda j: exp(-mpf(j * j) / d) * (1 if h or j == 0 else 2)
    print(
        'table',
        h,
        i,
        'lg error',
        int(
            log(
                abs(sum(w(j) for j in range(i + 1)) / sum(w(j) for j in range(900)) - mpf(int(x, 16)) / 2**224)
                + mpf(2) ** -300,
                2,
            )
        ),
    )
