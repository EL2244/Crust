# kept_bytes.py: bytes kept a payment by memo length (16, 24, 30-byte coins on the three ML-KEM sets: the column adds of
# lengths.py)
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/logged-design'))
from block_bytes import *

R = {
    'Q': (847, lambda n: direct(n, S['Q'])),
    'all': (847, lambda n: merged(n, S['N'], 'all')),
    '128': (847, lambda n: merged(n, S['N'], 128)),
    '16': (847, lambda n: merged(n, S['N'], 16)),
    '4': (847, lambda n: merged(n, S['N'], 4)),
}
Y = 365.25 * 86400 / 75
for k, (f, fn) in R.items():
    print(
        k,
        'bare 910,75',
        round(f + fn(910) / 910, 1),
        round(f + fn(75) / 75, 1),
        '750',
        round(f + fn(750) / 750, 1),
        'with 1730 at 910,75',
        round(f + 1730 + fn(910) / 910),
        round(f + 1730 + fn(75) / 75),
    )
    for m in (902, 918, 930, 1222, 1238, 1250, 1702, 1718, 1730):
        v = vary(f + m, fn, 910)
        print(
            '  m',
            m,
            'vary910',
            round(v),
            'hold 2,4',
            hold(f + m, fn, 2e6),
            hold(f + m, fn, 4e6),
            'year GB 910,75',
            round(v * 910 * Y / 1e9),
            round(vary(f + m, fn, 75) * 75 * Y / 1e9),
            'day GB whole 910',
            round(v * 910 * 1152 / 1e9, 3),
            'cols 910',
            round((247 + m) * 910 * 1152 / 1e9, 3),
            '10y TB',
            round(v * 910 * Y / 1e11, 2),
            round((247 + m) * 910 * Y / 1e11, 2),
            flush=True,
        )
