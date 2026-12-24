# Saving of pin and fold over the polynomial test, with and without the fold, across budgets.
# usage: budget_sweep.py [nu Bw]; each mode prints (bytes, tree height, queries, last grinding, k)
import sys
from multiprocessing import Pool
from sizes import opt


def job(j):
    w, B = j
    o = {m: opt(m, w, B, 128, 256, top=2)[1] for m in ('rt', 'rf', 'dp')}
    return (
        w,
        B,
        {m: (v['tot'], v['h'], v['q'], v['gq'], v['k']) for m, v in o.items()},
        'save',
        o['rt']['tot'] - o['dp']['tot'],
        round(100 * (1 - o['dp']['tot'] / o['rt']['tot']), 1),
        'pin',
        o['rf']['tot'] - o['dp']['tot'],
        round(100 * (1 - o['dp']['tot'] / o['rf']['tot']), 1),
    )


if __name__ == "__main__":
    J = (
        [(int(sys.argv[1]), float(sys.argv[2]))]
        if len(sys.argv) > 2
        else [
            (w, B) for w in (17, 19, 20, 21) for B in (28.0, 29.0, 30.0, 30.5, 31.0, 31.5, 32.0, 32.5, 33.0, 34.0, 35.0)
        ]
    )
    for r in Pool().imap(job, J):
        print(*r, flush=True)
