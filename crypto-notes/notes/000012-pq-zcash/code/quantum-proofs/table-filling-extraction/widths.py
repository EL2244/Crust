"""The tables and figures of the opening and of Section F."""

from dataclasses import replace
from math import ceil, log2
from multiprocessing import Pool
from bound import (
    DIGEST_SHARE,
    Case,
    advantage,
    clock,
    digest_game,
    log_time,
    oracle_width,
    retry_loop,
    search,
    theorem1,
)

BASE = Case()
LENGTHS = (14, 16, 18)
BOUNDS = ('cubic', 'root')
SCAN = 2.0**-10


def node(x):
    return search(x)['node']


def triple(f, x):
    return ' / '.join(str(f(replace(x, log_len=n))) for n in LENGTHS)


def opening(bound):
    rows = []
    for a in (60, 64, 128):
        x = replace(BASE, attacker=a, bound=bound)
        found = [search(replace(x, log_len=n)) for n in LENGTHS]
        rows.append(
            f"2^{a} queries, {bound}: node {' / '.join(str(v['node']) for v in found)}, "
            f"digest {max(v['digest'] for v in found)}, log e {log2(x.e):.1f}, log (e 2^-g) {log2(x.e) - x.g:.1f}, "
            f"log time of the longest game {' / '.join('%.1f' % log_time(x, sum(v['K']) * v['one']) for v in found)}, "
            f"log steps {' / '.join('%.1f' % log2(sum(v['K']) * v['one']) for v in found)}"
        )
    return rows


def example(bound):
    x = replace(BASE, bound=bound)
    v = search(x)
    tL, s = log_time(x, v['one']), v['node']
    last = log_time(x, sum(v['K']) * v['one'])
    extractor = log_time(x, v['X'] * v['one'])
    success = log2(x.extract * x.b)
    first, second = digest_game(x, v['L'])
    unruh = 3 * log_time(x, first + second) + log2(1251 * x.r / (DIGEST_SHARE * x.b))
    return [
        f"{bound}: node {s} ({v['width']:.2f}), chi {v['chi']}, zeta {ceil(1000 * v['zetas'][0]) / 1000} (rounded up), 4L^2/Phi {v['lam']}, A {v['A']}, (J, log n) {v['shape'][0]}",
        f"  log T {log2(x.T):.2f}, log q {log2(x.q):.2f}, log Phi {log2(clock(x)[0]):.2f}, log t_L {tL:.2f}, log X {log2(v['X']):.2f}, log passes in the stages of the longest game {log2(v['K'][0]):.2f}, {log2(v['K'][1]):.2f}",
        f"  (1+chi) E_0 {(1 + v['chi']) * v['energy']:.4f}, term in e {v['lucky']:.4f}, left for the tree hash {v['room']:.4f}",
        f"  games {v['games']}, the longest takes 2^{last:.2f} and has cl = 2^{log2(advantage(x, *(n * v['one'] for n in v['K']), s)):.2f}",
        f"  the digest's game: log time of its stages {log_time(x, first):.2f}, {log_time(x, second):.2f}; "
        f"digest {v['digest']}, or {unruh:.1f} by 1251 tau^3 at the total time",
        f"  using the witness: time 2^{extractor:.1f}, success 2^{success:.1f}, "
        f"collision from {int(3 * extractor + 1 - success) + 1} bits, preimage from {int(2 * extractor + 2 - success) + 1} bits",
    ]


def changed(**change):
    """The base case with a change. Unless it sets the steps, the further calls that it asks of an honest proof are added to them."""
    further = replace(BASE, **{'steps': 64, **change}).calls - BASE.calls
    return replace(BASE, **{'steps': log2(2**BASE.steps + max(further, 0)), **change})


VARIATIONS = [
    ('none', {}),
    *[(f'extraction probability {p}', dict(extract=p)) for p in (0.1, 0.2, 0.5)],
    *[(f'c = {c}', dict(c=c)) for c in (1, 2, 8, 512)],
    ('2^35 honest proofs', dict(proofs=35)),
    ('2^24 steps per honest proof', dict(steps=24)),
    ('g = 18', dict(g=18)),
    ('b = 2^-10', dict(b=2.0**-10)),
    ('b = 2^-20', dict(b=2.0**-20)),
    *[(f'r = {r}', dict(r=r)) for r in (1, 3, 6, 16)],
    ('t = 150', dict(t=150)),
    ('t = 150 at 2^128 queries', dict(t=150, attacker=128)),
    ('a tree in both rounds', dict(trees=2)),
    ('length 2^20', dict(log_len=20)),
    ('length 2^24', dict(log_len=24)),
    ('length 2^24, steps in proportion to the length', dict(log_len=24, steps=BASE.steps + 8)),
    ('no quantum RAM, 2^-10 units per entry', dict(scan=SCAN)),
    ('no quantum RAM, one unit per entry', dict(scan=1.0)),
]


def variation(item):
    name, change = item
    x = changed(**change)
    found = [search(replace(x, bound=b)) for b in BOUNDS]
    return (
        f"{name}: node {found[0]['node']}, {found[1]['node']}; digest {found[0]['digest']}, {found[1]['digest']}; "
        f"log steps {x.steps:.1f}, log T {log2(x.T):.2f}, log q {log2(x.q):.2f}, log e {log2(x.e):.1f}, "
        f"log time {log_time(x, sum(found[0]['K']) * found[0]['one']):.1f}, {log_time(x, sum(found[1]['K']) * found[1]['one']):.1f}"
    )


def comparison(item):
    bound, b = item
    x = replace(BASE, bound=bound, b=b)
    one = lambda y: theorem1(y)['node']
    return (
        f"{bound}, b = 2^{log2(b):.2f}: retry loop {triple(retry_loop, x)}; Theorem 2 fixed {triple(node, replace(x, fixed=True))}; "
        f"Theorem 2 keyed {triple(node, x)}; Theorem 1 fixed {triple(one, replace(x, fixed=True))}; Theorem 1 keyed {triple(one, x)}; "
        f"digest fixed {search(replace(x, fixed=True))['digest']}, keyed {search(x)['digest']}"
    )


def idle(bound):
    """The least success probability that the widths for 2^60 queries exclude, for an attacker that does no work."""
    x = replace(BASE, bound=bound)
    v = search(x)
    z = 1.0
    while True:
        w = search(replace(x, attacker=None, b=2.0 ** -(z + 0.1)), e=x.e, digest=v['digest'])
        if w is None or w['node'] > v['node']:
            return f'{bound}: 2^-{z:.1f}'
        z += 0.1


if __name__ == '__main__':
    with Pool(2) as pool:
        print('Widths in the keyed form, for lengths 2^14 / 2^16 / 2^18')
        for rows in pool.map(opening, BOUNDS):
            print(*rows, sep='\n')
        print('\nWorked example, 2^60 queries and length 2^16')
        for rows in pool.map(example, BOUNDS):
            print(*rows, sep='\n')
        t = theorem1(BASE)
        print(f"Theorem 1: J {t['J']}, log K {log2(t['K']):.2f}, term in e {t['lucky']:.3f}")
        print('\nVariations (cubic, square-root)')
        print(*pool.map(variation, VARIATIONS), sep='\n')
        print('\nComparison at 2^60 queries')
        print(*pool.map(comparison, [(bd, b) for bd in BOUNDS for b in (0.45, 2.0**-20)]), sep='\n')
        print('\nIdle attacker')
        print(*pool.map(idle, BOUNDS), sep='\n')
    print('\nCalls of one honest proof, against the steps charged to it')
    for n in (*LENGTHS, 20, 24):
        try:
            fits = f'2^{log2(replace(BASE, log_len=n).calls):.1f} calls fit in'
        except ValueError:
            fits = f'2^{log2(changed(log_len=n).calls):.1f} calls exceed'
        print(f'length 2^{n}: {fits} 2^{BASE.steps:.1f} steps')
    print('\nThe tree hash as a random oracle')
    for b in (0.45, 2.0**-20):
        for a in (60, 64, 128):
            x = replace(BASE, b=b, attacker=a)
            print(f'b = 2^{log2(b):.2f}, 2^{a} queries: {oracle_width(x, b * (1 - x.extract))} bits')
    print('\nOne opening at length 2^16')
    nodes = BASE.t * (BASE.k - 2) + 128
    s = node(BASE)
    print(
        f'{nodes} nodes, {BASE.t * BASE.k} hashes;',
        ', '.join(f'{nodes * ceil(w / 8) / 1000:.1f} kB at {w} bits ({ceil(w / 8)} bytes)' for w in (256, s, 512)),
    )
    gates = 24 * (1280 + 320 + 1600 + 1600 + 1600)
    print(
        f'Keccak-f[1600]: {gates} gates, 2^{log2(2 * gates):.1f} to compute and uncompute; 300 gates are 2^{log2(300 / (2 * gates)):.1f} of that'
    )
