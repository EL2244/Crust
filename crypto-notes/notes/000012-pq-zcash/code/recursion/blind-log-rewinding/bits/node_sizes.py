# Hash calls, bytes and round errors of the merge proofs of Section 5, and the final proof of Proposition 3.
# A type has c slots, 64 J calls and w wide rows a slot, rows of k entries, ell columns, t openings, multipliers of
# degree r.
from fractions import Fraction as Fr
from math import comb, floor, log2, prod

up = lambda a, b: -(-a // b)
lg = lambda n: (n - 1).bit_length()
calls = lambda n: up(n + 8, 136)  # the last 8 bytes of a string's last block hold tag and padding
TICK, PLACE, LIST = 9, 6, 6  # depths of a tick's tree, an evaluation list and a table
SALT = 168  # bytes; a salted digest hashes 64 + 168 bytes


def messages(J, c, w, k, r, sub):
    gates, side = 196 + c, 4 * J + 3 * w
    ports = 16 * (4 + 5 * c)  # z_0 of 64 bytes, and for each slot a type and the child's z_0
    return [
        ports + 2 * c + 64 * sub,
        8 * (k + r),
        16 * c * (316 + 2 * 64 + 2),
        16 * c * (5 * (side - 1) + 1),
        16 * c * (2 * gates - 1),
        16 * (4 * (c - 1) + 1),
        16 * k,
        2 * (k + 127),
    ]


def check(J, c=2, w=2, k=1621, ell=20480, t=32, r=135, sub=40, posts=False, leaves=False, pad=0):
    """Calls of Check and bytes of a body. posts, leaves: salted; pad: extra bytes a column."""
    m, column, steps = messages(J, c, w, k, r, sub), c * 64 * (4 * J + 2 * w) // 8 + pad, lg(up(ell, sub))
    paths, salts = 8 * TICK + PLACE + c * LIST, 8 * posts + t * leaves
    n = sum(map(calls, m)) + t * (calls(column) + steps) + paths + salts * calls(64 + SALT)
    return n, sum(m) + t * (column + 64 * steps) + 64 * paths + 16 * c + SALT * salts


room = lambda J, c=2: 64 * J - 1 - up(4 + 5 * c, 8)  # less the register and the port calls
bits = lambda e: floor(10 * (log2(e.denominator) - log2(e.numerator))) / 10


def errors(J, c=2, w=2, k=1621, ell=20480, t=32, r=135, **_):
    q, theta, small, big = 2**128, k + 3 * r - 1, ell // t, ell % t
    return [
        Fr(2, 2**64) ** (r + 1) * Fr(comb(ell, k + 2 * r + 1), comb(theta - r, k + r)),
        Fr(3, q),
        Fr(5 * 63, q),
        Fr(5 * (4 * J + 3 * w - 1), q),
        Fr(2 * (196 + c) - 2, q),
        Fr(4 * (c - 1), q),
        Fr(k + 16 * r - 1, q - 2**64),
        Fr(theta, t) ** t / (small ** (t - big) * (small + 1) ** big),
    ]


TYPES = {
    'plain': {},
    'salted posts': dict(posts=True),
    # estimates: pad columns and masks lengthen rows and columns and add a wide row
    'two slots, zero knowledge': dict(w=3, k=1700, r=139, posts=True, leaves=True, pad=44),
    'one slot, zero knowledge': dict(c=1, w=3, k=1700, ell=65280, t=21, r=199, sub=32, posts=True, leaves=True, pad=28),
}


def final(sites, m):
    """Bytes of the final proof on the first parameter set of Part 9 of the instance page that has room."""
    q, ell = 2**128, 2**16
    for J, k, mu, r, t, A, b in [
        (1536, 768, 32, 290, 18, 1397, 1),
        (1792, 896, 32, 298, 19, 1689, 1),
        (3120, 960, 32, 337, 19, 1689, 1),
        (6240, 1664, 32, 481, 22, 2729, 2),
        (10240, 1984, 64, 561, 23, 3127, 2),
    ]:
        if sites > J:
            continue
        J = 16 * up(sites, 16)
        l, H, N, rows = lg(J), k // mu, k + 2 * r, 25 * up(J, 16 * (k // 64))
        tall = 2 ** lg(t) - t
        heights = [17 - lg(t)] * tall + [16 - lg(t)] * (t - tall)
        eps = max(
            Fr(3, q),
            Fr(comb(ell, N + 1), comb(A - r - 1, k + r) * ell ** (2 * (r + 1))) / 2**10,
            Fr(H + r - 1, q - 2**64) / 2**b,
            Fr(A - 1, t) ** t / prod(2**h for h in heights) / 2**21,
        )
        assert eps <= Fr(1, 2**120)
        elements = m + 2 * (23 + 2 * lg(m)) + 2 * l + 8 * (2 * l + 23) + 15 + 2 * (5 + lg(rows // 25) + lg(mu)) + H
        size = 16 * elements + 2 * (2 * (k + r) + k + 7 * mu) + 2 * t * rows + 31 * sum(heights) + 41
        products = rows * N * (N + 4 * r) + 4 * N**2 + (2 * rows + 2) * 2**19 + rows * 2**17
        return size, bits(eps), log2(2**18 + J + rows * (ell + 2 * r + 2) + 2 * (k + r) + up(products, 16))


if __name__ == '__main__':
    print('least J at which a type holds its own Check and 16 calls of the predicate')
    for name, p in TYPES.items():
        J = next(J for J in range(8, 60) if check(J, **p)[0] + 16 <= room(J, p.get('c', 2)))
        print(' ', name, 'J', J, 'calls', check(J, **p)[0], 'room', room(J, p.get('c', 2)))
    print('J, room of a two-slot type, then calls and kB of each type')
    for J in range(22, 30):
        print(
            ' ',
            J,
            room(J),
            ' | '.join(f'{n} {check(J, **p)[0]} {check(J, **p)[1] / 1e3:.1f}' for n, p in TYPES.items()),
        )
    print(
        'plain type at J = 27: bytes',
        messages(27, 2, 2, 1621, 135, 40),
        'calls',
        [calls(x) for x in messages(27, 2, 2, 1621, 135, 40)],
    )
    print('-log2 of the round errors for one slot at J = 27, rounded down')
    for name, p in TYPES.items():
        print(' ', name, [bits(e) if e else None for e in errors(27, **p)])
    print(
        'final proof on tops of a two-slot type at J = 27: tops, sites, vectors, bytes, error bits, log2 steps of Unseal'
    )
    for name in ('plain', 'salted posts'):
        for tops in (1, 2, 4, 6):
            # no path for the evaluation, one site for table values
            sites = tops * (check(27, **TYPES[name])[0] - PLACE + 1)
            m = tops + up(tops * 2 * (4 * LIST + 1), 46)
            size, e, steps = final(sites, m)
            print(' ', name, tops, sites, m, size, e, round(steps, 1))
