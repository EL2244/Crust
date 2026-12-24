"""The shape of each level of each format, derived from formats.py by the layout of Section S1."""

from formats import FORMATS, LC, NRB, STAGES, X, Z


def lg(n):
    return (n - 1).bit_length()


def levels(n):
    """The levels of the format with n slots, as dictionaries."""
    _, low_bits, rows = next(f for f in FORMATS if f[0] == n)
    delta = low_bits - 2 - max(0, 7 - lg(n))  # a unit has 2^(8 + delta) places
    units = -(-Z >> 5 + low_bits) * ((n + 127) // 128) + 1  # data units and the ring unit
    places = 3072 + (units << 8 + delta)
    later = sum(row[0] for row in rows[1:])
    k = -(-places >> later) << later
    nu = max(17, lg(k))
    out = []
    for l, (folds, cosets, t, g_points, g, samples, seeds, a, j, D) in enumerate(rows):
        if l:
            k, nu = k >> folds, nu - folds
        out.append(
            dict(
                R=folds + 7 * (l == 0),
                N=cosets << nu - 4,
                k=k,
                nu=nu,
                t=t,
                g=g,
                g_points=g_points,
                samples=samples,
                last=seeds > 0,
                r0=seeds - 1,
                a=a,
                j=j,
                D=D,
                column=528 if l == 0 else 16 << folds,
            )
        )
    return out


def pads(n):
    return 16 + 2 * (LC + 15 + 12) + 24 * (2 * (lg(n) + LC) + 33) + sum(2 * (lg(n) + lg(e + 1)) + 1 for e in STAGES)


def words(n):
    """Words of 16 bytes in a seal: padded words and words a (one for each pad), ring switch, step 7, levels."""
    total = pads(n) + 32 + 2
    for l, v in enumerate(levels(n)):
        if v['last']:
            total += 2 * v['R'] + 2 * v['k'] + v['r0']
        else:
            total += v['samples'] * (v['R'] + 1) + 2 * v['R'] * (l > 0)
    return total


def draws(n):
    """The grinding bits of every draw."""
    out = [5]
    for e in STAGES:
        out += [1] * (lg(n) + lg(e + 1) + 1)
    out += [1] * (LC + 6) + ([1] * (lg(n) + LC + 16) + [0]) * 24 + [0] + [1] * 21 + [0, 0]
    out = [g + X for g in out]
    for v in levels(n):
        out += [v['g'] + X] + [2 + X if v['last'] else v['g'] + X] * v['R'] + [v['g_points']]
    return out


SLOTS = [f[0] for f in FORMATS]
