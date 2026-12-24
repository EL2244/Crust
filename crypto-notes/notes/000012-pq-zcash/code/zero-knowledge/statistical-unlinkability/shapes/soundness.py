"""Round-by-round error terms of the proof system: Johnson radius, mutual correlated agreement, stratified queries."""

import math, functools

lg = math.log2
FIELD = {'P1': 192, 'P2': 320}  # bits of the challenge field
PHI = 1.0  # fraction of the cube in use: all code dimensions are PHI*2^m
SLACK = 63  # log2 of the largest admitted count of bad folding challenges


def johnson(m_log, n, mult):
    # mult caps the multiplicity parameter; it is lowered until the count of bad challenges is at most 2^SLACK
    D = round(PHI * 2**m_log) - 1
    rho = D / n
    mult = max(3, min(mult, int((2**SLACK * rho * 3 / 8 / n) ** (1 / 3) - 1)))
    a = math.sqrt(rho) * (1 + 1 / (2 * mult))
    A = math.ceil(a * n)
    L = n * (A - D) // (A * A - n * D)
    B = 8 / 3 * n * (mult + 0.5) ** 3 / rho
    return A, L, B


def bits_per_query(m_log, n, mult):
    A, L, B = johnson(m_log, n, mult)
    return -lg((A - 1) / n)


@functools.lru_cache(None)
def tmin(m_log, d, need, mult, tmax):
    # least number of strata of 2^d points, one query each, that gives 'need' bits
    for t in range(2, tmax + 1):
        n = t << d
        if n < 2**m_log * 1.5:
            continue
        if t * bits_per_query(m_log, n, mult) >= need:
            return t


def errors(prof, nb, lanes, ls, mult=1024):
    q = FIELD[prof]
    rows = []
    J = [johnson(l['m'], l['n'], mult) for l in ls]
    L0 = J[0][1]
    add = lambda n, x: rows.append((n, q - lg(x)))
    add('rho', L0 * (lanes + 1) * 2 ** (nb + 2))
    add('z', L0 * 126)
    add('eq round', L0 * 2)
    add('lam1', L0 * 2)
    add('alpha', L0 * (3 * lanes + 3))
    add('lincheck', L0 * 2)
    add('lam2', L0)
    add('sigma', L0 * 2**31)
    for i, l in enumerate(ls):
        A, L, B = J[i]
        if i > 0:
            add(f'ood{i}', max(1, L * (L - 1) / 2) * 2 ** (l['m'] + l['k']))
        add(f'fold{i}', B + 2 * L)
        Ln = J[i + 1][1] if i + 1 < len(ls) else 1
        e = 2.0 ** (-l['g']) * (((A - 1) / l['n']) ** l['t'] + Ln * (l['t'] + 1) * 2.0**-q)
        rows.append((f'query{i} (L={L})', -lg(e)))
    add('final rounds', 2)
    return rows
