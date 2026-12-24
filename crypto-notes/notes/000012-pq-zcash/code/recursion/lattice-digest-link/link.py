#!/usr/bin/env python3
"""Rounds X0 to X5 of the link on a toy table, at the true fields, with an honest prover and planted faults.

The table is explicit. Hints are computed, and the last claim, on the bits of U, is checked directly
in place of the base proof. The forests that join in X4 and the masks of Section 4 are left out.
"""

import random
from functools import reduce

q = 2**63 + 99
ORDER = 2**192 - 1
WORD = 2**64 - 1


class E:
    """F_q[i], as pairs of residues."""

    zero, one = (0, 0), (1, 0)
    add = staticmethod(lambda a, b: ((a[0] + b[0]) % q, (a[1] + b[1]) % q))
    sub = staticmethod(lambda a, b: ((a[0] - b[0]) % q, (a[1] - b[1]) % q))
    mul = staticmethod(lambda a, b: ((a[0] * b[0] - a[1] * b[1]) % q, (a[0] * b[1] + a[1] * b[0]) % q))
    of = staticmethod(lambda n: (n % q, 0))
    draw = staticmethod(lambda rng: (rng.getrandbits(64) % q, rng.getrandbits(64) % q))

    @staticmethod
    def inv(a):
        n = pow(a[0] * a[0] + a[1] * a[1], -1, q)
        return (a[0] * n % q, -a[1] * n % q)


class F:
    """K[y]/(y^3 + y + 1) over K = F_2[x]/(x^64 + x^4 + x^3 + x + 1), as integers of three words."""

    zero, one = 0, 1
    add = sub = staticmethod(lambda a, b: a ^ b)
    of = staticmethod(lambda n: n)
    draw = staticmethod(lambda rng: rng.getrandbits(192))

    @staticmethod
    def mul(a, b):
        a = a & WORD | (a >> 64 & WORD) << 128 | (a >> 128) << 256  # room for products of words
        m = [0, a]
        for i in range(2, 16):
            m.append(m[i >> 1] << 1 ^ m[i & 1])
        p = 0
        for w in range(3):
            for s in range(0, 64, 4):
                p ^= m[b >> 64 * w + s & 15] << 128 * w + s
        c = [p >> 128 * i & (2**128 - 1) for i in range(5)]
        out = 0
        for i, v in enumerate((c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4])):
            for _ in range(2):
                h = v >> 64
                v = v & WORD ^ h ^ h << 1 ^ h << 3 ^ h << 4
            out |= v << 64 * i
        return out

    @staticmethod
    def pow(a, e):
        r = 1
        for bit in bin(e)[2:]:
            r = F.mul(r, r)
            r = F.mul(r, a) if bit == '1' else r
        return r

    inv = staticmethod(lambda a: F.pow(a, ORDER - 1))


PRIMES = 3, 5, 7, 13, 17, 97, 193, 241, 257, 641, 673, 65537, 6700417, 22253377, 2**64 - 2**32 + 1
assert reduce(int.__mul__, PRIMES) * 3 == ORDER
g = next(x for x in range(2**64 + 2, 2**64 + 99) if all(F.pow(x, ORDER // p) != 1 for p in PRIMES))


def total(K, xs):
    return reduce(K.add, xs, K.zero)


def product(K, xs):
    return reduce(K.mul, xs, K.one)


def eq(K, r):
    """eq(r, p) for all p, low bit first."""
    t = [K.one]
    for x in r:
        t = [K.mul(v, K.sub(K.one, x)) for v in t] + [K.mul(v, x) for v in t]
    return t


def dot(K, a, b):
    return total(K, map(K.mul, a, b))


def coefficients(K, values, cache={}):
    """The coefficients of the polynomial with these values at 0, 1, 2, ..."""
    n = len(values)
    if (K, n) not in cache:
        cache[K, n] = []
        for i in range(n):
            p = [K.one]
            for j in set(range(n)) - {i}:
                d = K.inv(K.sub(K.of(i), K.of(j)))
                p = [K.mul(d, K.sub(a, K.mul(K.of(j), b))) for a, b in zip([K.zero] + p, p + [K.zero])]
            cache[K, n].append(p)
    return [dot(K, values, column) for column in zip(*cache[K, n])]


class Run:
    """The verifier's challenges, and a count of what is sent."""

    def __init__(self, seed):
        self.rng, self.rounds, self.sent = random.Random(seed), 0, {E: 0, F: 0, int: 0}

    def draw(self, K):
        self.rounds += 1
        return K.draw(self.rng)

    def send(self, K, values):
        self.sent[K] += len(values)
        return values

    def sumcheck(self, K, tables, combine, degree, claim, rounds, at=None):
        """Sum rounds on combine(tables), or eq rounds at a point. The prover sends the true coefficients for its
        table, so a false claim is carried along. Returns the claim, the point and the folded tables."""
        point = []
        for e in range(rounds):
            half = len(tables[0]) // 2
            weight = eq(K, at[e + 1 :]) if at else [K.one] * half
            fold = lambda y: [
                [K.add(t[2 * i], K.mul(y, K.sub(t[2 * i + 1], t[2 * i]))) for i in range(half)] for t in tables
            ]
            h = coefficients(K, [dot(K, weight, map(combine, zip(*fold(K.of(x))))) for x in range(degree + 1)])
            sent = self.send(K, h[1:] if at else h[:1] + h[2:])
            y = self.draw(K)
            powers = [product(K, [y] * i) for i in range(degree + 1)]
            if at:
                claim = K.add(claim, dot(K, sent, [K.sub(p, at[e]) for p in powers[1:]]))
            else:
                h1 = K.sub(claim, K.add(sent[0], total(K, sent)))
                claim = dot(K, sent[:1] + [h1] + sent[1:], powers)
            tables = fold(y)
            point.append(y)
        return claim, point, tables


# ---- The toy instance: two columns in one group, two claims (TE) and four constraints (Q)

f, n, a, m_E = 4, 10, 4, 9
DELTA = -(-q // 2**16)
G_H, G_R = (1, 2**15, 2**31, DELTA), (1, 2**16, 3 * 2**30, DELTA)
U_T, HD, OUT = (
    (lambda t: range(10 * t, 10 * t + 2)),
    (lambda t: range(10 * t + 2, 10 * t + 6)),
    (lambda t: range(10 * t + 6, 10 * t + 10)),
)
H, UPPER = range(20, 24), [4, 5, 14, 15]  # elements of U; an element is f cells
# Copy t reads element e of U under index o of M_E. Copy 2 is the second stage.
COPIES = [
    list(zip(range(10), range(10 * t, 10 * t + 10))) + list(zip(range(10 + 4 * t, 14 + 4 * t), UPPER)) for t in (0, 1)
]
COPIES.append(list(zip(range(18, 22), UPPER)) + list(zip(range(22, 26), H)))
key_index = lambda row, o, k: k + 4 * o + 128 * row
q_index = lambda matrix, i, w: 256 + i + 4 * w + 64 * matrix  # (Q) reads wires 48 + w
wire_cells = lambda w: [(512 + 8 * w + c, (1 << 16 * c, 0) if c < 4 else (0, 1 << 16 * c - 64)) for c in range(8)]


def cells_of(v, gadget):
    out = []
    for weight in reversed(gadget):
        out.append(min(v // weight, 2**16 - 1))
        v -= out[-1] * weight
    assert v == 0
    return out[::-1]


def instance(rng):
    M, U = [E.zero] * 2**m_E, [0] * 2**n
    for row, o in [(0, 0), (0, 1), (1, 0), (1, 1)] + [(1, o) for o in range(10, 18)] + [(0, o) for o in range(18, 22)]:
        for k in range(f):
            M[key_index(row, o, k)] = E.of(rng.randrange(q))
    for row, first, gadget in (0, 2, G_H), (1, 6, G_R), (0, 22, G_H):
        for i, weight in enumerate(gadget):
            M[key_index(row, first + i, 0)] = E.of(-weight)
    for e in list(U_T(0)) + list(U_T(1)):
        U[f * e : f * e + f] = [rng.getrandbits(16) for _ in range(f)]
    for t, row, target, gadget in (
        (0, 0, HD(0), G_H),
        (1, 0, HD(1), G_H),
        (2, 0, H, G_H),
        (0, 1, OUT(0), G_R),
        (1, 1, OUT(1), G_R),
    ):
        for k, v in enumerate(defects(M, U, t, row)):  # Com: the target cells are still zero
            top = (v - rng.getrandbits(46)) % q // DELTA
            cells = cells_of(v, gadget) if row == 0 else cells_of((v - DELTA * top) % q, gadget[:3]) + [top]
            for e, c in zip(target, cells):
                U[f * e + k] = c
    wires = [E.draw(rng) for _ in range(64)]
    # constraint i: (w_(50+i) + 3 w_(51+i)) w_(52+i) = w_(56+i)
    for i in range(4):
        M[q_index(0, i, 2 + i)], M[q_index(0, i, 3 + i)], M[q_index(1, i, 4 + i)], M[q_index(2, i, 8 + i)] = (
            E.one,
            E.of(3),
            E.one,
            E.one,
        )
        wires[56 + i] = E.mul(E.add(wires[50 + i], E.mul(E.of(3), wires[51 + i])), wires[52 + i])
    for j in 0, 1:
        wires[48 + j] = dot(E, M, tensor(wires, j))
    for w, v in enumerate(wires):
        set_wire(U, w, v)
    return M, U


def set_wire(U, w, v):
    U[512 + 8 * w : 520 + 8 * w] = [x >> 16 * c & 0xFFFF for x in v for c in range(4)]


def wire(U, w):
    return total(E, [E.mul(E.of(U[c]), x) for c, x in wire_cells(w)])


def tensor(wires, j, nu=(0, 1, 2)):
    """The product of the short tables of claim j, each of eight wires, as a table on the index of M_E."""
    return [product(E, [wires[24 * j + 8 * v + (x >> 3 * v & 7)] for v in nu]) for x in range(2**m_E)]


def defects(M, U, t, row):
    out = [0] * f
    for o, e in COPIES[t]:
        for k1 in range(f):
            for k2 in range(f):
                out[(k1 + k2) % f] += (-1) ** ((k1 + k2) // f) * M[key_index(row, o, k1)][0] * U[f * e + k2]
    return [x % q for x in out]


# ---- The rounds


def link(M, U, fault='', route='', bases=False, seed=1):
    """Return the first check that fails. With a route, the prover changes mu or ka so that X3's check passes, and
    one value in each layer so that X4's checks pass."""
    run = Run(seed)
    wires = [wire(U, w) for w in range(64)]
    # the linear part of c: explicit weights, and terms (index of M_E, cell, factor)
    free, keyed = [E.zero] * 2**n, []

    def add_wire(w, factor):
        for c, x in wire_cells(w):
            free[c] = E.add(free[c], E.mul(factor, x))

    # X0, X1. The claim is c + <free, U>. The rounds run on its value, and free is scaled with it.
    lam = [run.draw(E)]
    weights = eq(E, lam)
    tables = [M, [dot(E, weights, x) for x in zip(tensor(wires, 0), tensor(wires, 1))]]
    c, tau, tables = run.sumcheck(E, tables, lambda v: E.mul(*v), 2, E.zero, m_E - 2)
    eta = run.draw(E)
    abc = [
        [total(E, [E.mul(M[q_index(s, i, w)], wires[48 + w]) for w in range(16)]) for i in range(4)] for s in range(3)
    ]
    combine = lambda v: E.add(E.mul(v[0], v[1]), E.mul(E.mul(eta, v[2]), E.sub(E.mul(v[3], v[4]), v[5])))
    c, tau2, tables = run.sumcheck(E, tables + [eq(E, tau[:2])] + abc, combine, 3, c, 2)
    tau += tau2
    for j in 0, 1:
        add_wire(48 + j, E.mul(weights[j], product(E, tau)))
    # X2
    v1, va, vb = run.send(E, [tables[0][0], tables[3][0], tables[4][0]])
    if fault == 'hint':
        v1 = E.add(v1, E.one)
    lane = E.mul(eta, tables[2][0])
    c = E.sub(c, E.mul(lane, E.mul(va, vb)))
    factors = [
        [dot(E, eq(E, tau[3 * v : 3 * v + 3]), wires[24 * j + 8 * v : 24 * j + 8 * v + 8]) for j in (0, 1)]
        for v in range(3)
    ]
    c, point, factors = run.sumcheck(E, factors, lambda v: E.mul(v1, product(E, v)), 3, c, 1, at=lam)
    values = run.send(E, [x[0] for x in factors])
    c = E.sub(c, E.mul(v1, product(E, values)))  # now c + <Wt, U> = 0, with the part for C_E below
    eta1 = run.draw(E)
    power = lambda i: product(E, [eta1] * i)
    # X3
    for s, factor, value in (0, power(1), va), (1, power(2), vb), (2, lane, E.zero):
        c = E.sub(c, E.mul(factor, value))
        keyed += [
            (q_index(s, i, w), cell, E.mul(E.mul(factor, e), x))
            for i, e in enumerate(eq(E, tau2))
            for w in range(16)
            for cell, x in wire_cells(48 + w)
        ]
    for v in range(3):
        c = E.sub(c, E.mul(power(3 + v), values[v]))
        for j, ej in enumerate(eq(E, point)):
            for i, e in enumerate(eq(E, tau[3 * v : 3 * v + 3])):
                add_wire(24 * j + 8 * v + i, E.mul(power(3 + v), E.mul(ej, e)))
    alpha, beta, gamma = (
        eq(E, tau[:2]),
        eq(E, tau[2:3]),
        eq(E, tau[3:5]) if fault != 'copies, no gamma' else [E.one] * 4,
    )
    for t, copy in enumerate(COPIES):
        for row in 0, 1:
            factor = E.mul(power(6), E.mul(gamma[t], beta[row]))
            keyed += [
                (
                    key_index(row, o, k1),
                    f * e + k2,
                    E.mul(factor, E.mul(E.of((-1) ** ((k1 + k2) // f)), alpha[(k1 + k2) % f])),
                )
                for o, e in copy
                for k1 in range(f)
                for k2 in range(f)
            ]
    Wt = free[:]
    for x, cell, factor in keyed:
        Wt[cell] = E.add(Wt[cell], E.mul(M[x], factor))
    c, r, tables = run.sumcheck(E, [Wt, [E.of(x) for x in U]], lambda v: E.mul(*v), 2, E.sub(E.zero, c), n)
    e, high, at_r = eq(E, r[:a]), eq(E, r[a:]), eq(E, r)
    if any(x >= 2**63 for v in e for x in v):
        return 'refused', run
    Omega = [E.zero] * 2**m_E
    for x, cell, factor in keyed:
        Omega[x] = E.add(Omega[x], E.mul(factor, at_r[cell]))
    ka, rest = dot(E, M, Omega), dot(E, free, at_r)
    if bases:  # Lemma RB: four limbs of 32 bits
        limbs = [[x >> s & 2**32 - 1 for x in v for s in (0, 32)] for v in e]
        dec, shift = lambda m: ((m[0] + (m[1] << 32)) % q, (m[2] + (m[3] << 32)) % q), 0
    else:
        limbs = [[v[0] + (v[1] << 96)] for v in e]
        dec, shift = lambda m: (m[0] % 2**96 % q, (m[0] >> 96) % q), fault != 'no shift'
    mu = [
        [sum(l[k] * U[i + (j << a)] for i, l in enumerate(limbs)) + shift for k in range(len(limbs[0]))]
        for j in range(2 ** (n - a))
    ]
    value = lambda: E.sub(dot(E, high, map(dec, mu)), E.of(shift))
    if route == 'ka':
        ka = E.sub(E.mul(c, E.inv(value())), rest)
    if route == 'mu':
        want = E.add(dec(mu[0]), E.mul(E.sub(E.mul(c, E.inv(E.add(ka, rest))), value()), E.inv(high[0])))
        mu[0] = [x >> s & 2**32 - 1 for x in want for s in (0, 32)] if bases else [want[0] + (want[1] << 96)]
    if fault in ('no shift', 'shift'):
        mu[20] = [ORDER]  # column 20 of U is zero; X3's check is skipped
    elif c != E.mul(E.add(ka, rest), value()):
        return 'X3', run
    run.send(int, [x for m in mu for x in m])
    run.send(E, [ka])
    # X3'
    c3, p, tables = run.sumcheck(E, [M, Omega], lambda v: E.mul(*v), 2, ka, m_E)
    if c3 != E.mul(dot(E, M, eq(E, p)), dot(E, Omega, eq(E, p))):
        return "X3'", run
    if v1 != dot(E, M, eq(E, tau)):
        return 'hint of X1', run
    ys = [run.draw(F) for _ in range(4)] if bases else [g]
    return exponent(run, U, ys, limbs, mu, shift, fault, route), run


def exponent(run, U, ys, limbs, mu, shift, fault, route):
    """X4 and X5. A level is a list over (j, plane, i), with j lowest."""
    exp = lambda m: product(F, map(F.pow, ys, m))
    c, X = n - a, 2 ** (n - a + 4)
    t = [exp(l) for l in limbs]
    bits = [U[i + (j << a)] >> plane & 1 for i in range(2**a) for plane in range(16) for j in range(2**c)]
    levels = [[t[x // X] if b else 1 for x, b in enumerate(bits)]]
    quarter = lambda v: [v[s * len(v) // 4 : (s + 1) * len(v) // 4] for s in range(4)]
    while len(levels[-1]) > X:
        levels.append([product(F, x) for x in zip(*quarter(levels[-1]))])
    raised = [[F.pow(x, 2**i) for x in levels[-1][i << c : i + 1 << c]] for i in range(16)]
    groups = [[product(F, x) for x in zip(*raised[4 * u : 4 * u + 4])] for u in range(4)]

    def close(values, claim, want, name):
        """The prover sends values, and the verifier checks them. On a route, the first value absorbs the defect."""
        if route and want(values) != claim:
            base, slope = want([0] + values[1:]), want([0] + values[1:]) ^ want([1] + values[1:])
            values = [F.mul(claim ^ base, F.inv(slope))] + values[1:]
        run.send(F, values)
        return values, want(values) == claim

    rho = run.draw(F)
    point = [F.pow(rho, 2**i) for i in range(c)]
    claim = F.mul(dot(F, eq(F, point), map(exp, mu)), F.inv(F.pow(ys[0], shift)))  # the hint v_G
    four = lambda v: product(F, v)
    claim, point, tables = run.sumcheck(F, groups, four, 4, claim, c, at=point)
    values, ok = close([x[0] for x in tables], claim, four, 1)
    if not ok:
        return 'X4, first layer'
    gamma = run.draw(F)
    w = eq(F, [gamma, F.mul(gamma, gamma)])
    sixteen = lambda v: dot(F, w, [product(F, v[4 * u : 4 * u + 4]) for u in range(4)])
    claim, xi, tables = run.sumcheck(F, raised, sixteen, 4, dot(F, w, values), c, at=point)
    Hs, ok = close([x[0] for x in tables], claim, sixteen, 2)
    if fault == 'H':
        Hs[0], Hs[1] = F.mul(Hs[0], g), F.mul(Hs[1], F.inv(g))
    if not ok:
        return 'X4, second layer'
    gamma = run.draw(F)
    root = lambda x, i: F.pow(x, 2 ** ((192 - i) % 192))
    claim = total(F, [F.mul(F.pow(gamma, i), root(h, i)) for i, h in enumerate(Hs)])
    omega = [F.mul(F.pow(gamma, i), x) for i in range(16) for x in eq(F, [root(y, i) for y in xi])]
    claim, point, tables = run.sumcheck(F, [omega] + quarter(levels[-2]), four, 5, claim, c + 4)
    scale = dot(F, omega, eq(F, point))
    for level in range(len(levels) - 2, -1, -1):
        values, ok = close([x[0] for x in tables[-4:]], claim, lambda v: F.mul(scale, four(v)), level)
        if not ok:
            return 'X4, level %d' % level
        if level:
            gamma = run.draw(F)
            point, scale = point + [gamma, F.mul(gamma, gamma)], 1
            claim = dot(F, eq(F, point[-2:]), values)
            claim, point, tables = run.sumcheck(F, quarter(levels[level - 1]), four, 4, claim, len(point), at=point)
    if fault == 'leaf':
        values[0], values[1] = F.mul(values[0], g), F.mul(values[1], F.inv(g))
    # X5
    alpha = run.draw(F)
    factor = [F.mul(F.pow(alpha, s + 1), x) for s in range(4) for x in eq(F, point[c + 4 :])]
    claim = total(F, [F.mul(F.pow(alpha, s + 1), v ^ 1) for s, v in enumerate(values)])
    at_x = eq(F, point[: c + 4])
    rows = [total(F, [x for x, b in zip(at_x, bits[i * X : (i + 1) * X]) if b]) for i in range(2**a)]
    claim, r, _ = run.sumcheck(F, [[F.mul(x, y ^ 1) for x, y in zip(factor, t)], rows], four, 2, claim, a)
    v_t = dot(F, map(F.mul, factor, eq(F, r)), t)  # the hint v_t
    return (
        'accept'
        if claim == F.mul(v_t ^ dot(F, factor, eq(F, r)), dot(F, eq(F, r), rows))
        else 'X5, the claim on the bits'
    )


def spoil(U, fault):
    U = U[:]
    if fault == 'cell':
        U[3] ^= 1
    if fault.startswith('copies'):  # opposite errors in the lowest cell of a row's value
        U[f * 6] += 1
        U[f * 16] -= 1
    if fault == 'Q':
        set_wire(U, 57, E.add(wire(U, 57), E.one))
    if fault == 'TE':
        set_wire(U, 49, E.add(wire(U, 49), E.one))
    return U


M, U = instance(random.Random(0))
result, run = link(M, U)
print('g = %#x; honest prover: %s' % (g, result))
print(
    '%d rounds; sent %d elements of E, %d of F and %d integers' % (run.rounds, run.sent[E], run.sent[F], run.sent[int])
)
print('honest prover, random bases:', link(M, U, bases=True)[0])
for fault, what in (
    ('cell', 'a cell against Op'),
    ('copies', 'opposite errors in two copies'),
    ('Q', 'a false constraint (Q)'),
    ('TE', 'a false claim (TE)'),
    ('hint', "a false hint v'"),
):
    print(
        '%s: refused at %s'
        % (what, ' / '.join(link(M, spoil(U, fault), fault, route)[0] for route in ('', 'ka', 'mu')))
    )
print('a cell against Op, false mu, random bases: refused at', link(M, spoil(U, 'cell'), 'cell', 'mu', True)[0])
print('two values H changed: refused at', link(M, U, 'H')[0])
print('two leaf values changed: refused at', link(M, U, 'leaf')[0])
print('without gamma, opposite errors in two copies:', link(M, spoil(U, 'copies'), 'copies, no gamma')[0])
print(
    'mu = 2^192 - 1 on a zero column, from X4 on: %s with the shift by 1, %s without'
    % (link(M, U, 'shift')[0], link(M, U, 'no shift')[0])
)
