'''line_toys.py [a|b] : exact tests of Lemmas 1 to 5 over small fields.

Companion to the page 'Folded Reed-Solomon proofs are sound when close tables lie
on few lines'. Every check uses exact arithmetic over a small prime field or a
small field GF(p^m), with exhaustive search wherever that is feasible.

Part a:
  Lemma 1 (one line): the counting inequality behind c = 1 + floor((n-a)/(j+1)).
  Coded samples (Section 4): a nonzero multilinear polynomial in (x, x^2+x)
      vanishes for at most three x.
  Lemma 5 (the count), step (3) 'Lifting': the polynomials Gamma_r and M_x.
  Lemma 4 (unique decoding with slack): at most G challenges have a survivor
      when three survivors are off a line.
Part b:
  Lemma 3 (values): triples and the Markov / Schwartz-Zippel count at height 0.
  Lemmas 2 and 3 together (chain and values) on tables of height 2 (R = 2 folds).

A mutant is a statement made too strong on purpose. Each one should fail on at
least one shape. The violation counts for the true statements should be 0.
'''

import itertools as it
import random
import sys
from fractions import Fraction as Q
from math import comb

import numpy as np


def inverses(p):
    '''Table of inverses modulo the prime p, with 0 mapped to 0.'''
    return [0] + [pow(i, -1, p) for i in range(1, p)]


# ---------------------------------------------------------------- Lemma 1


def check_one_line():
    '''Lemma 1: with s = |S(l,U')|, the count (n-s) / max(j+1, a-s) is at most c.'''
    violations = mutant_fails = cases = 0
    for n in range(3, 40):
        for a in range(2, n + 1):
            for j in range(a):
                most = max((n - s) // max(j + 1, a - s) for s in range(n + 1))
                cases += 1
                violations += most > 1 + Q(n - a, j + 1)
                mutant_fails += most > Q(n - a, j + 1)
    print('one line: cases', cases, 'violations', violations, 'mutant c-1 fails in', mutant_fails)


# ---------------------------------------------------------------- Lemma 4


def check_unique_decoding(p, n, k, a):
    '''Lemma 4 on one row: pairs of words W, W' with survivors at three coins that
    are not on a line. Counts the coins with a survivor and compares with G.'''
    b = n - a  # number of points a survivor may miss
    assert 3 * b == n - k + 1
    G = Q(3 * n, 2 * a - n - k + 1)
    points = list(range(n))
    inv = inverses(p)
    # Parity checks of the Reed-Solomon code: H[x][r] = x^r / prod_{y != x} (x - y), r < n - k.
    parity = np.array(
        [
            [
                pow(x, r, p) * inv[int(np.prod([(x - y) % p for y in points if y != x], dtype=object)) % p] % p
                for r in range(n - k)
            ]
            for x in points
        ]
    )
    radix = p ** np.arange(n - k, dtype=np.int64)  # encodes a syndrome as one integer
    errors = np.array(list(it.product(range(p), repeat=b)))
    # Syndromes of all words within distance b of the code, i.e. agreeing on a or more points.
    near = np.unique(np.concatenate([(errors @ parity[list(T)] % p) @ radix for T in it.combinations(points, b)]))

    most = total = mutant_fails = 0
    for Z in it.combinations(points, k - 1):
        # A codeword vanishing on Z; its pieces on disjoint sets T0, T1 of size b give the words.
        codeword = np.array([int(np.prod([(x - z) % p for z in Z], dtype=object)) % p for x in points])
        rest = [x for x in points if x not in Z]
        syndromes0 = []
        syndromes1 = []
        for T0 in it.combinations(rest, b):
            for T1 in it.combinations([x for x in rest if x not in T0], b):
                syndromes0.append(codeword[list(T0)] @ parity[list(T0)] % p)
                syndromes1.append(codeword[list(T1)] @ parity[list(T1)] % p)
        syndromes0 = np.array(syndromes0)
        syndromes1 = np.array(syndromes1)
        for y in range(2, p):
            # Survivors at coins 0, 1 and y, which are off a line; count every coin z with one.
            coins = 0
            for z in range(p):
                s = (((1 - z) * inv[(1 - y) % p] * syndromes0 + z * inv[y] * syndromes1) % p) @ radix
                i = np.searchsorted(near, s)
                coins = coins + (near[np.minimum(i, len(near) - 1)] == s)
            most = max(most, coins.max())
            total += len(syndromes0)
            mutant_fails += int((coins > 2).sum())
            assert coins.min() >= 3
    print(
        'unique decoding with slack: q',
        p,
        'n',
        n,
        'k',
        k,
        'a',
        a,
        'all',
        total,
        'pairs of words with three survivors off a line; most coins with a survivor',
        most,
        '<= G =',
        G,
        most <= G,
        '; mutant G=2 fails in',
        mutant_fails,
    )


# ---------------------------------------------------------------- Lemmas 2 and 3


def check_chain_and_values(p, a, j, trials):
    '''Lemma 2 with R = 2 folds, k = 2, n = q = p and one sample z, together with
    the triples of Lemma 3 at the first fold.'''
    n = p
    k = 2
    R = 2
    A = a + j  # A = a + (R-1) j
    assert a >= k + 3 * j and a * a > n
    c = 1 + (n - a) // (j + 1)
    inv = inverses(p)
    J = n * (a - 1) // (a * a - n)  # Johnson's bound with k = 2

    # Tables are flat tuples. A row is a consecutive pair (constant, linear coefficient),
    # and the first row variable splits the tuple into halves.
    def fold(t, y):
        half = len(t) // 2
        return tuple((t[i] + y * t[i + half]) % p for i in range(half))

    def column(t, x):
        return tuple((t[i] + x * t[i + 1]) % p for i in range(0, len(t), 2))

    def value(t, z):
        for y in z:
            t = fold(t, y)
        return t[0]

    def fit_set(t, U):
        '''S(t, U), the points where the table t fits the oracle U.'''
        return frozenset(x for x in range(n) if column(t, x) == U[x])

    def close_tables(U, agreement):
        '''All tables that fit U on at least the given number of points.'''
        found = set()
        for x, y in it.combinations(range(n), 2):
            t = []
            for u, w in zip(U[x], U[y]):
                d = (w - u) * inv[y - x] % p
                t += [(u - x * d) % p, d]
            found.add(tuple(t))
        return [t for t in found if len(fit_set(t, U)) >= agreement]

    def line_through(s, t):
        '''The line (a table one higher) through the pairs s = (y, g) and t = (y', g').'''
        d = [(w - u) * inv[(t[0] - s[0]) % p] % p for u, w in zip(s[1], t[1])]
        return tuple([(u - s[0] * e) % p for u, e in zip(s[1], d)] + d)

    def best_line(survivors, h):
        '''The line with the fewest challenges whose survivors are off it.'''
        lines = {line_through(s, t) for s in survivors for t in survivors if s[0] < t[0]} | {(0,) * (4 << h)}

        def off_line(l):
            return {y for y, g in survivors if g != fold(l, y)}

        candidates = [(len(off), l, off) for l in lines for off in [off_line(l)]]
        return min(candidates, key=lambda r: r[:2])

    def bad_set(survivors, U, h, alpha, slope, z):
        '''The exceptions of the best line, plus the challenges of Lemma 1 on it.'''
        D, l, off = best_line(survivors, h)
        on = [(y, g) for y, g in survivors if g == fold(l, y)]
        has_values = all(value(fold(l, y), z) == (alpha + y * slope) % p for y in (0, 1))
        fit_line = fit_set(l, U)
        extra = {y for y, g in on if not has_values or len(fit_set(g, [fold(u, y) for u in U]) - fit_line) > j}
        assert len(extra) <= c
        return D, l, off | extra

    stats = dict(chk=0, viol=0, mA=0, mV=0, triple=0, tripleviol=0, markov=0, mv=0)
    for _ in range(trials):
        # An oracle built from three random tables, with points that f[0] fits only after some coin.
        f = [tuple(random.randrange(p) for _ in range(8)) for _ in range(3)]
        U = []
        cut = random.choice(((a - 1, 2 * a - 2), (a, 2 * a), (a - j - 1, n), (a - j, 2 * a - j), (2, 4)))
        for x in range(n):
            u = list(column(f[(x >= cut[0]) + (x >= cut[1])], x))
            r = random.random()
            if x >= cut[0] and r < 0.6:  # a point that f[0] fits only after some coin
                u = list(column(f[0], x))
                y = random.randrange(3)
                d = [random.randrange(p) for _ in range(2)]
                if r < 0.3:
                    u = [(u[0] - y * d[0]) % p, (u[1] - y * d[1]) % p, (u[2] + d[0]) % p, (u[3] + d[1]) % p]
                else:
                    u = [(u[0] - y * d[0]) % p, (u[1] + d[0]) % p, (u[2] - y * d[1]) % p, (u[3] + d[1]) % p]
            U.append(tuple(u))

        folded_once = [[fold(u, y) for u in U] for y in range(p)]
        # Close pairs at fold 1, and for each first coin the close pairs at fold 2 with their fit sets.
        pairs1 = [(y, g) for y in range(p) for g in close_tables(folded_once[y], a)]
        pairs2 = [
            [
                (y2, g, fit_set(g, [fold(u, y2) for u in folded_once[y]]))
                for y2 in range(p)
                for g in close_tables([fold(u, y2) for u in folded_once[y]], a)
            ]
            for y in range(p)
        ]
        assert len(pairs1) <= p * J
        # Defects of all triples at fold 1 (only when there are few close pairs).
        defects = (
            [
                tuple((u - w) % p for u, w in zip(r[1], fold(line_through(s, t), r[0])))
                for s in pairs1
                for t in pairs1
                if s[0] != t[0]
                for r in pairs1
            ]
            if len(pairs1) <= 24
            else None
        )
        if defects is not None:
            nonzero_defects = np.array([d for d in defects if any(d)] or [(1, 0, 0, 0)])
            nonzero_count = sum(any(d) for d in defects)
            killed_sum = 0

        for z in it.product(range(p), repeat=2):
            if defects is not None:
                # Nonzero defects whose value at the sample is zero.
                killed = (
                    int(((nonzero_defects @ np.array([1, z[1], z[0], z[0] * z[1]])) % p == 0).sum())
                    if nonzero_count
                    else 0
                )
                killed_sum += killed
            values = {s: value(s[1], z) for s in pairs1}
            # Values and slopes through two survivors' values, constant values, and (0, 0).
            announced = (
                {
                    ((values[s] - s[0] * d) % p, d)
                    for s in pairs1
                    for t in pairs1
                    if s[0] < t[0]
                    for d in [(values[t] - values[s]) * inv[t[0] - s[0]] % p]
                }
                | {(values[s], 0) for s in pairs1}
                | {(0, 0)}
            )
            deep = random.random() < 0.08
            for alpha, slope in announced:
                survivors = [s for s in pairs1 if values[s] == (alpha + s[0] * slope) % p]
                D, line, bad1 = bad_set(survivors, U, 1, alpha, slope, z)
                if D >= 2 and defects is not None:
                    stats['triple'] += 1
                    stats['tripleviol'] += killed <= (D - 1) ** 3
                if not deep:
                    continue
                # The chain: every row with the last values and A fits comes from the line.
                in_lambda = len(fit_set(line, U)) >= a - j
                for y in set(range(p)) - bad1:
                    v = (alpha + y * slope) % p
                    for slope2 in range(p):
                        alpha2 = (v - z[0] * slope2) % p
                        survivors2 = [
                            (y2, g) for y2, g, _ in pairs2[y] if value(g, z[1:]) == (alpha2 + y2 * slope2) % p
                        ]
                        D2, line2, bad2 = bad_set(survivors2, folded_once[y], 0, alpha2, slope2, z[1:])
                        for y2, g, fits in pairs2[y]:
                            if y2 in bad2:
                                continue
                            good = in_lambda and g == fold(fold(line, y), y2) and len(fits - fit_set(line, U)) <= R * j
                            has_last_values = (y2, g) in survivors2
                            if has_last_values and len(fits) >= A:
                                stats['chk'] += 1
                                stats['viol'] += not good
                            elif has_last_values:
                                stats['mA'] += not good
                            elif len(fits) >= A:
                                stats['mV'] += not good
        if defects is not None:
            # Schwartz-Zippel in two variables: on average at most 2/p of the defects die.
            stats['markov'] += 1
            stats['mv'] += killed_sum * p > nonzero_count * 2 * p * p
    print(
        'chain and values: q=n',
        p,
        'a',
        a,
        'j',
        j,
        stats,
        '(viol, tripleviol, mv must be 0; mutants: mA threshold a for A, mV values dropped)',
    )


# ---------------------------------------------------------------- small fields GF(p^m)


class GF:
    '''GF(p^m) with elements encoded as integers (base-p digits), by lookup tables.
    Polynomials are numpy arrays of such integers, one axis per variable.'''

    def __init__(self, p, m, f):
        self.p = p
        self.q = q = p**m
        digits = lambda x: [x // p**i % p for i in range(m)]
        digit_table = np.array([digits(x) for x in range(q)])
        radix = p ** np.arange(m)
        self.plus = ((digit_table[:, None] + digit_table[None]) % p) @ radix
        self.neg = (-digit_table % p) @ radix
        powers = [1]  # successive powers of the generator
        for _ in range(q - 2):
            d = digits(powers[-1])
            powers.append(int(np.array([(x - d[-1] * c) % p for x, c in zip([0] + d[:-1], f)]) @ radix))
        assert len(set(powers)) == q - 1
        log = np.zeros(q, int)
        log[powers] = np.arange(q - 1)
        self.times = np.array(powers)[(log[:, None] + log[None]) % (q - 1)]
        self.times[0] = 0
        self.times[:, 0] = 0
        self.inverse = np.array(powers)[-log % (q - 1)]

    def add(self, a, b):
        shape = np.maximum(a.shape, b.shape)
        out = np.zeros(shape, int)
        out[tuple(map(slice, a.shape))] = a
        out[tuple(map(slice, b.shape))] = self.plus[out[tuple(map(slice, b.shape))], b]
        return out

    def mul(self, a, b):
        out = np.zeros(np.add(a.shape, b.shape) - 1, int)
        for i in zip(*np.nonzero(a)):
            window = tuple(slice(u, u + w) for u, w in zip(i, b.shape))
            out[window] = self.plus[out[window], self.times[a[i], b]]
        return out

    def power(self, a, e):
        out = np.ones((1,) * a.ndim, int)
        for _ in range(e):
            out = self.mul(a, out)
        return out

    def evaluate(self, a, x):
        '''Evaluate along the first axis at x (Horner).'''
        out = a[-1] * 0
        for c in a[::-1]:
            out = self.plus[self.times[out, x], c]
        return out


def degrees(a):
    '''Degree in each variable of a polynomial array (-1 for zero).'''
    nonzero = np.nonzero(a)
    return tuple(int(u.max()) if len(u) else -1 for u in nonzero)


# ---------------------------------------------------------------- Lemma 5, step (3)


def check_lifting(K, s, d0, trials):
    '''Lemma 5, Lifting: builds Phi vanishing at (y, P_y^s) for three challenges y, computes
    Gamma_r by the recursion and checks their degrees, then checks the degrees of M_x and
    that M_x at (y, P_y^s) is Phi'^beta (P_y(x) - W(x) - y W'(x))^s. Here s plays varpi.'''
    q = K.q
    rand = lambda *shape: np.random.randint(0, q, shape)
    checks = violations = mutant_fails = 0
    scalar_power = lambda x, e: int(K.power(np.array([x]), e)[0])
    for _ in range(trials):
        ys = random.sample(range(q), 3)
        P = {y: rand(d0 + 1) for y in ys}
        # Arrays have axes (T, Y, Z); the expansion is at X = 0.
        interpolant = np.zeros((1, 1, 1), int)  # in Y, through P_y^s at each y
        vanishing = np.ones((1, 1, 1), int)  # prod (Y - y)
        for y in ys:
            term = K.power(P[y], s).reshape(-1, 1, 1)
            vanishing = K.mul(vanishing, np.array([K.neg[y], 1]).reshape(1, 2, 1))
            for w in ys:
                if w != y:
                    term = K.mul(
                        term, K.times[K.inverse[K.plus[y, K.neg[w]]], np.array([K.neg[w], 1])].reshape(1, 2, 1)
                    )
            interpolant = K.add(interpolant, term)
        Phi = K.add(
            K.mul(K.add(K.neg[interpolant], np.array([0, 1]).reshape(1, 1, 2)), rand(2, 2, 2)),
            K.mul(vanishing, rand(2, 1, 3)),
        )
        _, h, b = degrees(Phi)

        def coefficient(u, i):
            '''Phi_{u,i}: the coefficient of T^u V^i, as a polynomial in (Y, Z).'''
            if u < len(Phi):
                return K.times[Phi[u][:, i:], np.array([comb(r, i) % K.p for r in range(i, Phi.shape[2])])]
            return np.zeros((1, 1), int)

        derivative = coefficient(0, 1)  # Phi'
        Gamma = {}
        for r in range(1, s * d0 + 1):
            total = np.zeros((1, 1), int)
            for u in range(r + 1):
                for i in range(b + 1):
                    if 2 * u + i < 2:
                        continue
                    for parts in it.product(range(1, r + 1), repeat=i):
                        if sum(parts) == r - u:
                            t = K.mul(coefficient(u, i), K.power(derivative, 2 * u + i - 2))
                            for x in parts:
                                t = K.mul(t, Gamma[x])
                            total = K.add(total, K.neg[t])
            Gamma[r] = total
            violations += degrees(total)[0] > (2 * r - 1) * h or degrees(total)[1] > (2 * r - 1) * b

        # top = s*d0 is the true series length; top = d0 is the mutant that cuts it short.
        for top in sorted({s * d0, d0}):
            beta = 2 * top - 1
            for x in random.sample(range(q), 3):
                y0 = ys[0]
                W1 = random.randrange(q)
                W = int(K.plus[K.evaluate(P[y0], x), K.neg[K.times[y0, W1]]])  # so that P_{y0} fits at x
                linear = np.zeros((s + 1, 2), int)  # Z - W^s - Y^s W'^s
                linear[0, 1] = 1
                linear[0, 0] = K.neg[scalar_power(W, s)]
                linear[s, 0] = K.neg[scalar_power(W1, s)]
                M = K.mul(K.power(derivative, beta), linear)
                for r in range(1, top + 1):
                    M = K.add(M, K.times[scalar_power(x, r), K.mul(Gamma[r], K.power(derivative, beta - 2 * r + 1))])
                for y in ys:
                    root = scalar_power(P[y][0], s)
                    at = lambda poly: int(K.evaluate(K.evaluate(poly, y), root))
                    miss = K.plus[K.evaluate(P[y], x), K.neg[K.plus[W, K.times[y, W1]]]]
                    ok = at(M) == K.times[scalar_power(at(derivative), beta), scalar_power(miss, s)]
                    if top == s * d0:
                        checks += 1
                        violations += not ok or degrees(M)[0] > beta * h + s or degrees(M)[1] > beta * b
                    else:
                        mutant_fails += not ok
    print(
        'lifting step of the count: q',
        q,
        's',
        s,
        'd0',
        d0,
        'checks',
        checks,
        'violations',
        violations,
        'mutant (series cut at d0) fails',
        mutant_fails,
    )


# ---------------------------------------------------------------- coded samples


def check_coded_samples(K):
    '''Section 4, coded samples: c0 + c1 x + c2 u + c3 x u with u = x^2 + x has at most 3 roots x.'''
    x = np.arange(K.q)
    u = K.plus[K.times[x, x], x]
    most = 0
    for c in it.product(range(K.q), repeat=4):
        if any(c):
            poly = K.plus[K.plus[c[0], K.times[c[1], x]], K.plus[K.times[c[2], u], K.times[c[3], K.times[x, u]]]]
            most = max(most, int((poly == 0).sum()))
    assert most <= 3
    print('coded samples: q', K.q, 'most x killing a nonzero polynomial', most, '; mutant (at most 2) fails:', most > 2)


# ---------------------------------------------------------------- Lemma 3 at height 0


def check_value_triples(p, a, trials):
    '''Triples of the values lemma at height 0 (rows g0 + g1 x), random words,
    every sample, value and slope.'''
    n = p
    inv = inverses(p)
    unlined = violations = markov_violations = mutant_fails = total = 0
    for _ in range(trials):
        W = [random.randrange(p) for _ in range(n)]
        W2 = [random.randrange(p) for _ in range(n)]
        close = [
            (y, g0, g1)
            for y in range(p)
            for g0 in range(p)
            for g1 in range(p)
            if sum((g0 + g1 * x - W[x] - y * W2[x]) % p == 0 for x in range(n)) >= a
        ]

        def defect(s, t, r):
            '''r minus the line through s and t, at r's challenge.'''
            return tuple((r[i] - s[i] - (r[0] - s[0]) * inv[(t[0] - s[0]) % p] * (t[i] - s[i])) % p for i in (1, 2))

        nonzero = [d for s in close for t in close if s[0] != t[0] for r in close for d in [defect(s, t, r)] if any(d)]
        killed = [sum((d[0] + z * d[1]) % p == 0 for d in nonzero) for z in range(p)]
        markov_violations += sum(killed) > len(nonzero)
        mutant_fails += sum(x < len(nonzero) for x in killed)
        total += p
        for z, alpha, slope in it.product(range(p), repeat=3):
            survivors = [s for s in close if (s[1] + z * s[2] - alpha - slope * s[0]) % p == 0]
            pairs = [(s, t) for s in survivors for t in survivors if s[0] != t[0]]
            if pairs:
                off = min(len({r[0] for r in survivors if any(defect(s, t, r))}) for s, t in pairs)
                if off >= 2:
                    count = sum(any(defect(s, t, r)) for s, t in pairs for r in survivors)
                    unlined += 1
                    violations += count <= (off - 1) ** 3 or count > killed[z]
    print(
        'values, triples: q',
        p,
        'a',
        a,
        'unlined cases',
        unlined,
        'violations',
        violations,
        'Markov violations',
        markov_violations,
        '; mutant (slopes after the coin) leaves living defects in',
        mutant_fails,
        'of',
        total,
    )


def main():
    random.seed(1)
    which = sys.argv[1] if len(sys.argv) > 1 else 'ab'
    np.random.seed(1)
    if 'a' in which:
        check_one_line()
        check_coded_samples(GF(2, 4, [1, 1, 0, 0]))
        K = GF(2, 6, [1, 1, 0, 0, 0, 0])
        K3 = GF(3, 3, [1, 2, 0])
        for s, d in ((1, 3), (2, 2), (4, 1)):
            check_lifting(K, s, d, 25)
        for s, d in ((1, 2), (3, 1)):
            check_lifting(K3, s, d, 25)
        check_unique_decoding(13, 10, 2, 7)
        check_unique_decoding(13, 11, 3, 8)
    if 'b' in which:
        random.seed(1)
        check_value_triples(11, 4, 150)
        check_chain_and_values(11, 5, 1, 150)
        check_chain_and_values(11, 4, 0, 10)


if __name__ == '__main__':
    main()
