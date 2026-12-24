#!/usr/bin/env python3
"""Tables of sizes by batch of divsteps (NistP/Inversion/SizeTables.lean) and what they save.  Not trusted: Lean checks the tables.

    sizes.py tables            the tables as Lean data
    sizes.py limbs | savings   limbs by batch of divsteps; products of words in the updates of each design
"""
import os, re, sys
sys.set_int_max_str_digits(0)
DIR = os.path.join(os.path.dirname(os.path.realpath(__file__)), '../NistP/Inversion')
RULES = {'half': ('Half', 'halfDelta'), 'three': ('Three', 'periodThree'), 'fifty': ('Fifty', 'periodFifty')}
TABLES = [('half', 50, 384, 18), ('half', 52, 384, 17), ('half', 60, 384, 15), ('three', 51, 384, 20), ('three', 60, 384, 17),
          ('fifty', 50, 384, 21),
          ('half', 50, 521, 24), ('half', 52, 521, 24), ('half', 60, 521, 20), ('three', 51, 521, 27),
          ('three', 60, 521, 23), ('fifty', 50, 521, 28)]
COLUMN = {'half': (94, 100), 'three': (95, 100), 'fifty': (79, 100)}      # (0, d / e) lies in K(0, 0)
PRIME = {384: 2**384 - 2**128 - 2**96 + 2**32 - 1, 521: 2**521 - 1}


def load(name):
    t = open(f'{DIR}/CountData{name}.lean').read()
    c = int(re.search(r'Slab := ⟨a, b, (\d+)⟩', t).group(1))
    polys = {m[1]: [(int(a), int(b.strip('()')), c) for a, b in re.findall(r's (\d+) (\(?-?\d+\)?)', m[2])]
             for m in re.finditer(r'def (k\d+[mp]\d+) : Poly :=\s*\[(.*?)\]', t, re.S)}
    C = dict(zip('A B D T E up down'.split(), map(int, re.search(
        r'A := (\d+), B := (\d+), D := (\d+), T := (\d+), E := (\d+), up := (\d+), down := (\d+)', t).groups())))
    C['ph'] = [dict(polys=[polys[k.strip()] for k in m[1].split(',')], fp=int(m[2]), gp=int(m[3]), fm=int(m[4]), gm=int(m[5]))
               for m in re.finditer(r'def phase\d+ : Phase :=\s*⟨⟨.*?⟩,\s*\[(.*?)\],\s*(\d+), (\d+), (\d+), (\d+)⟩', t, re.S)]
    return C


# the checkers of Hull.lean and SizeCheck.lean
cross = lambda s, t: abs(s[0] * t[1] - s[1] * t[0])
pair = lambda s, t, w: cross(w, t) * s[2] + cross(s, w) * t[2] <= cross(s, t) * w[2] and cross(s, t) > 0
implies = lambda P, w: any(pair(P[i], P[(i + 1) % len(P)], w) for i in range(len(P)))


def excludes(C, p, u, v, d):
    def tail(S, G, s, g):
        m = 0
        for k in range(10, -1, -1):
            if not S * d * C['down']**(m + 2**k - 1) < s * C['T'] * C['E']**(m + 2**k - 1): m += 2**k
        return S * C['down']**m * d < s * C['T'] * C['E']**m and (m == 0 or G * C['up']**(m - 1) * d < g * C['T'] * C['E']**(m - 1))
    corner = lambda P, sg: any(sg * s[0] * s[1] >= 0 and s[2] * d < abs(s[0]) * u + abs(s[1]) * v for s in P)
    return tail(p['gp'], p['fp'], v, u) and tail(p['fm'], p['gm'], u, v) and all(
        corner(P, 1) and corner(P, -1) or implies(P, (d, 0, u - 1)) or implies(P, (0, d, v - 1)) for P in p['polys'])


def narrow(C, p, u, d):
    return p['gp'] * d < u * C['T'] and p['fm'] * d < u * C['T'] and all(
        implies(P, (0, d, u - 1) if i >= C['D'] else (d, 0, u - 1)) for i, P in enumerate(p['polys']))


def least(ok, hi, lo=-1):
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if ok(m) else (m, hi)
    return hi


def table(rule, N, b, passes):
    C = load(RULES[rule][0]); d, e = COLUMN[rule]; rows = []
    for n in range(N, N * passes + 1, N):
        p, A, B = C['ph'][n % len(C['ph'])], C['A']**n, C['B']**n
        rows.append((least(lambda k: excludes(C, p, A << k, A, B << b) and excludes(C, p, A, A << k, B << b), b, 0),
                     least(lambda k: narrow(C, p, A << k, B << b), b + 1), least(lambda k: narrow(C, p, A * d << k, B * e << n), n + 1)))
    return [list(x) for x in zip(*rows)]


def wrap(items, lead):
    out, cur = [], lead + '['
    for i, t in enumerate(items):
        t += ', ' if i + 1 < len(items) else ']'
        if len(cur) + len(t) > 110 and cur.strip() != '[': out.append(cur.rstrip()); cur = lead + ' '
        cur += t
    return '\n'.join(out + [cur])


name = lambda rule, N, b: f'{rule}{N}x{b}'
limbs = lambda W, k: k // W + 1


def savings(what, rule, N, b, P, W, K, full, pairs):
    """Products of a limb of W bits by a matrix entry; turn i applies matrix i - 1, scaled to 2^K, to the numbers after i - 2
    passes.  pairs: two products go together, so one falls away only with its neighbour: 1, a lane for each number; 2, for each row."""
    L, S, Co = ([x] + t for x, t in zip((b, b, 0), table(rule, N, b, P)))
    w = lambda bits: min(full, -(-bits // W))
    two = lambda ll, sl, ls, ss: (ll + sl + ls + ss, 2 * (max(ll, ss) + max(sl, ls)), 2 * (max(ll, ls) + max(sl, ss)))[pairs]
    fg, de = [0] * 4, [(4 if pairs else 2) * full] * 3
    for i in range(1, P + 1):
        a, o = max(i - 2, 0), i - 1
        rest = N * (P - o) + (30 if N == 60 else 32)
        Li, Si, Lo, So = w(L[a] + 1), w(S[a] + 1), w(min(L[o] + 1, rest) + K), w(min(S[o] + 1, rest) + K)
        for k, x in enumerate((4 * full, 4 * min(w(rest + N), w(rest + K)), 4 * min(Li, Lo),
                               two(min(Li, Lo), min(Si, Lo), min(Li, So), min(Si, So)))): fg[k] += x
        l, s, so = w(K * a + 2), w(Co[a] + (K - N) * a + 1), w(Co[o] + (K - N) * o + 1)
        for k, x in enumerate((4 * full, 4 * l, two(l, s, min(l, so), s)) if o <= b // K else [4 * full] * 3): de[k] += x
    less = lambda v: ' | '.join([str(v[0])] + [f'{round(100 * (v[0] - x) / v[0])}%' for x in v[1:]])
    print(f'| {what} | P-{b} | {less(fg)} | {less(de)} |')
    return fg, de


def main():
    cmd = sys.argv[1]
    if cmd == 'tables':
        for rule, N, b, P in TABLES:
            L, S, Co = table(rule, N, b, P)
            print(f'def {name(rule, N, b)} : Sizes where\n  bits := {b}\n  N := {N}')
            for k, v in (('long', L), ('short', S), ('co', Co)): print(f'  {k} :=\n' + wrap([str(x) for x in v], '    '))
            print()
    elif cmd == 'limbs':
        for rule, N, b, P in TABLES:
            L, S, Co = table(rule, N, b, P)
            for W in 64, 60, 51, 50, 30: print(name(rule, N, b), W, [limbs(W, k) for k in L], [limbs(W, k) for k in S])
    elif cmd == 'savings':
        print('| update | curve | f, g now | by steps left | one width | long and short | d, e now | undivided at first | and long and short |\n|-|-|-|-|-|-|-|-|-|')
        for x in [
            ('portable', 'half', 60, 384, 15, 60, 60, 7, 0), ('portable', 'half', 60, 521, 20, 60, 60, 9, 0), ('ADX', 'half', 52, 384, 17, 64, 56, 6, 0),
            ('ADX, pair in words', 'half', 50, 521, 24, 64, 56, 9, 0), ('pair in words', 'half', 50, 384, 18, 64, 56, 6, 0),
            ('IFMA-128', 'three', 51, 384, 20, 51, 51, 8, 1), ('IFMA-128', 'three', 51, 521, 27, 51, 51, 11, 1),
            ('pair with IFMA', 'half', 50, 384, 18, 50, 50, 8, 1), ('pair with IFMA', 'half', 50, 521, 24, 50, 50, 11, 1),
            ('NEON', 'three', 60, 384, 17, 30, 60, 13, 2), ('NEON', 'three', 60, 521, 23, 30, 60, 18, 2),
            ('30 bits, if in pairs', 'half', 52, 384, 17, 30, 60, 13, 1), ('30 bits, if in pairs', 'three', 51, 521, 27, 30, 60, 18, 1),
            ('doubles, if in pairs', 'fifty', 50, 521, 28, 50, 50, 11, 1)]: savings(*x)


if __name__ == '__main__': main()
