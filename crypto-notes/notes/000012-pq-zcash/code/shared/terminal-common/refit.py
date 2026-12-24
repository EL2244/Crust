#!/usr/bin/env python3
# refit.py shape counts > shape
# Fits a shape to a program. The file counts holds the first line that the program's compiler prints. The grid, the
# first level's length, agreement and last threshold, and the lengths of the tag levels follow the counts; the list
# size L, the bits of each round and all other parameters stay, unless the first level needs more rows. The loader
# certifies the result.
import itertools
import sys
from math import ceil, lgamma, log, log2, prod


def expand(text):
    out = []
    for part in text.split(','):
        value, _, count = part.partition('x')
        out += [int(value)] * int(count or 1)
    return out


def log_binomial(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def fit_grid(ai, ab, calls, products, tagged):
    "the given digits if they hold the program, else the cheapest grid with as many digits"
    adders = 336 if tagged else 448
    step = 12 if (prod(ai) - adders) % 12 == 0 else 1  # the verifier is faster when look-ups start at whole blocks

    def fits(x, y):
        free = prod(x) - adders
        return 0 < free <= 500 and free % step == 0 and prod(y) >= calls and free * prod(y) > products

    def cost(digits):  # Keccak calls that hide the digits' messages
        return sum((32 * a - 24) // 136 + 1 if tagged else ceil((48 * a - 80) / 128) for a in digits)

    def near(digits):
        return {tuple(sorted(t)) for t in itertools.product(*(range(max(2, a - 3), a + 5) for a in digits))}

    if fits(ai, ab):
        return ai, ab
    best = min((cost(x + y), prod(x) * prod(y), x, y) for y in near(ab) if calls <= prod(y) <= 1.3 * calls
               for x in ([tuple(ai)] if fits(ai, y) else near(ai)) if fits(x, y))
    return list(best[2]), list(best[3])


def fit_tags(text, words, masked):
    "tag levels A,k,t,j,e,N,B,lg with room for the words, and the number of pads that they take"
    levels = [expand(level) for level in text.split('/')]
    while True:
        n, shown, pads, grown = words, 0, masked * levels[-1][1], False
        for i, level in enumerate(levels):
            rows, k, t, j, e, points, targets, _ = level
            extra = (shown if i == len(levels) - 1 else 0) + (masked * levels[-1][1] if i == 0 else 0)
            need = ceil((n + extra + (rows - 1) * (j - 1 + masked * (t + 1))) / rows)
            if need > k:
                block, scale = 1 << (need - 1).bit_length(), (need + e - 1) / (k + e - 1)
                level[1], level[5], level[6] = need, int(points * scale) // block * block, ceil(targets * scale)
                grown = True
            n, shown, pads = level[1], shown + masked * t, pads + masked * (rows - 1) * (t + 1)
        if not grown:
            return '/'.join(','.join(map(str, level)) for level in levels), pads + shown - masked * levels[-1][2]


def ring_messages(arities):
    count, size, i = 0, 128, 0
    while size > 1:
        half = ceil(size / arities[min(i, len(arities) - 1)])
        count, size, i = count + (size - 1) // half, half, i + 1
    return count


def least_agreement(n, k, size):
    "the least a with a list of at most size at the Johnson bound"
    low, high = int((n * (k - 1)) ** .5), n
    while high - low > 1:
        a = (low + high) // 2
        low, high = (low, a) if a * a > n * (k - 1) and n * (a - k + 1) / (a * a - n * (k - 1)) <= size else (a, high)
    return high


def fit_folds(p, n, k, arities, bits):
    "a0, slack and bound D of Theorem 3' with the least total agreement, at the shape's grinding"
    probes, nu, best = int(p['jnp']), k + sum(arities) - len(arities), None
    room = lambda name: 2 ** (64 - bits) / int(p[name])
    for size, bound in itertools.product((2 ** (x / 8) for x in range(40, 130)), (int(2 ** (x / 8)) for x in range(64, 130))):
        theta = [2 ** (((w + 1) * (128 + log2(size / (bound - w))) + probes * (log2(nu) - 128)) / (i + 1))
                 for i, w in enumerate(arities)]
        left = [((room('thrjf') - sum(theta[i + 1:])) * 2 ** 128 - bound) / (w - 1) - 2 for i, w in enumerate(arities)]
        if sum(theta) < room('thrjp') and min(left) > 1:
            a0, slack = least_agreement(n, k, size), ceil(n / min(left))
            best = min(best or (n,), (a0 + len(arities) * slack, a0, slack, bound))
    return best and best[1:]


def fit_first_level(p, calls, words, copies, arity, bits):
    arities, depth = expand(p['ja']), expand(p['jdep'])
    n, k, a0, slack, q = len(depth) * arity ** depth[0], *(int(p[x]) for x in ('jk', 'ja0', 'jd', 'jq'))
    masked, folds = int(p.get('zk', 0)), len(arities)
    query = lambda a: log2(2 ** (log_binomial(a - 1, q) - log_binomial(n, q)) + 2.0 ** -128 + 2.0 ** -int(p['s']))
    length = lambda: masked * (q + int(p['jnp']) + 3 + ring_messages(expand(p['jra']))) + int(p['jc']) * calls
    last = query(a0 + folds * slack) + log2(int(p['thrjq']))
    rows = copies * (ceil(words / int(p['jc'])) + masked)
    if rows > prod(arities):  # more rows: other arities, and more probes if they need them
        near = itertools.product(*(range(max(2, w - 1), w + 2) for w in arities))
        arities = min((prod(x), max(x), x) for x in near if prod(x) >= rows and x[0] % copies == 0)[2]
        while not (found := fit_folds(p, n, length(), arities, bits)):
            p['jnp'] = int(p['jnp']) + 1
        a0, slack, bound = found
        p.update(ja=','.join(map(str, arities)), js=arities[0] // copies, jd=slack, jD=bound)
    elif length() != k:
        a0 = least_agreement(n, length(), n * (a0 - k + 1) / (a0 * a0 - n * (k - 1)))
    else:
        return
    p.update(jk=length(), ja0=a0, thrjq=int(2 ** (last - query(a0 + folds * slack))))


def main():
    text = open(sys.argv[2]).readline().split()
    count = lambda name: int(text[text.index(name) + 1]) if name in text else 0
    calls, hints, rows, products = map(count, ('calls', 'hints', 'rows', 'products'))
    lists = count('pub') - 1 if 0 < count('pub') <= 129 else 0  # the words that count the list's cover
    lines = open(sys.argv[1]).read().splitlines()
    parse = lambda line: dict(x.split('=') for x in line.split() if '=' in x)
    show = lambda d: ' '.join('%s=%s' % x for x in d.items())
    head = next(i for i, line in enumerate(lines) if not line.startswith('#'))
    g, first = parse(lines[head]), parse(lines[head + 1])
    copies, masked = int(g.get('kc', 1)), int(first.get('zk', 0))
    tagged = 'kl' in g
    ai, ab = fit_grid(expand(g['ai']), expand(g['ab']), calls, products, tagged)
    if tagged:
        g['kl'], pads = fit_tags(g['kl'], copies * count('free'), masked)
        pads += masked * (30 + 2 * copies + sum(2 * a - 2 for a in ai + ab))
    else:
        pads = masked * (61 + 3 * copies + sum(3 * a - 3 for a in ai + ab))
    words = (90 if tagged else 62) + ceil((hints + pads + lists) / calls)
    degree = max(int(g['deg']), copies * (3 * prod(ab) + rows) + lists)
    g.update(nb=calls, nw=2 * words, ai=','.join(map(str, ai)), ab=','.join(map(str, ab)), deg=degree)
    if 'jc' in first:
        fit_first_level(first, calls, words, copies, 2 if tagged else 5, int(g['lam']) + .1)
    lines[head], lines[head + 1] = show(g), 'layer ' + show(first)
    print('\n'.join(lines))


main()
