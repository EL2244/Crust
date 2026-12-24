# A toy ledger with reverse lookup (Sections 2 and 3). Encryption and locks are ideal sealed objects, and F is BLAKE2.
import hashlib, random
from functools import cache

F = lambda *a: int.from_bytes(hashlib.blake2b(repr(a).encode(), digest_size=12).digest(), 'big')
ident = lambda s: F(s, 0)


class Tag:
    """Only chk and handle are public. false_open is what a malformed lock gives up when its target is not met."""

    def __init__(self, s, nu, false_open=None):
        self.chk, self.handle = F(s, 2, nu), F(s, 3, nu)
        self.id, self.target, self.false_open = ident(s), F(s, 1, nu), false_open


table = lambda keys: sorted({(ident(s), s) for s in keys})


def well_built(rows):
    return all(i == ident(s) for i, s in rows) and all(a[0] < b[0] for a, b in zip(rows, rows[1:]))


def rec(rows, tag, nu, use_chk=True, bound=99):
    lo, hi = 0, len(rows)
    for _ in range(bound):
        if lo < hi:
            mid = (lo + hi) // 2
            if rows[mid][0] < tag.id:
                lo = mid + 1
            else:
                hi = mid
    out = F(rows[lo][1], 1, nu) if lo < len(rows) and rows[lo][0] == tag.id else 0
    opened = tag.id if out == tag.target else tag.false_open
    for i, s in rows:
        if i == opened and (not use_chk or tag.chk == F(s, 2, nu)):
            return s


h, T, mu = 4, 16, 2
node_key = lambda k, B, pp=0: F(k, 'node', pp, B)


@cache
def cover(lo, hi, l=h, a=0):
    if lo <= a << l and (a + 1) << l <= hi:
        return [(l, a)]
    return [] if l == 0 else cover(lo, hi, l - 1, 2 * a) + cover(lo, hi, l - 1, 2 * a + 1)


assert max(len(cover(a, b)) for a in range(T) for b in range(T + 1)) <= 2 * h


def versions(birth):
    """All (frontier, expiry, epoch of inclusion) for a note born in this epoch."""
    return [
        (f, x, t)
        for anchor in range(birth, T)
        for f in (anchor - 1, anchor)
        if f >= 0
        for x in range(max(f, anchor), min(f + mu, T))
        for t in range(anchor, x + 1)
    ]


def second_spends(z, t, birth):
    """The later versions that a pointer z lets through, after read steps, when the first was included in epoch t."""
    while z != t and z < T:
        z += 1
    later = [(f, t2) for f, _, t2 in versions(birth) if t2 >= t]
    return sum(z >= f and not (f <= t and t2 < t + mu) for f, t2 in later), len(later)


def double_spends(broken=None):
    """Spend once, move the pointer as far as two fact steps and read steps allow, and try to spend again."""
    bad = total = 0
    k, other = 7, [F('other', i) for i in range(6)]
    for birth in range(1, T - 1):
        for f, x, t in versions(birth):
            nu = f if broken == 'archive by frontier' else x

            @cache
            def not_hit(B, closed):
                l, a = B
                s = node_key(k, B)
                if nu >> l != a or t >= closed:
                    return True
                tables, bound = [table(other + [s])], 3
                if broken == 'key left out':
                    tables = [table(other)]
                if broken == 'rows unsorted':
                    tables = [tables[0][::-1], tables[0][3:] + tables[0][:3]]
                if broken == 'wrong identifier':
                    tables = [sorted(table(other) + [(F('x'), s)])]
                if broken == 'table too large':
                    tables = [table([F('pad', i) for i in range(200)] + [s])]
                assert broken in ('rows unsorted', 'wrong identifier') or all(map(well_built, tables))
                levels = range(h + 1) if broken == 'tag of another level' else [l]
                return any(
                    rec(D, Tag(node_key(k, (j, nu >> j)), nu), nu, bound=bound) is None for D in tables for j in levels
                )

            back, early = (0 if broken == 'no set-back' else mu - 1), broken == 'fact before the node closes'
            zs = {birth}
            for _ in range(2):
                zs |= {
                    c - back
                    for c0 in range(max(zs) + 1)
                    for c in range(c0 + 1, T + 1)
                    if all(not_hit(B, (B[1] + 1 << B[0]) - early) for B in cover(c0, c))
                }
            b, n = second_spends(max(zs), t, birth)
            bad += b
            total += n
    return bad, total


print('double spends with all rules: %d of %d' % double_spends())
for broken in (
    'no set-back',
    'archive by frontier',
    'tag of another level',
    'key left out',
    'rows unsorted',
    'wrong identifier',
    'table too large',
    'fact before the node closes',
):
    print('  %s: %d' % (broken, double_spends(broken)[0]))


def with_parameter_change(by):
    """The parameters change at epoch b. A node's key finds a version if the node holds its expiry and the parameters match."""
    bad = total = 0
    for b in range(2, T - 1):
        for birth in range(1, T - 1):
            for f, x, t in versions(birth):
                pp = {'expiry': x, 'inclusion': t, 'frontier': f}[by] >= b
                zs = {birth}
                for _ in range(3):
                    for c0 in range(max(zs) + 1):
                        for c in range(c0 + 1, T + 1):
                            nodes = [(B, 0) for B in cover(c0, min(c, b))] + [(B, 1) for B in cover(max(c0, b), c)]
                            if not any(x >> l == a and p == pp for (l, a), p in nodes):
                                zs.add(c - mu + 1)
                    z = max(zs)
                    while z != t and z < T:
                        z += 1
                    zs.add(z)
                n_bad, n = second_spends(max(zs), t, birth)
                bad += n_bad
                total += n
    return bad, total


for by in ('expiry', 'inclusion', 'frontier'):
    print('double spends across a change of parameters chosen by %s: %d of %d' % (by, *with_parameter_change(by)))

R = 200
falsely = lambda c: sum(rec(table([i, i + 1]), Tag(-i, 1, ident(i)), 1, use_chk=c) == i for i in range(1, R + 1))
print('notes blocked by a lock that opens falsely, of %d: %d without chk, %d with' % (R, falsely(False), falsely(True)))
crowd = [s for s in range(10, 1200000) if ident(s) >> 86 == ident(5) >> 86][:1023] + [5]
D = table(crowd)
print(
    '%d keys chosen to share a 10-bit bucket: all found in 11 steps of binary search: %s'
    % (len(D), all(rec(D, Tag(s, 3), 3, bound=11) == s for s in crowd))
)
print('a row that copies an identifier is refused:', not well_built(sorted(D + [(ident(5), 9)])))

blob = lambda k, x: [Tag(node_key(k, (l, x >> l)), x) for l in range(h + 1)]
sees = lambda k, lo, hi, x: any(
    x >> l == a and rec(table([node_key(k, (l, a))]), blob(k, x)[l], x) is not None for l, a in cover(lo, hi)
)
print(
    'live versions recognized: %d after requests that end at U, %d after requests that end at U + 1'
    % (
        sum(sees(1, c0, U, x) for U in range(T) for c0 in range(U) for x in range(U, T)),
        sum(sees(1, c0, U + 1, U) for U in range(T) for c0 in range(U)),
    )
)
public = lambda b: {v for t in b for v in (t.chk, t.handle)}
print(
    'public values shared by versions with different expiries:',
    sum(len(public(blob(1, x)) & public(blob(1, y))) for x in range(T) for y in range(x)),
)
print(
    'a request links a dropped and an included version in its range: %d of %d'
    % (sum(sees(k, 0, 8, 1) and sees(k, 0, 8, 5) for k in range(R)), R)
)
chains = [(a, b, c) for a in range(T) for b in range(a + 1, T) for c in range(b + 1, T + 1)]
print(
    'requests for overlapping ranges that share a key: %d of %d'
    % (sum(bool(set(cover(a, b)) & set(cover(b - 1, c))) for a, b, c in chains), len(chains))
)
random.seed(1)
x = [random.getrandbits(1) for _ in range(256)]
D = table([F('K', i + 256 * (1 - b)) for i, b in enumerate(x)])
print(
    'Theorem 2(a): lookup reads every bit of a database:',
    all((rec(D, Tag(F('K', i), j), j) is not None) == x[i] for i in range(256) for j in range(3)),
)
