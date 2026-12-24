# counter_census.py c.1 c.2 .. : shows that no call of a circuit has a counter with the oracle's prefix, top ten bits 4.
# The script writes words as sums of constants times bits, using only what the constraints force:
#   - f (f + d) = 0 and f f = f make f a multiple of a bit;
#   - a product of two short sums of bits is a sum of bits;
#   - an AND with a constant is a sum of bits;
#   - linear constraints on few words are solved.
# With -c before a single file, it prints instead a certificate for cenOk, the Lean form of this test. To this end a form
# records, under keys that are pairs, the constraints and the facts that it came from.
# A counter is settled if its bits reach only the low 32 places, so that its high half is a constant.
import collections, struct, sys


def mul(a, b):  # in K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)
    r = 0
    while b:
        t = b & -b
        r ^= a * t
        b ^= t
    while r >> 64:
        h = r >> 64
        r = r & (1 << 64) - 1 ^ h ^ h << 1 ^ h << 3 ^ h << 4
    return r


def inv(a):
    u, v, x, y = a, 1 << 64 | 27, 1, 0
    while u != 1:
        j = u.bit_length() - v.bit_length()
        if j < 0:
            u, v, x, y, j = v, u, y, x, -j
        u ^= v << j
        x ^= y << j
    return mul(x, 1)


def add(f, g, c=1):  # f += c g, on forms {column or bit: coefficient}; bits are negative
    for k, v in g.items():
        x = f.get(k, 0) ^ mul(v, c)
        if x:
            f[k] = x
        else:
            f.pop(k, 0)
    return f


def read(path):
    b = open(path, 'rb').read()
    c = struct.unpack('<%dQ' % (len(b) // 8), b)
    lists, p = [], 8
    for _ in range(64):
        rows, entries = c[p:p + 2]
        ends = (0,) + c[p + 2:p + 2 + rows]
        p += 2 + rows
        lists.append([c[p + 4 * ends[i]:p + 4 * ends[i + 1]] for i in range(rows)])
        p += 4 * entries
    assert p == len(c)
    for half in (0, 32):  # the matrices of one constraint have equal lengths, and no others are used
        size = lambda *q: {len(lists[half + i]) for i in q}
        assert len(size(0, 1, 2)) == len(size(8, *range(16, 32))) == 1 and size(4, 5, 6, 7, *range(9, 16)) == {0}
    return c[:8], lists


COUNTER, FLAGS, OUTPUT, X, Y, AND = 166, 167, range(184, 188), 188, 189, 192
PLACES = ((0,), (1,), (2,), (0, 1), (1, 2))  # y^e modulo y^3 + y + 1


steps = ['0 ; 168 1 ; 0 1 ;']  # the certificate; fact 0 is that 1 is a multiple of 1


def census(head, lists, copy):
    one, first_copied = head[1] << 8 | 168, head[5]

    def number(q, i):  # the number of a row in the whole matrix
        n = len(lists[q])
        return i << head[4] | copy if i < n else (n << head[4]) + i - n

    def step(kind, form, arguments, source, constant=True):
        """Adds a fact: the value of form lies in a span. source is a reduced form, whose pairs give the proof, unless it is marked as having none."""
        if any(type(k) is tuple and k[0] == 'none' for k in source):
            return 'none', 0
        facts = [(k[1], c) for k, c in source.items() if type(k) is tuple and k[0] == 'fact']
        facts += [(0, source[one])] if constant and one in source else []
        rows = [(*k, c) for k, c in source.items() if type(k) is tuple and k[0] != 'fact']
        text = lambda l: ' '.join(str(x) for e in l for x in e)
        steps.append('%d ; %s ; %s ; %s' % (kind, text((x - (head[1] << 8), c) for x, c in form),
                                            text(arguments if kind != 2 else facts), text(rows)))
        return 'fact', len(steps) - 1

    def matrix(q):  # the rows outside the copies are taken with copy 0
        shift = lambda x: x + (copy << 8 if x >> 8 >= first_copied else 0)
        rows = [[(shift(r[i]), r[i + 1:i + 4]) for i in range(0, len(r), 4)] for r in lists[q]]
        if copy == 0:
            rows += [[(r[i], r[i + 1:i + 4]) for i in range(0, len(r), 4)] for r in lists[q + 32]]
        return [[{x: f[j] for x, f in r if f[j]} for j in range(3)] for r in rows]

    M = {q: matrix(q) for q in (0, 1, 2, 3, 8, *range(16, 32))}
    used = {x for q in M for r in M[q] for f in r for x in f}
    row = lambda q, i: M[q][i] if i < len(M[q]) else [{}, {}, {}]
    linear = [{**f, (4 * number(3, i) + 2, t): 1} for i, r in enumerate(M[3]) for t, f in enumerate(r) if f]
    products = []  # (pairs of factors, right side, source), one for each coordinate of a constraint
    for pairs, right in (([(0, 1)], 2), ([(16 + i, 24 + i) for i in range(8)], 8)):
        for i in range(max(len(M[q]) for q in (*pairs[0], right))):
            terms = [collections.Counter() for _ in range(3)]
            for qa, qb in pairs:
                a, b = row(qa, i), row(qb, i)
                for u in range(3):
                    for v in range(3):
                        if a[u] and b[v]:
                            key = frozenset((frozenset(a[u].items()), frozenset(b[v].items())))
                            for t in PLACES[u + v]:
                                terms[t][key] += 1
            terms = [{k for k, n in t.items() if n % 2} for t in terms]
            c = row(right, i)
            source = [{(4 * number(2, i) if right == 2 else 2 * number(8, i) + 1, t): 1} for t in range(3)]
            if terms[1] and terms[1] < terms[2]:  # as in a square
                terms[2], c = terms[2] - terms[1], [c[0], c[1], add(dict(c[2]), c[1])]
                source[2].update(source[1])
            for t in range(3):
                products.append(([[dict(f) for f in (*k, *k)[:2]] for k in terms[t]], c[t], source[t]))

    solved, bits = {}, [0]

    def new_bit():
        bits[0] -= 1
        return bits[0]

    def reduce(f):
        out = {}
        for x, c in f.items():
            if x in solved:
                solved[x] = reduce(solved[x])
                add(out, solved[x], c)
            else:
                add(out, {x: c})
        return out

    values = lambda f: {k: v for k, v in f.items() if type(k) is int}
    words = lambda f: [k for k in values(f) if k >= 0 and k != one]

    def solve(f, most):
        f = reduce(f)
        w = words(f)
        if not w or len(w) > most or len(values(f)) > 80:
            return not w
        x = max(w, key=lambda k: (k & 255 != COUNTER, k))
        solved[x] = add({}, f, inv(f.pop(x)))
        return True

    rest = []
    for pairs, c, source in products:
        a = pairs[0][0] if len(pairs) == 1 else None
        if not pairs:
            linear.append({**c, **source})
        elif a == pairs[0][1] == c:
            linear.append({**a, new_bit(): 1, step(0, a.items(), [(0, 1)], source): 1})
        elif a and not c and list(d := add(dict(a), pairs[0][1])) == [one]:
            linear.append({**a, new_bit(): d[one], step(0, a.items(), [(0, d[one])], source): 1})
        else:
            rest.append((pairs, c, source))
    adders = {x for x in used if x & 255 == AND and head[3] <= 42 and x >> 8 > head[1]}
    # a call counts if the constraints read its flags or its output
    read = (FLAGS, *OUTPUT, *(range(190, 194) if head[3] > 42 else ()))  # a wide block has four more output words
    counters = {x & ~255 | FLAGS for x in used if x & 255 in read and x >> 8 != head[1]}

    def high(x):  # the high half of the counter of the call with flags x, or None
        f = reduce({x - 1: 1})
        if x - 1 in used and not words(f) and all(v >> 32 == 0 for k, v in values(f).items() if k != one):
            return f.get(one, 0) >> 32

    live = lambda: [x for x in counters if values(reduce({x: 1}))]
    for most in (2, 2, 2, 4, 4, 4, 4):
        if most > 2 and all(high(x) is not None for x in live()):
            break
        linear = [f for f in linear if not solve(f, most)]
        keep = []
        for pairs, c, source in rest:
            factors = [(reduce(a), reduce(b)) for a, b in pairs]
            if any(words(a) or words(b) or len(values(a)) * len(values(b)) > 16 for a, b in factors):
                keep.append((pairs, c, source))
                continue
            f = dict(c)
            for a, b in factors:
                for k, u in values(a).items():
                    for l, v in values(b).items():
                        add(f, {new_bit() if k != one or l != one else one: mul(u, v)})
            facts = [step(2, x.items(), [], y) for x, y in zip(pairs[0], factors[0])]
            whole = len(pairs) == 1 and ('none', 0) not in facts and one not in values(factors[0][0]) & values(factors[0][1]).keys()
            f[step(1, c.items(), [(i, 0) for _, i in facts], source) if whole else ('none', 0)] = 1
            linear.append(f)
        rest = keep
        for x in sorted(adders):
            for mask, other in ((x - AND + X, x - AND + Y), (x - AND + Y, x - AND + X)):
                source = reduce({mask: 1})
                if x in adders and set(values(source)) <= {one} and mask in used:
                    m = source.get(one, 0)
                    adders.remove(x)
                    side = [(2 * ((x >> 8) - head[1]) + (mask > other), m)]
                    if bin(m).count('1') < 33:
                        f = {x: 1, **{new_bit(): 1 << i for i in range(64) if m >> i & 1}, step(3, [], side, source): 1}
                    else:  # X and Y = X + (X and not Y)
                        f = {x: 1, other: 1, **{new_bit(): 1 << i for i in range(64) if ~m >> i & 1}, step(4, [], side, source): 1}
                    linear.append(f)
    def like_ours(x):  # length 64 and flags 27, as in every call of the oracle
        f, mask = reduce({x: 1}), 0xFF << 32 | 0xFF
        return not words(f) and all(v & mask == (27 << 32 | 64 if k == one else 0) for k, v in values(f).items())

    def fact(x):  # on the counter of a live call, or on the flags of a call that is off
        f = reduce({x: 1})
        return step(2, [(x, 1), (one, f.get(one, 0))], [], f, False)

    on = set(live())
    flags = [x for x in used if x & 255 == FLAGS]
    proofs = {x >> 8: fact(x if x not in on else x - 1) for x in flags if x not in on or high(x) is not None}
    return {x >> 8: (high(x), like_ours(x)) for x in on}, proofs, {x >> 8 for x in flags}


ok, certify = True, sys.argv[1:2] == ['-c']
if not sys.argv[1 + certify:]:
    sys.exit('usage: counter_census.py [-c] circuit..')
for path in sys.argv[1 + certify:]:
    head, lists = read(path)
    calls, facts, read_flags = {}, {}, set()
    for copy in range(1 << head[4]):
        found, proofs, flags = census(head, lists, copy)
        read_flags |= flags
        facts.update((b, i) for b, (kind, i) in proofs.items() if kind == 'fact')
        for block, h in found.items():
            if calls.get(block, (None,))[0] is None:
                calls[block] = h
    if certify:
        blocks = head[7] - head[1]
        print(blocks, blocks if head[3] <= 42 else 0)
        print(*['idle %d' % j for j in range(blocks) if j + head[1] not in read_flags], sep='\n')
        print(*['call %d %d' % (b - head[1], i) for b, i in facts.items()], sep='\n')
        print(*['step ' + x for x in steps], sep='\n')
        sys.exit()
    prefixes = sorted({h >> 22 for h, _ in calls.values() if h is not None})
    unsettled = sum(h is None for h, _ in calls.values())
    ok &= not unsettled and 4 not in prefixes
    print('circuit %d: calls %d, with our length and flags %d, unsettled %d, top ten bits %s' % (
        head[0], len(calls), sum(x for _, x in calls.values()), unsettled, ' '.join(map(str, prefixes))))
print('tag 4 free' if ok else 'NOT SHOWN')
sys.exit(not ok)
