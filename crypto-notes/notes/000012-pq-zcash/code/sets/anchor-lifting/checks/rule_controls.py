# Symbolic toy of the checks on lift proofs and on the epoch index.
# Ideal hashes are free terms, and an ideal proof exists iff some malicious witness meets the relation.
# Each flag is one check. With all checks on, no event is expected. Each control drops one check and
# searches for an event: MINT (a forged root is accepted) or RESPEND (a note is spent twice).
import itertools

H = lambda *a: ('H',) + a
roots = {i: H('rt', i) for i in range(64)}
FAKE = H('rt', 'forged')


def oct_(n, rt, l):
    ca = H('ac', n, rt, l)
    return dict(rt=rt, l=l, ca=ca, sl=n, ot=H('ot', n), d1=H('af', H('ot', n), ca))


good, bad = oct_('g', roots[3], 3), oct_('b', FAKE, 3)


def line(F, d1, w):
    ot, ca, sl, rt, l, pos = w
    return (
        ('af=d1' not in F or H('af', ot, ca) == d1)
        and ('ac=ca' not in F or H('ac', sl, rt, l) == ca)
        and ('top=word' not in F or roots[pos] == rt)
        and ('l=pos' not in F or l == pos)
    )


def lift(F):
    W = [(o['ot'], o['ca'], p['sl'], p['rt'], p['l'], 3) for o in (good, bad) for p in (good, bad)]
    for rows in (1, 2):
        for decl in itertools.product(range(2), repeat=2):  # octet -> line (bad, good)
            if 'one-octet-a-line' in F and decl[0] == decl[1]:
                continue
            x = {}
            x[decl[0]] = bad['d1']
            x[decl[1]] = good['d1']  # the validator writes in block order
            if 'count<=class' in F and max(x) >= rows:
                continue
            # the list that is actually proved
            for px in itertools.product((good['d1'], bad['d1']), repeat=2):
                if 'proof-holds-x' in F and any(px[k] != d for k, d in x.items()):
                    continue
                for gate in itertools.product((1, 0), repeat=2):
                    if 'gates-from-x' in F and 0 in gate:
                        continue
                    if all(k >= rows or not gate[k] or any(line(F, px[k], w) for w in W) for k in x):
                        return 'MINT'
    return 'none'


def parity(F, wrap):  # in epoch 0, a bundle of odd parity is read as having index -1
    N = set()
    n = 0
    for e, i in ((-1, 1), (0, 0)):
        if 'e>=0' in F and e < 0:
            continue
        nf = ('nf', (e % 1024 if wrap else e) + i)
        if nf not in N:
            N.add(nf)
            n += 1
    return 'RESPEND' if n > 1 else 'none'


for name, f, T in (
    (
        'lift',
        lift,
        ['af=d1', 'ac=ca', 'top=word', 'l=pos', 'one-octet-a-line', 'count<=class', 'gates-from-x', 'proof-holds-x'],
    ),
    ('parity (epoch wraps)', lambda F: parity(F, 1), ['e>=0']),
    ('parity (no wrap)', lambda F: parity(F, 0), ['e>=0']),
):
    print(name, 'all tests:', f(set(T)), 'controls (test omitted):', {t: f(set(T) - {t}) for t in T})
