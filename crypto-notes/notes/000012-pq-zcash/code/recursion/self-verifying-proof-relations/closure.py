"""Everything that small models of the relations can output, with hashes as free symbols."""

import itertools

# Part 1: null, sgx, rl, mg and mv. An output is a pair (word, anchor), and a word has at most two leaves.
# Anchor a0 lifts to a1, and b is unrelated to both. D0 is proved at a0, D1 at b, and Dx nowhere.
# The quorum is two. The message of f0 has two signatures, and that of f1 has one.
lift = {('a0', 'a1')}
A = ['0', 'a0', 'a1', 'b']
sig = {'m0': {0, 1}, 'm1': {0}}
F = {'f0': 'm0', 'f1': 'm1'}
# what a prover may write in a free word
LEAVES = [('0',)] + [('D', d) for d in ('D0', 'D1', 'Dx')] + [('f', f) for f in F]


def below(y, e):  # the picks of depth e in y
    yield y
    if e and y[0] in ('sn', 'ls'):
        for c in y[1:]:
            yield from below(c, e - 1)


size = lambda y: 1 if y[0] not in ('sn', 'ls') else size(y[1]) + size(y[2])


def checks(x, k):  # the states (n, seats, message) after k signature checks on the word x
    st = {(2, frozenset(), m) for m in sig} | ({x[1:]} if x[0] == 'ok' else set())
    for _ in range(k):
        st |= {(n - 1, u | {p}, m) for n, u, m in st if n >= 1 for p in sig[m] - u}
    return st


join = lambda bit, u0, u1: ('sn', u0, u1) if bit else u0


def rl(P, drop):  # the words that rl, on two groups, makes from the picks P
    fs = {
        f for x in P for n, _, m in checks(x, 1) for f in F if (n == 0 or drop == 'n0') and (F[f] == m or drop == 'msg')
    }
    new = lambda u: [u] + [('sn', u, ('f', f)) for f in fs]
    W = P | set(LEAVES)
    for u0, u1, bit_in, bit_out in itertools.product(W, W, (0, 1), (0, 1)):
        if join(bit_in, u0, u1) in P and (bit_in == bit_out or drop == 'samejoin'):
            for v0 in new(u0) + [('f', f) for f in fs]:
                for v1 in new(u1):
                    yield join(bit_out, v0, v1)


def closure(drop):  # drop names the condition that is left out, if any
    # spends and null
    O = {(('D', 'D0'), 'a0'), (('D', 'D1'), 'b')} | {(('ok',) + s, '0') for s in checks(('0',), 2)}
    opens = lambda o, a: o[1] in (a, '0') or (o[1], a) in lift or drop == 'anchor'
    while True:
        N = set()
        for a in A:
            Y = {o[0] for o in O if opens(o, a)}
            for y in Y:
                N.add((y, a))
                P = set(below(y, 5))
                # mv
                N |= (
                    {(p, a) for p in P}
                    | {(('0',), a)}
                    | {(('ls', ('0',), p), a) for p in P if size(p) < 2}
                    | {(('ls', p, q), a) for p in P for q in P if size(p) + size(q) < 3}
                )
                N |= {(w, a) for w in rl(P, drop) if size(w) < 3}  # rl
            Y1 = [y for y in Y if size(y) == 1]
            N |= {(('sn', y, z), a) for y in Y1 for z in Y1}  # mg
        N |= {(('ok',) + s, '0') for o in O if o[0][0] == 'ok' for s in checks(o[0], 1)}  # sgx
        if N <= O:
            return O
        O |= N


for drop in (None, 'anchor', 'n0', 'msg', 'samejoin'):
    O = closure(drop)
    L = {(w[1], a) for y, a in O for w in below(y, 9) if w[0] in ('D', 'f')}
    print(
        drop or 'nothing dropped',
        len(O),
        'outputs; leaves at a1:',
        sorted(w for w, a in L if a == 'a1'),
        'at 0:',
        sorted(w for w, a in L if a == '0'),
    )

# Part 2: the facts that hs, hv, up and bd can reach at a real anchor of epoch 4.
# The nullifier of key k1 appears in epoch 2, and no nullifier of k0 appears in epochs 0 to 3.
spent = {('k1', 2)}
K = ['k0', 'k1']


def facts(free, gap):  # free: bd may change its key between lanes; gap: the epochs that up may skip
    # hs, at this anchor or an earlier one
    un = {(l, e, k) for e in range(5) for l in range(e + 1) for k in K if all((k, w) not in spent for w in range(l, e))}
    # hv, on any absent words
    sg = {
        (l, 4, c)
        for l in range(5)
        for c in itertools.product(K, repeat=4 - l)
        if all((k, 3 - i) not in spent for i, k in enumerate(c))
    }
    for l, e, c in sg:  # bd, with two lanes
        for j in range(len(c) + 1):
            for k in K:
                for k2 in (K if free else [k]):
                    if c == (k,) * j + (k2,) * (len(c) - j):
                        un.add((l, e, k2))
    while True:  # up
        n = {(l, e2, k) for l, e, k in un for l2, e2, k2 in un if k == k2 and l2 <= e + gap}
        if n <= un:
            return sorted(f for f in un if any((f[2], w) in spent for w in range(f[0], f[1])))
        un |= n


print(
    'false facts:',
    facts(0, 0),
    'bd with a free key (control)',
    facts(1, 0),
    'up with a gap of 1 (control)',
    facts(0, 1)[:2],
)
