# The world W of Section 3 as lazily sampled tables, and the schemes of Propositions 25 and 26 in it.
# Circuits are tuples: ('leaf', z), ('either', z0, z1) and ('node', ((C, label, challenge), ...)).
import random


class World:
    def __init__(s, seed):
        s.R, s.T, s.checked = random.Random(seed), {}, set()

    def table(s, *k):
        return s.T.setdefault(k, s.R.getrandbits(128))

    def H(s, x):
        return s.table('H', x)

    def G(s, C, label):
        return s.table('G', C, label)

    def Com(s, C, w, salt):
        return s.table('Com', C, w, salt)

    def Chk(s, C, label, rho, token):
        s.checked.add(token)
        return token == s.table('F', C, label, rho)

    def holds(s, C, w):
        if C[0] == 'node':
            return len(w) == len(C[1]) and all([s.Chk(*child, t) for child, t in zip(C[1], w)])
        return s.H(w) in C[1:]

    def Rsp(s, C, w, salt, rho):
        return s.table('F', C, s.Com(C, w, salt), rho) if s.holds(C, w) else None

    def forge(s, C, challenge):
        """One call of Brk: fake a label for C, compute challenge(C, label), which may not use G, and call F."""
        label = s.table('Fake', C)
        return label, s.table('F', C, label, challenge(C, label))

    # The add-on of Proposition 26
    def Seal(s, C, w, r):
        c = s.table('E', C, w, r)
        s.T['D', c] = (C, w)
        return c

    def Lab(s, c, salt):
        return s.Com(*s.T['D', c], s.table('S', c, salt))

    def Tok(s, c, salt, rho):
        return s.Rsp(*s.T['D', c], s.table('S', c, salt), rho)


def release(W, challenge=None):
    u = W.R.getrandbits(128)
    C = ('leaf', W.H(u))
    label = W.Com(C, u, salt := W.R.getrandbits(128))
    return C, label, W.Rsp(C, u, salt, (challenge or W.G)(C, label))


def shape(rule, leaves, bit=127):
    """The tree on a sorted list of (circuit, label), as nested tuples of positions."""
    idx = list(range(len(leaves)))

    def split(ix, bit):
        if len(ix) == 1:
            return ix[0]
        while len({leaves[i][1] >> bit & 1 for i in ix}) == 1:
            bit -= 1
        return tuple(split([i for i in ix if leaves[i][1] >> bit & 1 == b], bit - 1) for b in (0, 1))

    return idx[0] if len(idx) == 1 else tuple(idx) if rule == 'flat' else split(idx, bit)


def build(W, rule, releases, given, challenge, salt=0):
    """Prove the tree, taking from 'given' every node that it holds. Returns the root and all nodes."""
    rel, nodes = sorted(releases, key=lambda o: o[1]), {}

    def circuit(t, labels):
        if isinstance(t, int):
            return rel[t][:2]
        C = ('node', tuple((c, l, challenge(c, l)) for c, l in (circuit(k, labels) for k in t)))
        return C, labels(C, t)

    def prove(C, t):
        if C not in given:
            w = tuple(rel[k][2] if isinstance(k, int) else nodes[c][1] for k, (c, _, _) in zip(t, C[1]))
            label = W.Com(C, w, salt)
            nodes[C] = label, W.Rsp(C, w, salt, challenge(C, label))
        else:
            nodes[C] = given[C]
        return nodes[C][0]

    t = shape(rule, rel)
    C, label = circuit(t, prove)
    return (C, label, rel[0][2] if isinstance(t, int) else nodes[C][1]), nodes


def block(W, rule, releases, given, challenge):
    root, nodes = build(W, rule, releases, given, challenge)
    return tuple(sorted((o[:2] for o in releases), key=lambda o: o[1])), tuple(l for l, _ in nodes.values()), root[2]


def validate(W, rule, B, challenge):
    leaves, labels, token = B
    it = iter(labels)

    def up(t):
        if isinstance(t, int):
            return leaves[t]
        return ('node', tuple((c, l, challenge(c, l)) for c, l in [up(k) for k in t])), next(it)

    C, label = up(shape(rule, leaves))
    return W.Chk(C, label, challenge(C, label), token)


print('Proposition 25: blocks made from the message of a merger, against blocks made without it; 20 pools of 256')
for name, rule, salt in (
    ('flat', 'flat', 0),
    ('trie', 'trie', 0),
    ('control: trie, the merger salts its nodes', 'trie', 1),
):
    for p in (1 / 16, 1 / 2, 0.9):
        same = ok = again = members = 0
        for seed in range(20):
            W = World(seed)
            pool = [release(W) for _ in range(256)]
            batch = W.R.sample(pool, round(p * 256))
            # a flat merger proves nothing
            sent = build(W, rule, batch, {}, W.G, salt)[1] if rule == 'trie' else {}
            W.checked.clear()
            B = block(W, rule, pool, sent, W.G)
            again += sum(o[2] in W.checked for o in batch)
            members += len(batch)
            b = W.R.choice(batch)
            for kept in (pool, [b], [o for o in batch if o != b]):  # merge; cuts of Theorems 13 and 15
                B = block(W, rule, kept, sent, W.G)
                same += B == block(W, rule, kept, {}, W.G)
                ok += validate(W, rule, B, W.G)
        print(
            f'  {name}, p {p:.3f}: equal {same}/60, accepted {ok}/60, own tokens checked again in the merge {again/members:.2f}'
        )

print('A block that holds a statement with no witness, made with Brk; 100 tries')
for name in ('challenges from G', 'control: challenges from H'):
    won = 0
    for seed in range(100):
        W = World(seed)
        byH = lambda C, l: W.H((C, l))
        C = ('leaf', W.H('the key of somebody else'))
        challenge = byH if name.startswith('control') else W.G
        pool = [(C, *W.forge(C, byH))] + [release(W, challenge) for _ in range(3)]
        won += validate(W, 'trie', block(W, 'trie', pool, {}, challenge), challenge)
    print(f'  {name}: accepted {won}')

W = World(0)
pool = [release(W) for _ in range(2)]
C = ('node', tuple((c, l, W.G(c, l)) for c, l, _ in pool))
w = tuple(t for _, _, t in pool)
assert [W.holds(C, x) for x in ((), w[:1], w, w + w[:1])] == [False, False, True, False]  # one token for each child

print('Proposition 26: sealed witnesses; the maker tests the block against 1000 labels of its own; 100 tries')
ok = seen = 0
for seed in range(100):
    W = World(seed)
    w = [W.R.getrandbits(128) for _ in (0, 1)]
    C = ('either', W.H(w[0]), W.H(w[1]))
    c = W.Seal(C, w[seed % 2], W.R.getrandbits(128))
    label = W.Lab(c, s := W.R.getrandbits(128))
    ok += W.Chk(C, label, W.G(C, label), W.Tok(c, s, W.G(C, label)))
    seen += label in {W.Lab(c, W.R.getrandbits(128)) for _ in range(1000)}
print(f'  accepted {ok}, recognized {seen}')
