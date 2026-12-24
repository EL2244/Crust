"""Count the steps of the recursive module's operations. Hashes are free symbols.
Each plan supplies the witnesses of its steps, and mg and mv test them against
their relations before they return a proof."""

import random
from collections import namedtuple

WALK, PICKS, DEPTH = 912, 16, 5
# height: steps on the longest path below
Proof = namedtuple("Proof", "circuit word anchor height", defaults=[0])
names, opening = {}, {}
steps = 0


def H(tag, left, right):
    """A hash: equal inputs get equal numbers, and nothing else does. The word 0 has no preimage."""
    x = names.setdefault((tag, left, right), len(names) + 1)
    opening[x] = (tag, left, right)
    return x


sn = lambda a, b: H("sn", a, b)
ls = lambda a, b: H("ls", a, b)


def chain(words, start=0):
    for w in words:
        start = ls(start, w)
    return start


def tree(words):
    while len(words) > 1:
        words = [sn(*words[i : i + 2]) if i + 1 < len(words) else words[i] for i in range(0, len(words), 2)]
    return words[0]


def step(circuit, word, anchor, *children):
    global steps
    steps += 1
    return Proof(circuit, word, anchor, 1 + max((x.height for x in children), default=0))


def lifts(child, anchor):
    """The child's anchor is this one, is 0, or lies in the span of this one."""
    return child.anchor in (0, anchor, anchor - 1)


def below(v, u, depth=DEPTH):
    if v == u:
        return True
    tag, left, right = opening.get(u, (None, 0, 0))
    return depth > 0 and tag in ("sn", "ls") and (below(v, left, depth - 1) or below(v, right, depth - 1))


def mg(x, y, anchor, join=True):
    assert lifts(x, anchor) and lifts(y, anchor)
    return step("mg", sn(x.word, y.word) if join else x.word, anchor, x, y)


def mv(x, anchor, out, a, b=None, more=(), walk=(), end="a"):
    """Picks a, b and more; a walk of (take off a, take off b, keep); what is left of out is 0, a or b."""
    assert lifts(x, anchor) and len(more) <= PICKS and len(walk) <= WALK
    assert all(below(v, x.word) for v in (a, *more)) and (b is None or below(b, x.word))
    b, y = chain(more, b or 0), out
    for pop_a, pop_b, keep in walk:
        v = None
        if pop_a:
            tag, a, v = opening[a]
            assert tag == "ls"
        if pop_b:
            tag, b, w = opening[b]
            assert tag == "ls" and (v is None or (a, v) == (b, w))  # both at once only if they are equal
            v = w
        if keep:
            tag, y, w = opening[y]
            assert pop_a != pop_b and tag == "ls" and w == v
    assert y == {"0": 0, "a": a, "b": b}[end]
    return step("mv", out, anchor, x)


def join(proofs, anchor):
    while len(proofs) > 1:
        proofs = [
            mg(*proofs[i : i + 2], anchor) if i + 1 < len(proofs) else proofs[i] for i in range(0, len(proofs), 2)
        ]
    return proofs[0]


# The plans. A list of bundles is a sorted list of words, and p is a proof of its chain.


def bundle(name, groups, signers, anchor):
    """Returns the proof and the number of steps before the approval."""
    V = [step("pay", H("V", name, j), anchor) for j in range(groups)]
    if signers > 2:
        for i in range(signers - 2):  # null, then sgx; all groups share the last of them
            step("sgx" if i else "null", 0, 0)
    S = [step("sig" if signers <= 2 else "sgt", H("S", name, j), 0) for j in range(groups)]
    p = join([x for pair in zip(V, S) for x in pair], anchor)
    assert p.circuit == "mg" and p.word == tree([x.word for pair in zip(V, S) for x in pair])
    return p, groups


def cut(p, words, keep):
    """A proof of the chain of the words in keep."""
    first = next((i for i, w in enumerate(words) if w not in keep), len(words))
    out = chain([w for w in words if w in keep])
    if len(words) - first <= WALK:
        return mv(p, p.anchor, out, p.word, walk=[(1, 0, w in keep) for w in reversed(words[first:])])
    head, tail = words[:-WALK], words[-WALK:]
    q = cut(mv(p, p.anchor, chain(head), p.word, walk=WALK * [(1, 0, 0)]), head, keep)
    if not keep & set(tail):
        return q
    return mv(
        mg(q, p, p.anchor), p.anchor, out, p.word, q.word, walk=[(1, 0, w in keep) for w in reversed(tail)], end="b"
    )


def single(p, words, w):
    """A proof of one bundle, from mg."""
    i = words.index(w) + 1
    while len(words) - i >= DEPTH:
        drop = min(WALK, len(words) - i)
        words = words[:-drop]
        p = mv(p, p.anchor, chain(words), p.word, walk=drop * [(1, 0, 0)])
    p = mv(p, p.anchor, w, w)
    return mg(p, p, p.anchor, join=False)


def unwind(A, B, keep, n):
    """The first n steps of the walk over both lists from their ends, and what is left of them."""
    A, B, walk = list(A), list(B), []
    while len(walk) < n and (A or B):
        if A and B and A[-1] == B[-1]:  # a word in both lists: drop one copy first
            if len(walk) + 2 > n:
                break
            w = A.pop()
            B.pop()
            walk += [(0, 1, 0), (1, 0, w in keep)]
        elif not B or (A and order[A[-1]] > order[B[-1]]):
            walk.append((1, 0, A.pop() in keep))
        else:
            walk.append((0, 1, B.pop() in keep))
        if not B and keep >= set(A) or not A and keep >= set(B):
            break
    return walk, A, B


def merge(p, A, q, B, keep, anchor):
    """A proof of the chain of the words of A and B in keep."""
    want = sorted((set(A) | set(B)) & keep, key=order.get)
    walk, A1, B1 = unwind(A, B, keep, WALK)
    if not B1 and keep >= set(A1) or not A1 and keep >= set(B1):
        return mv(mg(p, q, anchor), anchor, chain(want), p.word, q.word, walk=walk, end="b" if B1 else "a")
    strip = lambda r, X, X1: r if X == X1 else mv(r, anchor, chain(X1), r.word, walk=(len(X) - len(X1)) * [(1, 0, 0)])
    head = merge(strip(p, A, A1), A1, strip(q, B, B1), B1, keep, anchor)
    if A != A1 and B != B1:  # the last words come from both lists: merge them apart
        tail = want[len(want) - sum(k for *_, k in walk) :]
        p = mv(mg(p, q, anchor), anchor, chain(tail), p.word, q.word, walk=walk, end="0")
        walk = len(tail) * [(1, 0, 1)]
    elif A == A1:
        p, walk = q, [(1, 0, k) for *_, k in walk]
    return mv(mg(head, p, anchor), anchor, chain(want), p.word, head.word, walk=walk, end="b")


def gather(proofs, anchor):
    """Single bundles, in order, into one chain."""
    p, words = None, []
    for i in range(0, len(proofs), PICKS):
        more = [x.word for x in proofs[i : i + PICKS]]
        x = join(proofs[i : i + PICKS], anchor)
        x = mg(p, x, anchor) if p else x
        words += more
        p = mv(x, anchor, chain(words), x.word, p.word if p else None, more, end="b")
    return p


def gather_in_pairs(proofs, anchor):
    """Single bundles, in any order, into one chain: short lists side by side, then merges in pairs."""
    lists = []
    for i in range(0, len(proofs), PICKS):
        part = sorted(proofs[i : i + PICKS], key=lambda x: order[x.word])
        lists.append((gather(part, anchor), [x.word for x in part]))
    while len(lists) > 1:
        merged = []
        for (p, A), (q, B) in zip(lists[0::2], lists[1::2]):
            merged.append((merge(p, A, q, B, set(A + B), anchor), sorted(A + B, key=order.get)))
        lists = merged + lists[2 * len(merged) :]
    return lists[0][0]


def count(f, *args):
    before = steps
    f(*args)
    return steps - before


rng = random.Random(1)
W = [H("bundle", i, 0) for i in range(4095)]
order = {w: i for i, w in enumerate(W)}
listed = lambda words, anchor=7: Proof("mv", chain(words), anchor)
alone = lambda w: Proof("mg", w, 7)

print("bundle of c groups with t signers: steps, of which after the approval")
for c, t in [(1, 1), (2, 2), (3, 2), (16, 2), (1, 3), (1, 16), (4, 16)]:
    before = steps
    _, early = bundle((c, t), c, t, 7)
    print(f"  c {c} t {t}: {steps - before}, {steps - before - early}")
print(
    "lift: one bundle",
    count(mg, alone(W[0]), alone(W[0]), 8, False),
    "; a list",
    count(lambda: mv(listed(W), 8, chain(W), chain(W))),
)
print("two single bundles:", count(gather, [alone(W[0]), alone(W[1])], 7))
x = mg(listed(W[1:40:2]), alone(W[10]), 7)
want = sorted(W[1:40:2] + [W[10]], key=order.get)
walk, _, _ = unwind(W[1:40:2], [W[10]], set(want), WALK)
print("a list and a single bundle:", 1 + count(lambda: mv(x, 7, chain(want), chain(W[1:40:2]), None, [W[10]], walk)))
print(
    "n: cut that drops the first word; unmerge the last, the first word;"
    " merge of two lists of n words in all: interleaved, one after the other, random with repeats and drops"
)
for n in (16, 912, 913, 1824, 1825, 2736, 3648, 4095):
    L = W[:n]
    A, B = L[0::2], L[1::2]
    C, D = [L[1]] + L[n // 2 + 1 :], [L[0]] + L[2 : n // 2 + 1]
    E = sorted(rng.sample(L, n // 2), key=order.get)
    F = sorted(rng.sample(L, n - n // 2), key=order.get)
    keep = set(rng.sample(L, max(2, 9 * n // 10)))
    print(
        f"  {n}:",
        count(cut, listed(L), L, set(L[1:])),
        ";",
        count(single, listed(L), L, L[-1]),
        count(single, listed(L), L, L[0]),
        ";",
        count(merge, listed(A), A, listed(B), B, set(L), 7),
        count(merge, listed(C), C, listed(D), D, set(L), 7),
        count(merge, listed(E), E, listed(F), F, keep, 7),
    )
print("n single bundles into one list: steps, steps per bundle")
for n in (16, 75, 910, 4095):
    s = count(gather, [alone(w) for w in W[:n]], 7)
    print(f"  {n}: {s}, {s / n:.3f}")
print("910 single bundles into one list: steps, steps in a row")
for name, plan, words in [
    ("one chain", gather, W[:910]),
    ("57 lists merged in pairs, bundles in order", gather_in_pairs, W[:910]),
    ("57 lists merged in pairs, bundles shuffled", gather_in_pairs, rng.sample(W[:910], 910)),
]:
    before = steps
    p = plan([alone(w) for w in words], 7)
    assert p.word == chain(W[:910])
    print(f"  {name}: {steps - before}, {p.height}")
