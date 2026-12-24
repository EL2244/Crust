#!/usr/bin/env python3
# Command: python3 calc/security/second-committees-graupel-forced.py   (from code/)
# Early holdings (proofs/second-committees.md, section 5, "The factor seems needed"): a small case of the toy in which a simulator with no key serves one set of falls.
# Public samples (A, b); a session makes a signer send its share of each phase. T moves leave one set S,
# move j tells dealer j nothing, and each target is 2 of 2 with one honest place (point 1) and one corrupt (point 2).
# Values are vectors modulo 97, streams are uniform draws, and there are no tags, hashes or messages. The case says nothing of Graupel's own sessions.
import random
from itertools import combinations, product
from math import comb, log2, prod
Q, n, m, T, B = 97, 2, 14, 3, 2
L1, L2 = 2, Q - 1                                   # Lagrange weights of the points 1 and 2 at 0
rnd = random.Random(1); bad = 0
def report(name, ok, control=False):
    global bad
    good = (not ok) if control else ok; bad += not good
    print(f"  {'control: ' if control else ''}{name}: " + (("fails, as it must" if not ok else "PASSES, WHICH IS WRONG") if control else ("pass" if ok else "FAIL")))
vec = lambda: [rnd.randrange(Q) for _ in range(n)]
dot = lambda a, x: sum(u * v for u, v in zip(a, x)) % Q
small = lambda x, c: min(x % Q, -x % Q) <= c
noise = lambda: rnd.randrange(-1, 2)
def samples(true):
    A, ok = [vec() for _ in range(m)], vec()
    return A, ([(dot(a, ok) + noise()) % Q for a in A] if true else [rnd.randrange(Q) for _ in A]), ok
took = lambda A, msg, s: all(small(y - L1 * dot(a, s), B) for a, y in zip(A, msg))            # the target is taken
done = lambda A, b, msg, p: all(small(w - y - L2 * dot(a, p), B) for a, w, y in zip(A, b, msg))  # the move ends
search = lambda test: next((x for x in product(range(Q), repeat=n) if test(x)), None)
S = range(T); sets = [set(c) for k in range(T) for c in combinations(S, k)]

print("1. each choice keeps the key protected")
agreed = lambda C, j: len((set(S) - {j}) | C) >= T                  # all dealers but j approve, and fallen ones count
fit = lambda taken: len({1, 2} if taken else {2}) < 2               # the corrupt places of a target
kept = lambda take: all(not agreed(C, j) or fit(take(C, j)) for C in sets for j in S)
report("a taken target is unagreed, an ended move keeps a fit target", kept(lambda C, j: j not in C))
report("a target that is taken when its dealer has fallen is unagreed", kept(lambda C, j: True), True)

print("2. the real game passes for each set")
A, b, ok = samples(True); poly = [ok] + [vec() for _ in range(T - 1)]; real = 0
weight = lambda d: prod((e + 1) * pow(e - d, -1, Q) for e in S if e != d)                     # dealer d holds the point d + 1
dealt = [[weight(d) * sum(c[k] * (d + 1) ** r for r, c in enumerate(poly)) % Q for k in range(n)] for d in S]
for C in sets:
    passed = True
    for j in S:
        streams = [vec() for d in S]; s = [sum(x) % Q for x in zip(*streams)]                # the honest share reads streams alone
        msg = [(L1 * dot(a, s) + noise()) % Q for a in A]
        p = [sum(2 * streams[d][k] - dealt[d][k] for d in S) % Q for k in range(n)]           # the points at 2, once all have dealt or fallen
        passed &= done(A, b, msg, p) if j in C else took(A, msg, s)
    real += passed
report(f"{real} of {len(sets)} sets", real == len(sets))
report("an end with one dealing left out", done(A, b, msg, [(x + y) % Q for x, y in zip(p, dealt[0])]), True)

def served(true):                                   # sets served by each simulator, with any search at the end
    A, b, _ = samples(true); ans = {}
    for j in S:
        p = vec(); inner = [(w - L2 * dot(a, p) + noise()) % Q for a, w in zip(A, b)]
        s = vec(); outer = [(L1 * dot(a, s) + noise()) % Q for a in A]
        for kind, msg in (("inner", inner), ("outer", outer)):
            ans[j, kind] = (search(lambda x: done(A, b, msg, x)) is not None, search(lambda x: took(A, msg, x)) is not None)
    return [sum(all(ans[j, k[j]][0 if j in C else 1] for j in S) for C in sets) for k in product(("inner", "outer"), repeat=T)]
print(f"3. sets served, of {len(sets)}, by each choice of inner or outer for each move")
u = served(False); print("  uniform samples:", u)
report("at most one set", max(u) == 1)
report("at most one set on true samples, where a search finds the key", max(served(True)) == 1, True)
short = lambda A, b: search(lambda x: all(small(w - dot(a, x), 2 * B) for a, w in zip(A, b))) is not None
report("no key has a short residue on uniform samples, so no message of any simulator has both ends", not short(*samples(False)[:2]))
report("the same on true samples", not short(*samples(True)[:2]), True)
print(f"  two ends on uniform samples give a short residue, which exists with chance 2^{n * log2(Q) + m * log2((4 * B + 1) / Q):.1f}")

print("4. any two sets of fewer than T places are told apart by a move (S, j)")
def apart(N, T, one=False):
    F = [set(c) for k in range(T) for c in combinations(range(N), k)]
    M = [(set(s), j) for s in list(combinations(range(N), T))[:1 if one else None] for j in s]
    f = lambda C, D: any(j in C and j not in D and D <= s for s, j in M)
    return all(f(C, D) or f(D, C) for C, D in combinations(F, 2))
report("2 of 3, 3 of 5, 4 of 6", apart(3, 2) and apart(5, 3) and apart(6, 4))
report("3 of 5 with the moves of one set S alone", apart(5, 3, True), True)
print("5. bits for one source: T moves; all moves (and their number)")
for t, N in ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100)):
    print(f"  {t} of {N}: {log2(2 ** t - 1):.1f}; {log2(sum(comb(N, k) for k in range(t))):.1f} (2^{log2(t * comb(N, t)):.1f})")
print("all checks hold" if not bad else f"{bad} CHECKS FAIL")
raise SystemExit(1 if bad else 0)
