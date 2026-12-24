"""Streams from a cipher that is whitened on both sides (proofs/other-sets-machinery.md, section 4).

Run: python3 sets_machinery_streams.py
Part 1 checks the step of the proof on all permutations of five points. Part 2 searches for a key on a toy cipher.
Part 3 puts numbers into the lemma.
"""
from collections import Counter
from itertools import permutations
from math import factorial, log2

import numpy as np

bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


def swapped(E, us, vs, back=True):
    """Move the value v_i to the input u_i, by one swap each. Without back the other half of the swap is left out."""
    E = list(E)
    for u, v in zip(us, vs):
        w = E.index(v) if v in E else u
        if back:
            E[w] = E[u]
        E[u] = v
    return tuple(E)


print("1. The swaps, on five points and three inputs")
us = (0, 3, 1)
count, inside = Counter(), True
for E0 in permutations(range(5)):
    for vs in permutations(range(5), 3):
        E = swapped(E0, us, vs)
        count[E] += 1
        forward, backward = set(us) | {E0.index(v) for v in vs}, set(vs) | {E0[u] for u in us}
        inside &= all(E[u] == v for u, v in zip(us, vs)) and all(E[x] == E0[x] for x in range(5) if x not in forward)
        inside &= all(E.index(y) == E0.index(y) for y in range(5) if y not in backward)
check("each of the 120 permutations comes 60 times, and differs from the first one only on the named points", len(count) == factorial(5) and set(count.values()) == {60} and inside)
half = {swapped(E0, us, vs, False) for E0 in permutations(range(5)) for vs in permutations(range(5), 3)}
check("control: with half of each swap some results are no permutation", any(len(set(E)) < 5 for E in half))

print("2. Calls of a toy cipher (keys of 10 bits, blocks of 12) until one of 64 streams of 4 blocks is found; mean of 60 runs")
K, NB, U, B, RUNS = 10, 12, 64, 4, 60
rng = np.random.default_rng(1)
calls, wrong, held = {"plain": [], "hidden start": [], "whitened": []}, 0, []
for _ in range(RUNS):
    E = np.argsort(rng.random((1 << K, 1 << NB), dtype=np.float32), axis=1)
    keys = rng.choice(1 << K, U, replace=False)
    a, b, i = rng.integers(0, 1 << NB, U), rng.integers(0, 1 << NB, U), np.arange(B)
    order = rng.permutation(1 << K)
    # plain counter mode: one forward call tests all streams
    y = E[keys[:, None], i]
    first = {int(v) for v in y[:, 0]}
    n = 0
    for k in order:
        n += 1
        if int(E[k, 0]) in first:
            n += 1
            if any((y[:, 0] == E[k, 0]) & (y[:, 1] == E[k, 1])):
                break
    calls["plain"].append(n)
    # hidden start: an inverse call on the block that most streams show, then one forward call
    y = E[keys[:, None], i ^ a[:, None]]
    v = Counter(y.ravel().tolist()).most_common(1)[0][0]
    holders = [(j, t) for j in range(U) for t in range(B) if y[j, t] == v]
    held.append(len(holders))
    n = 0
    for k in order:
        x = int(np.nonzero(E[k] == v)[0][0])
        n += 2
        if any(E[k, x ^ 1] == y[j, t ^ 1] and keys[j] == k for j, t in holders):
            break
    calls["hidden start"].append(n)
    # whitened: two forward calls on neighbours, tested against the sums of neighbouring blocks, and two more at a match
    mask = (1 << NB) - 1
    y = E[keys[:, None], (i + a[:, None]) & mask] ^ b[:, None]
    sums = {}
    for j in range(U):
        for t in range(B - 1):
            sums.setdefault(int(y[j, t] ^ y[j, t + 1]), []).append((j, t))
    n, found = 0, None
    while found is None:
        ks, xs = rng.integers(0, 1 << K, 4096), rng.integers(0, 1 << NB, 4096)
        for k, x, d in zip(ks.tolist(), xs.tolist(), (E[ks, xs] ^ E[ks, (xs + 1) & mask]).tolist()):
            n += 2
            for j, t in sums.get(d, ()):
                n += 2
                if len({int(E[k, (x - t + z) & mask] ^ y[j, z]) for z in range(B)}) == 1:
                    found = (j, k)
            if found:
                break
    wrong += keys[found[0]] != found[1]
    calls["whitened"].append(n)
mean = {k: float(np.mean(v)) for k, v in calls.items()}
model = {"plain": 2 ** K / U, "hidden start": float(np.mean([2 * (2 ** K + 1) / (h + 1) for h in held])), "whitened": 2 * 2 ** (K + NB) / (U * (B - 1))}
for k in mean:
    print(f"     {k}: {mean[k]:.0f} calls; by the count {model[k]:.0f}")
check(f"the whitened form takes more calls than the {2 ** (K + NB) // (2 * U * B)} at which the lemma is void, and each found key is true", mean["whitened"] > 2 ** (K + NB) / (2 * U * B) and not wrong)
check("control: plain counter mode falls after about 2^10 / 64 calls", mean["plain"] < 2 * model["plain"])
near = lambda x: abs(mean["hidden start"] - x) < 2 * np.std(calls["hidden start"]) / RUNS ** .5
check("the hidden start takes two calls for each key up to the first of the streams that show the block; controls: the counts 2^10 + 1 (one such stream) and 2^10 / 2 are missed", near(model["hidden start"]) and not near(2 ** K + 1) and not near(2 ** K / 2))

print("3. The terms, as base-2 logarithms, at 2^128 calls")
deep = lambda D, call: min(0, 2 + D + 128 + call)      # at depth 2^D, from the term for one call
for streams, blocks in ((66.6, 31), (71, 31), (86, 31)):
    Bt = streams + blocks
    e = 1 + Bt - 384
    line = [f"depth 2^{D}: {deep(D, e):.0f} for {deep(D, streams - 256):.0f}" for D in (40, 64)]
    print(f"     2^{streams} streams of up to 2^{blocks} numbers: a call {e:.1f} for {streams - 256:.1f}; classical {128 + e:.0f} for {128 + streams - 256:.0f};", "; ".join(line),
          f"; meetings {2 * Bt - 383:.0f}; 2^114 calls for known streams {114 + e:.0f}")
check("control: 2^63 and 2^68 plain keys give the printed -23 and -18 at depth 2^40", [deep(40, s - 256) for s in (63, 68)] == [-23, -18])
print(f"     a known stream of 2^23 blocks has no repeat but for 2^{2 * 23 - 129}, and 2^22.4 of them but for 2^{2 * 23 - 129 + log2(5200300):.0f}")
raise SystemExit(1 if bad else 0)
