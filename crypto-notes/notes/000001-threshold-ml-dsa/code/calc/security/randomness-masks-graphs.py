"""What masked messages show at one node while keys of pairs are out (proofs/resets-general.md, the proof of Corollary 13).

Run: python3 randomness-masks-graphs.py   (under a minute)
Model: one node and n senders with values y_i in a field of 3 elements. Hashes and the KEM are ideal. Two parties whose links
match share one mask variable, an edge, and otherwise each holds a variable of its own, a loose end. Each ciphertext of a fallen
maker to a standing receiver is exposed or not. A view holds the messages that were sent, the variables whose keys are out and
the values of fallen parties. It is linear, so the forms in y that it fixes are found by elimination.
Claim 1: beyond the values of fallen parties the view fixes nothing until the node closes, and then only the sum over
standing parties. Claim 2: at a closed node each safe party has sent. All cases for n = 3 and 4, and random ones for n = 5.
Two controls must fail. One lets a node close once the standing parties have sent. The other keys a mask on a single secret
and still reads safe with both secrets, so it counts the parties that lose their protection.
"""
import itertools
import random

MOD = 3


def forms_in_y(rows, masks):
    """A basis of the forms in the row space that read no mask."""
    rows, at = [r[:] for r in rows], 0
    for col in range(len(rows[0]) if rows else 0):
        pivot = next((k for k in range(at, len(rows)) if rows[k][col]), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        inv = pow(rows[at][col], -1, MOD)
        rows[at] = [x * inv % MOD for x in rows[at]]
        for k in range(len(rows)):
            if k != at and rows[k][col]:
                f = rows[k][col]
                rows[k] = [(x - f * y) % MOD for x, y in zip(rows[k], rows[at])]
        at += 1
    return [r[masks:] for r in rows[:at] if not any(r[:masks])]


def case(n, links, sent, fallen, rule):
    """links[i, j] = (match, own, other). Where one end has fallen, own says that the ciphertext in its own link to the standing end is
    honest and not exposed, and other says this of the ciphertext that the standing end holds if the links differ.
    Returns whether the two claims hold."""
    hidden = []  # the readers of each variable whose key is not out
    for (i, j), (match, own, other) in links.items():
        if fallen[i] and fallen[j] or rule == "one secret" and fallen[j]:  # the disk of j opens the secret sent from i to j
            continue
        one = fallen[i] or fallen[j]
        if match:
            hidden += [{i: 1, j: -1}] * (own or not one)
        else:
            hidden += [{x: 1} for x in (i, j) if not one or (own if fallen[x] else other)]
    standing = [i for i in range(n) if not fallen[i]]
    rows = [[readers.get(i, 0) % MOD for readers in hidden] + [int(c == i) for c in standing] for i in range(n) if sent[i]]  # less all known values
    tied = {i for readers in hidden if len(readers) == 2 for i in readers}
    group = set(standing) | (set() if rule == "standing alone" else tied)
    loose = any(len(readers) == 1 and next(iter(readers)) in group for readers in hidden)
    closed = not loose and all(sent[i] for i in group)
    shown = forms_in_y(rows, len(hidden))
    first = len(shown) == int(closed) and all(len(set(f)) == 1 for f in shown)
    held = lambda match, own, other: own if match else other  # the key that the standing end holds stays hidden
    safe = [j for j in range(n) if not fallen[j] or all(held(*links[min(i, j), max(i, j)]) for i in standing)]
    return first, not closed or all(sent[j] for j in safe)


def cases(n, count=None):
    pairs, rng, bits = list(itertools.combinations(range(n), 2)), random.Random(1), lambda k: itertools.product((0, 1), repeat=k)
    if count:
        coin = lambda p: int(rng.random() < p)
        for _ in range(count):
            fallen = [coin(0.6) for _ in range(n)]
            if not all(fallen):
                yield {p: (coin(0.9), coin(0.6), coin(0.6)) for p in pairs}, [coin(0.6) for _ in range(n)], fallen
        return
    kinds = ([(1, 1, 1), (0, 1, 1)], [(1, 1, 1), (1, 0, 1)] + [(0, *b) for b in bits(2)], [(1, 1, 1)])  # by the number of fallen ends
    for fallen in bits(n):
        if not all(fallen):
            for links in itertools.product(*[kinds[fallen[i] + fallen[j]] for i, j in pairs]):
                for sent in bits(n):
                    yield dict(zip(pairs, links)), sent, fallen


for n, count in ((3, None), (4, None), (5, 20000)):
    for rule in ("as stated", "standing alone", "one secret"):
        total, bad = 0, [0, 0]
        for c in cases(n, count):
            total, bad = total + 1, [b + (not ok) for b, ok in zip(bad, case(n, *c, rule))]
        print(f"n = {n}, {total} cases, rule '{rule}': claim 1 fails in {bad[0]}, claim 2 in {bad[1]}", flush=True)
        assert (sum(bad) == 0) == (rule == "as stated")
