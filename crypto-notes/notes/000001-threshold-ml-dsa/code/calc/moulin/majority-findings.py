"""Constants of proofs/moulin-majority-findings.md, and a coordinator with a spare batch against all single moves of the cheaters.

Run, from code/calc/moulin: python3 majority-findings.py   (under a minute)

Part 1 bounds the chance that a batch in which all parties replay true fails a test of the coordinator. Part 2 gives the terms for shares
that do not fit. Part 3 takes Judge, Note and Choose from majority-sets.py. A stale batch is one that was opened before the last Note. Under the rule its
failure calls no Note. The first control hands its findings to Note, and the second opens a batch between a failure and its Note.
"""
import itertools
from importlib import import_module
from math import comb, exp, floor, isqrt, log, log2, pi, sqrt

from _majority_model import PRODUCTS, folds, packed_sizes, per
from _moulin import CHAIN, P, Q, SETS

sets = import_module("majority-sets")


failed = []


def check(words, ok):
    print("ok  " if ok else "FAIL", words)
    if not ok:
        failed.append(words)


def split(draws, last, f):
    """The weights of one party's dither, section 7.2 of the specification."""
    square = -(-(sum(a * a for a in CHAIN[:draws]) + last * last) // (f + 1))
    n = max(n for n in range(1, 21) if square >= sum(a * a for a in CHAIN[:n]))
    rest = square - sum(a * a for a in CHAIN[:n])
    step = 1 << max((rest.bit_length() + 1) // 2 - 10, 0)
    root = isqrt(rest - 1) + 1 if rest else 0
    return CHAIN[:n] + [-(-root // step) * step]


print("1. A batch that replays true")
factors = {per(256, per(256, most)) for most in range(2, 62)}
squares = max([62716 * 32] + [k * packed_sizes(k, 32)[4] for k in factors])
print(f"  squares in a batch, at most {squares}; a zero among them 2^{log2(squares / P):.3f}")
narrow, width, draws, last = 99, 1e99, 0, 0
for f in range(1, 64):
    for part in SETS["small"]["dither"]:
        w = split(*part, f)
        sums = list(itertools.accumulate(a * a for a in w))
        narrow = min([narrow] + [13.2 * sqrt(a / b) for a, b in zip(sums, sums[1:])])
        width, draws, last = min(width, 13.2 * sqrt(sums[-1]) / P), max(draws, len(w)), max(last, w[-1] / CHAIN[len(w) - 1])
factor = draws * 2**-104.04 + (draws - 1) * 2.0001 * exp(-2 * pi * pi * narrow**2)
print(f"  dithers for f = 1 to 63: at most {draws} draws, inner width over {floor(narrow * 1e4) / 1e4}, width over {floor(width)} P, excess mass 2^{log2(factor):.2f}")
check(f"each last weight is at most the next weight of the chain: ratio {last:.3f}", last <= 1 and draws <= 21 and narrow > 1.9258)
residues = 2816 * 32 * 127
alarm = log2(80) - 6 * 16.054 / log(2)
print(f"  residues in the audit, at most 2^{log2(residues):.2f}; distance from uniform 2^{log2(residues * factor):.1f}; false alarm on uniform ones 2^{alarm:.1f}")
second = max(folds(m)[1] for a in range(4, 33, 4) for m in [PRODUCTS * a] + [packed_sizes(k, a)[6] for k in factors])
frame = 512 + 64 * 127 * (512 + 2816 * 44) + 64 + 40 * 2816 * 32
check(f"the second fold has at most {second} entries, and a frame 2^{log2(frame):.2f} bits", second < 2**12 and frame < 2**30)
coins = (2**12 + 1) / P**8
total = squares / P + residues * factor + 2**alarm + 2 * 2**-100 + coins + 2**-900
check(f"the sum is 2^{log2(total):.3f}, under 2^-22.88", total < 2**-22.88 and factor < 2**-98 and width > 200)
check("the bound of the audit lies under q/2", 16.054 * residues < (Q // 2) ** 2)

print("2. Shares that do not fit in helped Moulin, log2 for one run: check, resharing, check beside parties that are only read")
honest_sets = lambda m, f: sum(comb(m, j) for j in range(f + 1))
e0, et = 2**22.1 / P**8, 2**-338
for t, n, f in ((2, 3, 1), (3, 5, 2), (9, 25, 8), (13, 25, 12), (34, 100, 33), (64, 128, 63)):
    print(f"  {t} of {n}, f = {f}: {log2(honest_sets(n, f) * e0):.0f}, {log2(honest_sets(n, f) * et):.0f}, {log2((f + 1) * honest_sets(n, f) * e0):.0f}")

print("3. A spare batch. The worst run over all single moves")


def findings(signers, bad, f):
    here = [i for i in signers if i in bad]
    found = [(k, i) for k in ("cheater", "silent") for i in here]
    found += [("pair", frozenset((i, x))) for i in here for x in signers if x != i]
    return itertools.chain(found, sets.lists(signers, bad, f))


def worst(t, n, j, noted):
    """A state holds the identified parties, the memory of the coordinator and the stale batch, if any. Its set has failed once, so it can fail again."""
    f = (t - 1) // 2

    def moves(state):
        memory, match, signers = sets.choose(state[1], t, n)
        if signers is None:
            raise sets.Broken("no set")
        stale = state[2]
        for x in findings(signers, bad, f):
            after = sets.note(memory, match, x, t, n)
            for left in {stale, stale or (tuple(signers) if noted else True)}:
                yield after[0], after, left
        if stale and not noted:
            yield memory[0], memory, None
        for x in findings(stale, bad, f) if stale and noted else ():
            after = sets.note(memory, match, x, t, n)
            yield after[0], after, None

    best = 0
    for bad in map(frozenset, itertools.combinations(range(1, n + 1), j)):
        best = max(best, sets.longest((frozenset(), sets.START, None), moves, bad))
    return best


for t, n, j in ((3, 4, 1), (3, 5, 1), (4, 6, 1), (5, 7, 1), (5, 7, 2)):
    got = sets.outcome(worst, t, n, j, False)
    check(f"{t} of {n}, {j} cheaters: {got} failed batches, stale ones counted; twice the bound is {2 * sets.bound(t, n, j)}", isinstance(got, int) and got <= 2 * sets.bound(t, n, j))
for t, n, j in ((3, 5, 1), (5, 7, 2)):
    got = sets.outcome(worst, t, n, j, True)
    check(f"control, findings of a stale batch go to Note, {t} of {n}: {got}", isinstance(got, str))


def delayed(t, n, j):
    """A failure whose finding is no list may wait for its Note. The next failure is noted first, and Choose runs before the one that waited."""
    f = (t - 1) // 2

    def moves(state):
        memory, match, signers = sets.choose(state[1], t, n)
        if signers is None:
            raise sets.Broken("no set")
        for x in findings(signers, bad, f):
            after = sets.note(memory, match, x, t, n)
            if state[2] in (None, "spent"):
                yield after[0], after, state[2]
                if state[2] is None and x[0] != "list":
                    yield memory[0], memory, x
            else:
                after = sets.note(sets.choose(after, t, n)[0], (), state[2], t, n)
                yield after[0], after, "spent"

    best = 0
    for bad in map(frozenset, itertools.combinations(range(1, n + 1), j)):
        best = max(best, sets.longest((frozenset(), sets.START, None), moves, bad))
    return best


for t, n, j in ((3, 4, 1), (3, 5, 1), (5, 7, 1)):
    got = sets.outcome(delayed, t, n, j)
    check(f"control, one Note comes after the next failure, {t} of {n}: {got} failed batches, bound {sets.bound(t, n, j)}", isinstance(got, str) or got > sets.bound(t, n, j))
miss = 1 - 0.58
print(f"  with a spare batch of 32 a signature waits with chance 2^{log2(miss**33 * (1 - miss**32) / (0.58 * 31 + 1 - miss)):.1f}, if messages leave time to fill the stock")
if failed:
    raise SystemExit("a check failed")
