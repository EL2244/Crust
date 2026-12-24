"""The stateless signer on checked seeds at 25 parties with eight corrupt: the covering, bytes, rounds, streams, and the table under the bound on seeds.

Run: python3 stateless_seeded_costs.py
It serves proofs/stateless-seeded.md and the limit on checks in proofs/stateless-dealing.md. Bytes are counted round by round on Table 1 of the first file,
with the counts of specs/gyre.md (A.5 to A.7) and the pass rate of ../gyre/circuit.out. They are means over the parties, since groups rotate. A value takes
23 bits, a stream value three bytes, a tag 32 bytes and a hash 64. Cookies, framing and the draws that rejection drops are left out.
The covering and the listed lower bounds are from the La Jolla Covering Repository (ljcr.dmgordon.org), and the covering is checked in full.
"""
import json
import re
from math import ceil, comb, factorial, log2
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
N, F, Q, L, K, VALUE, TAG, HASH = 25, 8, 8380417, 1280, 1536, 23 / 8, 32, 64
PASS, TAPE = (float(re.search('"%s": ([0-9.]+)' % x, (HERE.parent / "gyre" / "circuit.out").read_text()).group(1)) for x in ("accept", "total"))
failed = []


def check(what, ok):
    print(("pass  " if ok else "FAIL  ") + what)
    failed.extend([] if ok else [what])


def above(blocks):
    """For each set of parties, as a bit mask, the number of blocks that hold it."""
    count = np.zeros(1 << N, dtype=np.int16)
    np.add.at(count, blocks, 1)
    for i in range(N):
        pairs = count.reshape(-1, 2, 1 << i)
        pairs[:, 0] += pairs[:, 1]
    return count


def orders(count, size):
    """The share of the orders of F corruptions in which each one exposes a seed, that is, lowers the number of blocks that hold the corrupt set."""
    ways, last = np.ones(1), np.zeros(1, dtype=np.int64)
    for k in range(1, F + 1):
        sets = np.flatnonzero(size == k)
        new = np.zeros(len(sets))
        for i in range(N):
            inside = np.flatnonzero(sets >> i & 1)
            before = sets[inside] ^ (1 << i)
            new[inside] += ways[np.searchsorted(last, before)] * (count[sets[inside]] < count[before])
        ways, last = new, sets
    return ways.sum() / (comb(N, F) * factorial(F))


print("1. The covering")
rows = [[int(x) for x in line.split()] for line in (HERE / "_stateless_seeded_covering.txt").read_text().splitlines()[1:]]
blocks = np.array([sum(1 << (x - 1) for x in row) for row in rows])
size = np.zeros(1 << N, dtype=np.int8)
for i in range(N):
    size.reshape(-1, 2, 1 << i)[:, 1] += 1
count, eights = above(blocks), size == F
missed = lambda c: int((c[eights] == 0).sum())
check(f"{len(rows)} blocks of 16 distinct parties hold all {comb(N, F):,} sets of 8; control: without the last block {missed(above(blocks[:-1]))} sets lie in none",
      all(len(set(r)) == 2 * F and 1 <= min(r) and max(r) <= N for r in rows) and missed(count) == 0 < missed(above(blocks[:-1])))
held = [int((blocks >> j & 1 == 0).sum()) for j in range(N)]
print(f"   seeds of a party: {min(held)} to {max(held)}, {np.mean(held):.1f} in the mean; it lacks {len(rows) - np.mean(held):.1f}")
share = 1 - orders(count, size)
print(f"   orders of eight corruptions in which one exposes no new seed, counted over all orders: {100 * share:.2f}%")
every = np.array([comb(N - k, F - k) if k <= F else 0 for k in range(N + 1)])[size]      # a block for each set of 8
rng, seen, tries = np.random.default_rng(1), 0, 20000
for _ in range(tries):
    hidden = [int((blocks & m == m).sum()) for m in np.cumsum([0] + [1 << int(i) for i in rng.permutation(N)[:F]])]
    seen += any(a == b for a, b in zip(hidden, hidden[1:]))
check(f"{seen:,} of {tries:,} drawn orders, read on the blocks themselves, agree within three deviations; control: with a seed for each set of 17 no order has such a corruption",
      abs(seen / tries - share) < 3 * (share / tries) ** 0.5 and orders(every, size) == 1)

# The tape of an attempt (A.5): values for bits, trits and scales are canonical inputs, and the others are dealt masks of products.
TRITS, CARRY = 2 * (L + K) + 3, (10, 6, 2, 2, 2, 1, 1)
bits = lambda slots: 23 * slots + 6 * L + K + 4 * K + 3
tape = lambda slots: (bits(slots) + TRITS + slots, TRITS + 2 * slots + sum(CARRY) * K)
SLOTS = L + K + 14
BITS, (INPUTS, masks) = bits(SLOTS), tape(SLOTS)


class Tally:
    """Bytes sent and received by one party, round by round. spare is the number of receivers that get a correction for a mask."""

    def __init__(t, degree=8, tags=False, headers=None, spare=N - 1 - (F + 1)):
        t.out, t.degree, t.tags, t.headers, t.spare, t.zeros = [], degree, tags, headers, spare, N - 1 - 2 * F

    def add(t, up, down, listed=True, more=(0, 0)):
        tagged = (N - 1) * TAG * (t.tags and listed)
        t.out.append((up * VALUE + tagged + more[0] * HASH, down * VALUE + tagged + more[1] * HASH))

    def deal(t, masks, zero):
        values = (masks * t.spare / (N - F) + t.spare * t.degree if masks else 0) + 2 * t.zeros * t.degree * zero
        entries = t.spare if masks else t.zeros
        t.add(values, values, more={None: (0, 0), "tree": (1, N - 1 + entries * ceil(log2(entries))), "flat": (entries, (N - 1) * entries)}[t.headers])

    def parts(t, products, plain=0, test=True):
        t.add(products * (2 * F + 1) / N + plain * (F + 1) / N + t.degree * test, products + plain + N * t.degree * test, test)

    def points(t):
        t.add(2 * t.degree, 2 * N * t.degree)


def rounds(packed=False, **form):
    """The rounds of Table 1. The last one is that of an attempt that passes."""
    t = Tally(**form)
    t.deal(INPUTS, False), t.parts(INPUTS)
    t.deal(TRITS, True), t.points(), t.parts(BITS + TRITS)
    t.deal(2 * SLOTS, True), t.points(), t.parts(2 * SLOTS + TRITS)
    t.deal(0, True), t.points(), t.parts(SLOTS, test=False)
    t.deal(CARRY[0] * K, True), t.points(), t.parts(CARRY[0] * K, K)
    for groups in CARRY[1:]:
        t.deal(groups * K, False), t.parts(groups * K)
    digits = ceil(K / 5) if packed else K
    t.deal(0, True), t.points(), t.add(digits, N * digits)
    t.parts(0, L + K, False), t.deal(0, True), t.points()
    t.add((L / 2 if packed else L) * (F + 1) / N, 0, False)
    return np.array(t.out)


def gyre(spare):
    """Majority Gyre before the message, by the same prices: it deals the whole tape, and opens all products and D from groups of 17. Its checks are left out."""
    t = Tally(degree=0, spare=spare)
    t.deal(TAPE, False), t.parts(TAPE + K)
    return np.sum(t.out, 0)


attempt = lambda **k: (lambda r: r[:-1].sum(0) + PASS * r[-1])(rounds(**k))
waves = lambda w: 1 / (1 - (1 - PASS) ** w)
signature = lambda w, **k: (lambda r: w * waves(w) * r[:-1].sum(0) + r[-1])(rounds(**k))      # w attempts at once; the last round runs once
print(f"\n2. Bytes. An attempt has {INPUTS:,} inputs and {masks:,} masked products, takes {len(rounds())} rounds and passes with chance {PASS}")
check(f"inputs and masks fill the tape of {TAPE:,.0f} values in ../gyre/circuit.out; control: one more slot does not", sum(tape(SLOTS)) == TAPE != sum(tape(SLOTS + 1)))
# The same in one sum: dealt values, openings by 17 and by 9, E at all points, ten tests of dealings and six checks.
whole = lambda moved: np.array([TAPE * 15 / 17 + (moved + TAPE) * 17 / 25 + (L + 2 * K + PASS * L) * 9 / 25 + K + 10 * 8 * (15 + 1) + 6 * 8 * (16 + 2),
                                TAPE * 15 / 17 + moved + TAPE + L + 2 * K + 25 * K + 10 * 8 * (15 + 25) + 6 * 8 * (16 + 50)]) * VALUE
check("the rounds add up to the sum over kinds of values; control: a sum with no moves misses it", abs(attempt() - whole(INPUTS)).max() < 1 < abs(attempt() - whole(0)).min())
measured = {r["what"]: r["value"] for r in map(json.loads, (HERE.parents[2] / "benchmarks" / "rows" / "gyre.jsonl").read_text().splitlines())
            if r["setting"] == {"t": 17, "n": 25, "f": 8, "batch": 32, "at once": 1}}
run = measured["bytes-attempt"], measured["bytes-attempt"] * measured["in-bytes-offline"] / measured["bytes-offline"]
near = lambda x: all(abs(a / b - 1) < 0.025 for a, b in zip(x, run))
check("the same prices give majority Gyre's attempt at %.0f and %.0f kB, beside %.0f sent in benchmarks/rows/gyre.jsonl and %.0f received by the ratio of its rows before the message; control: one more correction misses"
      % tuple(x / 1e3 for x in (*gyre(15), *run)), near(gyre(15)) and not near(gyre(16)))
print("   form | kB an attempt, sent; received | MB a signature | four at once | eight at once | the coordinator sends; in and out")
FORMS = {"no tags or headers, one digit to a value": {}, "tags, trees of headers, packed digits": dict(packed=True, tags=True, headers="tree"),
         "the same with flat headers": dict(packed=True, tags=True, headers="flat"), "the same with trees, checks in degree 16": dict(packed=True, tags=True, headers="tree", degree=16)}
for name, form in FORMS.items():
    a = attempt(**form)
    print(f"   {name} | {a[0] / 1e3:.1f}; {a[1] / 1e3:.1f} | " + " | ".join("%.2f; %.2f" % tuple(signature(w, **form) / 1e6) for w in (1, 4, 8))
          + f" | {N * a[1] / PASS / 1e6:.0f}; {N * a.sum() / PASS / 1e6:.0f}")
step = lambda **k: (attempt(**k) - attempt()) / 1e3
print("   kB more, sent; received: tags %.1f; %.1f, trees of headers %.1f; %.1f, flat headers %.1f; %.1f, packed digits %.1f; %.1f"
      % (*step(tags=True), *step(headers="tree"), *step(headers="flat"), *step(packed=True)))
wider = (attempt(packed=True, tags=True, headers="tree", degree=16) - attempt(packed=True, tags=True, headers="tree")) / 1e3
print(f"   degree 16 adds {wider[0]:.1f}; {wider[1]:.1f} kB; a check of up to 2^18 values keeps {8 * log2(Q) - 18:.0f} bits in degree 8 and {16 * log2(Q) - 18:.0f} in degree 16")
print("   round trips, one, four and eight at once: " + ", ".join(f"{33 * waves(w):.1f}" for w in (1, 4, 8)) + "; with the last round once: " + ", ".join(f"{32 * waves(w) + 1:.1f}" for w in (1, 4, 8)))
again = lambda **k: np.cumsum(rounds(**k)[:-1, 1]).sum() / 1e6
print(f"   a party with no memory gets the transcript in each round, MB an attempt: {again():.1f} on the first form, {again(**FORMS['tags, trees of headers, packed digits']):.1f} on the second,"
      f" {again(packed=True, headers='tree'):.1f} if no tag comes")

print("\n3. Streams")
print(f"   MB an attempt: {3 * INPUTS * np.mean(held) / 1e6:.1f} in the mean, {3 * INPUTS * max(held) / 1e6:.1f} at the busiest party")
S = {}
exec((HERE / "stateless_costs.py").read_text().split("def check(")[0], S)      # its counts, without its printing
c = S["circuit"](N)
print(f"   a seed for each set of 17, by stateless_costs.py at N = 25: {comb(N - 1, F):,} seeds a party, {S['signature'](N, N, 1) / 1e6:.2f} MB sent,"
      f" {3 * (S['streams'](N, c['draws'], c['products']) + S['check_streams'](N)) / S['chance'](N) / 1e12:.1f} TB of stream a signature")
schonheim = lambda v, k, t: 1 if t == 0 else -(-v * schonheim(v - 1, k - 1, t - 1) // k)
LISTED = {17: 1081575, 18: 120175, 19: 26148, 20: 7364, 21: 2900, 22: 1178, 23: 538, 24: 255, 25: 141}      # the lower bounds that the repository lists
print("   live parties | block | binom(25, 8) / binom(block, 8) | Schonheim's bound | listed bound | GB of stream a signature and party at the listed bound")
for T, listed in LISTED.items():
    k = T - F - 1
    print(f"   {T} | {k} | {ceil(comb(N, F) / comb(k, F)):,} | {schonheim(N, k, F):,} | {listed:,} | {listed * (N - k) / N * INPUTS * 3 / PASS / 1e9:.3g}")
check("no listed bound lies under Schonheim's, and his formula gives 7 for the pairs of seven points; control: blocks of two take 21",
      all(schonheim(N, T - F - 1, F) <= x for T, x in LISTED.items()) and schonheim(7, 3, 2) == 7 and schonheim(7, 2, 2) == 21)
print("\nall checks pass" if not failed else f"\n{len(failed)} checks FAIL")
raise SystemExit(bool(failed))
