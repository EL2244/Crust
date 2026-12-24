"""The constants of sections 2 and 3 of proofs/pingo-code-forms.md, and a small instance of its Lemma 1.

Run: python3 pingo_code_forms.py   (seconds)

Part 1 encloses the largest chance of a try of Radii in intervals. Part 2 reads the table of the rounding by halves at both ends of each
of its intervals. Part 3 plays a waiting line with three places and two lanes in exact fractions, beside one loop for each place.
"""
from fractions import Fraction
from itertools import product
from math import log2

from mpmath import iv

from _shared_fixed import HI, K, LO, ROUND

iv.prec = 400
DROPPED = [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0]

print("1. Radii: shell | dropped bits | upper end of the largest chance of a try | the same with one more bit dropped")
worst = 0
for l, s in enumerate(DROPPED):
    rho = iv.mpf(min(max(16 << 112, LO[l]), HI[l])) / 2**112  # rho exp(-rho^2 / 512) peaks at 16
    top = float(((iv.mpf(K[l]) / 2**124 * rho * iv.exp(iv.mpf(5) / 4 - rho * rho / 512))**256 * 2**s).b)
    worst = max(worst, top)
    print(f"   {l} | {s} | {top:.4f} | {2 * top:.4f}")
print(f"   largest: {worst:.4f}, under 0.9: {worst < 0.9}; mean tries of all shells: {sum(32 >> s for s in DROPPED)}")

sums = [int(x) for x in ROUND]  # running sums over -224 .. 224
mass = [b - a for a, b in zip([0] + sums, sums)]
below, total = sums[223], sums[-1]
whole = lambda u: next((j - 224 for j, x in enumerate(sums) if u < x), None)


def half(u, mirror=1):
    minus = u < below
    u = total - mirror - u if minus else u
    above = sum(u < x for x in sums[224:224 + 212])
    return None if above == 0 else (above - 212 if minus else 212 - above)


ends = [u for x in [0] + sums for u in (x - 1, x) if u >= 0] + [2**128 - 1]
print("2. Table: symmetric masses | largest value with a mass | log2 of the share of words past the sum | halves agree at all ends | control: mirror moved by one")
print(f"   {mass == mass[::-1]} | {max(j - 224 for j, m in enumerate(mass) if m)} | {log2(2**128 - total) - 128:.1f} | "
      f"{all(whole(u) == half(u) for u in ends)} | {all(whole(u) == half(u, 0) for u in ends)}")

# A try reads a word of two bits for the table (3 lies past the sum) and a coin of two bits, kept below a bound that reads the centre.
BOUND = ((3, 1, 2), (1, 4, 1), (2, 2, 3))  # for each place and value
MOST = 7  # tries in all


def loops():
    """One loop for each place, with a second draw of its own in the table: values, and the words that each place read."""
    dist = {((), ()): Fraction(1)}
    for p in range(3):
        fail = Fraction(1, 4) + sum(Fraction(1, 4) * (1 - Fraction(b, 4)) for b in BOUND[p])
        dist = {(v + (y,), n + (k,)): w * fail**(k - 1) * Fraction(1, 4) * Fraction(BOUND[p][y], 4)
               for (v, n), w in dist.items() for y in range(3) for k in range(1, MOST) if sum(n) + k <= MOST}
    return {x: w for x, w in dist.items() if sum(x[1]) <= MOST}


def line(again=False):
    """The waiting line: values, all verdicts, those of lanes with no place among them. With again, a turn keeps the word of lane 0."""
    dist, states = {}, {((0, 1, 2), 0, (None,) * 3, (), None): Fraction(1)}
    while states:
        later = {}
        for (wait, at, out, shown, old), w in states.items():
            if at == len(wait):
                dist[out, shown] = dist.get((out, shown), 0) + w
                continue
            count = min(2, len(wait) - at)
            if at + count > MOST:
                continue
            for words in product(range(4), repeat=4):
                y = [old if again and old is not None else words[0], words[1]]
                kept = [y[l] < 3 and (l >= count or words[2 + l] < BOUND[wait[at + l]][y[l]]) for l in range(2)]
                new = tuple(next((y[l] for l in range(count) if kept[l] and wait[at + l] == p), out[p]) for p in range(3))
                more = tuple(wait[at + l] for l in range(count) if not kept[l])
                key = (wait + more, at + count, new, shown + (tuple(kept),), y[0])
                later[key] = later.get(key, 0) + w / 256
        states = later
    return dist


def from_counts(dist):
    """The verdicts that the counts give, with a fresh word for each lane with no place."""
    out = {}
    for (v, n), w in dist.items():
        wait, at, left, ways = [0, 1, 2], 0, list(n), [((), w)]
        while at < len(wait):
            count, turn = min(2, len(wait) - at), []
            for p in wait[at:at + count]:
                left[p] -= 1
                turn.append(left[p] == 0)
                wait += [p] if left[p] else []
            spare = [((), 1)] if count == 2 else [((True,), Fraction(3, 4)), ((False,), Fraction(1, 4))]
            ways = [(s + (tuple(turn) + x,), a * b) for s, a in ways for x, b in spare]
            at += count
        out.update({(v, s): a for s, a in ways})
    return out


want = from_counts(loops())
print("3. The line: outcomes | their mass | equal to the distribution from loops and counts | control: a word serves two tries")
print(f"   {len(want)} | {float(sum(want.values())):.4f} | {line() == want} | {line(True) == want}")
