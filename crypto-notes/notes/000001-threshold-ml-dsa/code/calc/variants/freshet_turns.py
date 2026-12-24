# Freshet: the share of epochs that cheaters coordinate, when false openings of key lots end the tries of honest coordinators.
# It serves the last limit in section 7 of specs/freshet.md. The rules are those of section 6 of specs/freshet-bytes.md: try k <= f for epoch E has
# member E + k, a dealer keeps one key lot of 16 for a key, a false spare fails and names its dealer, f + 1 makers are drawn among the passing
# dealers, and a false opening of a maker ends the try and names one such maker. Ideal: links are timely, all honest members deal and pass,
# draws are uniform, and cheaters use false openings alone.
# A cheater makes one opening false or does not deal, since a second false lot or a true dealing only lowers the chance that the try ends.
# Parts 1 to 3 are exact sums, and part 4 plays the rules of parts 1 and 2. Catches last for a term, and no coordinator restarts in it.
# A term of one epoch must give part 1, and a long term at one honest member must give part 2.
# Run: python3 code/calc/run.py variants/freshet_turns.py
import random
from functools import cache
from itertools import combinations
from math import comb, sqrt
import numpy as np

KEPT = 1 / 16


def sizes(n):
    f = (n - 1) // 3
    return f, n - f, f + 1


@cache
def moves(n):
    """ends[j][k, l] and goes[j][k, l]: with k cheaters not yet named, of whom j lie, the try ends or goes through and l stay unnamed."""
    f, honest, makers = sizes(n)
    ends, goes = np.zeros((2, f + 1, f + 1, f + 1))
    for k in range(f + 1):
        for j in range(f + 1):
            lie = min(j, k)
            for i in range(lie + 1):                       # i false lots are kept
                p, none = comb(lie, i) * KEPT**i * (1 - KEPT) ** (lie - i), comb(honest, makers) / comb(honest + i, makers)
                goes[j, k, k - lie + i] += p * none
                if i:
                    ends[j, k, k - lie + i - 1] += p * (1 - none)
    return ends, goes


ends_try = lambda n: moves(n)[0][-1, -1].sum()             # all f lie
spread = lambda n: {i * n // sizes(n)[0] for i in range(sizes(n)[0])}


def share(n, places, a):
    """No catch is kept: the share of epochs whose first try that is not ended is a cheater's."""
    first = (next((k for k in range(sizes(n)[0] + 1) if (e + k) % n in places), None) for e in range(n))
    return sum(a**k for k in first if k is not None) / n


def share_random(n, a):
    f = sizes(n)[0]
    return sum(a**k * comb(n - 1 - k, f - 1) for k in range(f + 1)) / comb(n, f)


def most_ended(n):
    """The most tries that cheaters end in the mean at one coordinator that keeps its catches, over all ways to lie."""
    (ends, goes), f = moves(n), sizes(n)[0]
    v = np.zeros(f + 1)
    for k in range(1, f + 1):
        v[k] = max((ends[j, k].sum() + (ends[j, k, :k] + goes[j, k, :k]) @ v[:k]) / (1 - goes[j, k, k]) for j in range(1, k + 1))
    return v[f]


@cache
def won(n, gap, starts):
    """The most epochs in the mean that cheaters win through gap honest members in a row before a cheater, who keep their catches.
    starts lists, in the order of time, the member of this row that leads the first try of each epoch."""
    (ends, goes), f = moves(n), sizes(n)[0]
    along = lambda m, v, axis: np.moveaxis(np.tensordot(m, v, (1, axis)), 0, axis)
    v = np.zeros((f + 1,) * gap)
    for start in reversed(starts):
        after = v + (gap - start <= f)                     # all honest tries have ended, and a cheater's try comes
        for member in reversed(range(start, gap)):
            after = np.max([along(ends[j], after, member) + along(goes[j], v, member) for j in range(f + 1)], 0)
        v = after
    return v[(f,) * gap]


def in_term(n, places, length, first):
    """The most epochs in the mean that cheaters coordinate in a term of this length whose first epoch has member first."""
    f, rows, own = sizes(n)[0], {}, 0
    for e in range(first, first + length):
        ahead = next(k for k in range(n) if (e + k) % n in places)
        behind = next(k for k in range(1, n + 1) if (e - k) % n in places)
        gap = min(ahead + behind - 1, f)                   # a first try more than f places before a cheater wins nothing
        own += ahead == 0
        if 0 < ahead <= f:
            rows.setdefault(((e + ahead) % n, gap), []).append(gap - ahead)
    return own + sum(won(n, gap, tuple(starts)) for (_, gap), starts in rows.items())


share_kept = lambda n, places, length: sum(in_term(n, places, length, first) for first in range(n)) / n / length


def play(n, liars, rng, pool=None):
    """One try. Gives whether it ends, and the liars that stay unnamed."""
    f, honest, makers = sizes(n)
    passing = [c for c in liars if rng.randrange(16) == 0]
    made = [c for c in rng.sample([None] * (pool or honest) + passing, makers) if c is not None]
    return bool(made), [c for c in passing if c not in made[:1]]


def played_share(n, places, epochs, rng, pool=None):
    f, wins = sizes(n)[0], 0
    for e in range(epochs):
        bad = places or set(rng.sample(range(n), f))
        for k in range(f + 1):
            if (e + k) % n in bad:
                wins += 1
                break
            if not play(n, range(f), rng, pool)[0]:
                break
    return wins / epochs


def played_ended(n, terms, rng):
    ended = 0
    for _ in range(terms):
        for c in range(sizes(n)[0]):                       # one liar a try, until it is named
            left = [c]
            while left:
                end, left = play(n, left, rng)
                ended += end
    return ended / terms


SIZES = (10, 25, 37, 64, 100)
print("1. No catch is kept. N | f/N | a try ends | share of epochs: random places, evenly spread places")
for n in SIZES:
    a = ends_try(n)
    print(n, "| %.3f | %.3f | %.4f, %.4f" % (sizes(n)[0] / n, a, share_random(n, a), share(n, spread(n), a)))
for n in (10, 13, 16):
    a, sets = ends_try(n), [set(p) for p in combinations(range(n), sizes(n)[0])]
    all_shares = [share(n, p, a) for p in sets]
    assert abs(max(all_shares) - share(n, spread(n), a)) < 1e-12 and abs(np.mean(all_shares) - share_random(n, a)) < 1e-12
print("   over all sets of places at N = 10, 13 and 16, the mean is the first share and the largest is the second")
print("2. Each coordinator keeps its catches. N | most tries ended at one coordinator | times f, the most epochs won in a term beyond those whose first try is a cheater's")
for n in SIZES:
    print(n, "| %.3f | %.1f" % (most_ended(n), sizes(n)[0] * most_ended(n)))
print("3. The same from evenly spread places, under the best lies for the term, in the mean over its first member. N | share in a term of 1, 2, 4, N and 10N epochs | epochs won in 10N")
for n in SIZES:
    f, shares = sizes(n)[0], [share_kept(n, spread(n), length) for length in (1, 2, 4, n, 10 * n)]
    extra = 10 * (n * shares[-1] - f)
    assert abs(shares[0] - share(n, spread(n), ends_try(n))) < 1e-12 and abs(won(n, 1, (0,) * 400) - most_ended(n)) < 1e-9
    assert shares == sorted(shares, reverse=True) and f * won(n, 1, (0,) * 10) <= extra <= f * most_ended(n)
    print(n, "|", ", ".join("%.3f" % x for x in shares), "| %.1f" % extra)
for n in (10, 13, 16):
    most = max(share_kept(n, set(p), n) for p in combinations(range(n), sizes(n)[0]) if p[0] == 0)
    assert abs(most - share_kept(n, spread(n), n)) < 1e-12
print("   over all sets of places at N = 10, 13 and 16, evenly spread places win the most in a term of N epochs")
print("4. Played, 100,000 epochs or terms each, with standard errors. N | random places | spread places | tries ended, one liar a try | control, makers drawn beside N true dealers")
rng, count = random.Random(1), 100000
for n in (25, 100):
    a, error = ends_try(n), lambda x: sqrt(x * (1 - x) / count)
    x, y, z, c = played_share(n, None, count, rng), played_share(n, spread(n), count, rng), played_ended(n, count, rng), played_share(n, spread(n), count, rng, n)
    print(n, "| %.3f +- %.3f | %.3f +- %.3f | %.3f +- %.3f | %.3f +- %.3f" % (x, error(x), y, error(y), z, sqrt(z / count), c, error(c)))
    assert abs(x - share_random(n, a)) < 4 * error(x) and abs(y - share(n, spread(n), a)) < 4 * error(y) and abs(z - most_ended(n)) < 4 * sqrt(z / count)
    assert abs(c - share(n, spread(n), a)) > 4 * error(c)
