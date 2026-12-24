"""How many signer sets fail under Note and Choose of majority Moulin, also with honest silences.

Run, from code/calc/moulin: python3 failed-sets.py   (under a minute)

It holds Algorithms 11 to 13 of specs/moulin-majority.md, for unpacked batches and lists of one coordinate,
with shares modulo 10007 and the Berlekamp-Welch decoder. Each finding of a play (parts 2, 3) is tested first: silent
parties, cheaters and both ends of a pair lie in the chosen set, a cheater is corrupt, a pair has a corrupt
end, and a list comes alone, fails Fit and holds true shares at honest parties.
Ties: a least cover is the first one found by a search that takes the neighbour of a party in one pair, and
else branches on the lowest party in most pairs, that party first and then its neighbours. Match gives each
party of the cover, lowest first, its earliest pair that leaves a choice for the rest, and is formed when a
list is judged. Sets of parties are bit masks, and party i holds the point i.
"""
import itertools
import math
import random
import sys
from functools import lru_cache

M = 10007
sys.setrecursionlimit(1000000)
failed = []


def want(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


def mask(items):
    return sum(1 << i for i in set(items))


@lru_cache(None)
def members(s):
    return tuple(i for i in range(s.bit_length()) if s >> i & 1)


def size(s):
    return bin(s).count("1")


def sizes(t, n):
    f, e = (t - 1) // 2, n - t
    return f, e, min(f, e) // 2


def phi(e, j):
    return j if 2 * j <= e else e - j + math.comb(2 * j - e + 2, 2) - 1


def printed(t, n, j):
    f, e, j0 = sizes(t, n)
    return j if j <= j0 else j0 + 1 + phi(e, j)


def sharp(t, n, j):
    f, e, j0 = sizes(t, n)
    return phi(e, j) + j0 // (t - 2 * f) + 1


def with_silences(t, n, c, h):
    f, e, j0 = sizes(t, n)
    return min(c * (f + 2), math.comb(e + 2, 2) - 1) + j0 + 1 + (2 * c + 2) * h


def second_form(t, n, c):
    f, e, j0 = sizes(t, n)
    return c * (f + 2) + j0 + 1


def missed(base, points):
    """The parties whose value is off the polynomial through the points of base."""
    xs, coef = [x for x, _ in base], [y for _, y in base]
    for k in range(1, len(xs)):
        for i in range(len(xs) - 1, k - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) * pow(xs[i] - xs[i - k], -1, M) % M
    out = 0
    for x, y in points:
        v = 0
        for a, b in zip(reversed(coef), reversed(xs)):
            v = (v * (x - b) + a) % M
        out |= (v != y) << x
    return out


def fit(points, f):
    return not missed(points[: f + 1], points)


@lru_cache(None)
def decode(points, f):
    """Berlekamp-Welch. It gives f + 1 points on the decoded polynomial, or None."""
    r = (len(points) - f - 1) // 2
    if r < 0:
        return None
    rows = []
    for x, y in points:
        power = [pow(x, k, M) for k in range(f + r + 1)]
        rows.append(power + [-y * power[k] % M for k in range(r)] + [y * power[r] % M])
    pivots, top = {}, 0
    for k in range(f + 2 * r + 1):
        at = next((i for i in range(top, len(rows)) if rows[i][k]), None)
        if at is None:
            continue
        rows[top], rows[at] = rows[at], rows[top]
        u = pow(rows[top][k], -1, M)
        lead = rows[top] = [a * u % M for a in rows[top]]
        for i, row in enumerate(rows):
            if i != top and row[k]:
                rows[i] = [(a - row[k] * b) % M for a, b in zip(row, lead)]
        pivots[k], top = top, top + 1
    if any(row[-1] for row in rows[top:]):
        return None
    locator = [rows[pivots[k]][-1] if k in pivots else 0 for k in range(f + r + 1, f + 2 * r + 1)] + [1]
    base = tuple(p for p in points if sum(a * pow(p[0], k, M) for k, a in enumerate(locator)) % M)[: f + 1]
    return base if size(missed(base, points)) <= r else None


@lru_cache(None)
def judge(points, f, known, match):
    """Algorithm 11. It gives the new Id, and whether the coordinate stays open."""
    while True:
        rest = tuple(p for p in points if not known >> p[0] & 1)
        if fit(rest, f):
            return known, False
        aside = among(match, known)
        y = tuple(p for p in rest if not sum(aside) >> p[0] & 1)
        base = decode(y, f)
        if base is None or len(y) - size(missed(base, y)) < 2 * f + 1 - size(known) - len(aside):
            return known, True
        known |= missed(base, rest)


def among(pairs, out):
    return tuple(p for p in pairs if not p & out)


def apart(pairs):
    taken, out = 0, []
    for p in pairs:
        if not p & taken:
            taken, out = taken | p, out + [p]
    return tuple(out)


def search(near, alive, most):
    """A cover of at most most parties of the pairs inside alive, or None."""
    top, degree, leaf, twice, free, disjoint = None, 0, None, 0, alive, 0
    for i in members(alive):
        others = near[i] & alive
        d = size(others)
        twice += d
        if d == 0:
            alive &= ~(1 << i)
        elif d == 1 and leaf is None:
            leaf = others
        if d > degree:
            top, degree = i, d
        if free >> i & 1 and others & free:
            free &= ~(1 << i | (others & free & -(others & free)))
            disjoint += 1
    if not twice:
        return 0
    if disjoint > most or twice > 2 * most * degree:
        return None
    for take in [leaf] if leaf else [1 << top, near[top] & alive]:
        if size(take) <= most:
            rest = search(near, alive & ~take, most - size(take))
            if rest is not None:
                return rest | take
    return None


@lru_cache(200000)
def cover(pairs, most):
    if most < 0:
        return None
    near, alive = {}, 0
    for p in pairs:
        alive |= p
        for i in members(p):
            near[i] = near.get(i, 0) | p & ~(1 << i)
    return search(near, alive, most)


def least(pairs, most):
    best = cover(pairs, most)
    while best:
        smaller = cover(pairs, size(best) - 1)
        if smaller is None:
            return cover(pairs, size(best))
        best = smaller
    return best


@lru_cache(200000)
def matching(cov, pairs):
    if not cov:
        return ()
    for p in pairs:
        if p & cov & -cov:
            rest = matching(cov & ~p, among(pairs, p))
            if rest is not None:
                return (p,) + rest
    return None


# A state is (Id, Disp, Late, Susp, wide, stuck). A plan is (W, Both, Cov, Disp[O']).
START = (0, (), (), 0, False, False)


def choose(state, t, n):
    """Algorithm 13. The plan is None for bottom."""
    known, pairs, late, suspects, wide, stuck = state
    f, e, j0 = sizes(t, n)
    out = known | mask(late) | suspects
    if suspects and size(out) + len(apart(among(pairs, out))) > j0:
        wide, suspects = True, 0
    wide = wide and 2 * size(known) < f
    state, out = (known, pairs, late, suspects, wide, stuck), known | suspects
    for i in reversed(late):
        more = out | 1 << i
        if cover(among(pairs, more), e - size(more)) is None:
            break
        out = more
    live = among(pairs, out)
    row = apart(live)
    serves = lambda k: cover(among(live, sum(row[:k])), e - size(out) - 2 * k) is not None
    if stuck or not serves(0):
        return state, None
    low, high = 0, len(row)  # if a prefix serves, so does each shorter one
    while low < high:
        k = (low + high + 1) // 2
        low, high = (k, high) if serves(k) else (low, k - 1)
    out |= sum(row[:low])
    rest = among(live, out)
    cov = least(rest, e - size(out))
    allowed = [i for i in range(1, n + 1) if not (out | cov) >> i & 1]
    return state, (mask(allowed if wide else allowed[:t]), row[:low], cov, rest)


def note(state, plan, finding, t, n):
    """Algorithm 12. A finding is (silent, pairs, cheaters, list)."""
    known, pairs, late, suspects, wide, stuck = state
    silent, new, cheaters, points = finding
    f, before = (t - 1) // 2, known
    pairs += tuple(p for p in new if p not in pairs)
    known |= cheaters | mask(i for p in new for i in members(p) if sum(q >> i & 1 for q in pairs) > f)
    late = tuple(i for i in late if i not in silent) + silent
    if points:
        known, still_open = judge(points, f, known, plan[1] + matching(plan[2], plan[3]))
        if still_open and known == before:
            base = None if wide else decode(points, f)
            if wide:
                stuck, late = stuck or not late, late[1:]
            elif base is not None:
                suspects |= missed(base, points)
            else:
                wide, suspects = True, 0
    return known, pairs, late, suspects, wide, stuck


def sound(plan, finding, bad, f):
    silent, new, cheaters, points = finding
    w = plan[0]
    if points:
        true = all(y == 0 for x, y in points if not bad >> x & 1)
        return not (silent or new or cheaters) and mask(x for x, _ in points) == w and true and not fit(points, f)
    inside = not (mask(silent) | cheaters | sum(set(1 << i for p in new for i in members(p)))) & ~w
    return inside and not cheaters & ~bad and all(p & bad and size(p) == 2 for p in new) and bool(silent or new or cheaters)


def shares(w, moved, through, stray):
    """True shares are 0. Some cheaters move to a polynomial through chosen honest points, others stray."""
    value = lambda i: math.prod(i - a for a in through) % M if i in moved else pow(5, 7 * i + 3, M) if i in stray else 0
    return tuple((i, value(i)) for i in members(w))


class Game:
    """One coordinator against a fixed corrupt set. It counts failed sets and honest silences."""

    def __init__(self, t, n, bad, state=START):
        self.t, self.n, self.bad, self.count, self.silences = t, n, bad, 0, 0
        self.state, self.plan = choose(state, t, n)

    def play(self, silent=(), pair=0, stray=()):
        finding = (silent, (pair,) if pair else (), 0, shares(self.plan[0], (), (), stray) if stray else ())
        assert sound(self.plan, finding, self.bad, (self.t - 1) // 2)
        self.count += 1
        self.silences += sum(not self.bad >> i & 1 for i in silent)
        self.state, self.plan = choose(note(self.state, self.plan, finding, self.t, self.n), self.t, self.n)
        assert self.plan is not None and size(self.plan[0]) >= self.t and not self.state[0] & ~self.bad

    def here(self):
        return members(self.plan[0] & self.bad)


def disputes(game, lone, group):
    """First disjoint pairs, then each time the lowest two parties of the group that are in the set."""
    for p in lone:
        game.play(pair=p)
    for _ in range(math.comb(size(group), 2) - 1):
        game.play(pair=mask(members(game.plan[0] & group)[:2]))


@lru_cache(None)
def placing(t, n, j):
    """The corrupt set: a dry run of the disputes shows which pair of the group is left, and these two are honest."""
    f, e, j0 = sizes(t, n)
    k = min(j, e - j)
    lone = tuple(mask((2 * i + 1, 2 * i + 2)) for i in range(k))
    group = mask(range(2 * k + 1, k + j + 3))
    dry = Game(t, n, sum(lone) | group, (0, (), (), 0, j > j0, False))
    disputes(dry, lone, group)
    left = next(p for p in map(mask, itertools.combinations(members(group), 2)) if p not in dry.state[1])
    return mask(2 * i + 1 for i in range(k)) | group & ~left, lone, group


def strategy(t, n, j, h=0):
    f, e, j0 = sizes(t, n)
    bad, lone, group = placing(t, n, j)
    assert size(bad) == j
    game = Game(t, n, bad)
    while j > j0 and not game.state[4]:  # T - 2f false shares keep a list open and make as many suspects
        game.play(stray=game.here()[: t - 2 * f])
    for _ in range(h):
        while game.here():  # the cheaters go silent one by one
            game.play(silent=game.here()[:1])
        game.play(silent=members(game.plan[0])[-1:])  # an honest party misses a deadline
        while game.state[2]:  # open lists empty the queue
            game.play(stray=game.here())
    disputes(game, lone, group)
    assert not game.here() and game.silences == h
    return game.count


def subsets(items, most):
    return [c for k in range(most + 1) for c in itertools.combinations(items, k)]


@lru_cache(None)
def lists(w, bad, f):
    here, good, out = members(w & bad), members(w & ~bad), []
    for liars in subsets(here, len(here))[1:]:
        for moved in subsets(liars, len(liars)):
            for through in subsets(good, f) if moved else [()]:
                points = shares(w, moved, through, set(liars) - set(moved))
                if not fit(points, f):
                    out.append(points)
    return tuple(out)


@lru_cache(None)
def kinds(w, bad, f, known, match):
    """One list for each effect that lists can have on Note."""
    seen = {}
    for points in lists(w, bad, f):
        base = decode(points, f)
        seen.setdefault((judge(points, f, known, match), base and missed(base, points)), points)
    return tuple(seen.values())


class Bottom(Exception):
    pass


def worst(t, n, c, most):
    """The longest runs with up to 0, 1, ..., most honest silences. A failure names one cheater, one pair, one
    list, or silent parties in any number and order."""
    f, best = (t - 1) // 2, [0] * (most + 1)
    for bad in map(mask, itertools.combinations(range(1, n + 1), c)):
        known, live = {}, set()

        @lru_cache(None)
        def moves(state, d):
            """The states after one failure with d honest silences."""
            now, plan = choose(state, t, n)
            if plan is None:
                raise Bottom
            assert size(plan[0]) >= t and not now[0] & ~bad
            here, good = members(plan[0] & bad), members(plan[0] & ~bad)
            found = [(s, (), 0, ()) for a in subsets(here, c) for b in itertools.combinations(good, d) for s in itertools.permutations(a + b) if s]
            if d == 0:
                found += [((), (), 1 << i, ()) for i in here]
                found += [((), (mask((i, x)),), 0, ()) for i in here for x in members(plan[0]) if x != i]
                found += [((), (), 0, p) for p in kinds(plan[0], bad, f, now[0], plan[1] + matching(plan[2], plan[3]))]
            return tuple({note(now, plan, x, t, n) for x in found})

        def longest(state, h):
            if (state, h) not in known:
                assert (state, h) not in live, "a loop"
                live.add((state, h))
                known[state, h] = max((1 + longest(x, h - d) for d in range(h + 1) for x in moves(state, d)), default=0)
            return known[state, h]

        best = [max(b, longest(START, h)) for h, b in enumerate(best)]
    return best


if __name__ == "__main__":
    print("1. Three bounds on failed sets, for f cheaters")
    for t, n in ((3, 5), (17, 25), (67, 100), (86, 128)):
        f = (t - 1) // 2
        a = with_silences(t, n, f, 0)
        print(f"  {t} of {n}, f = {f}: printed {printed(t, n, f)}, sharp {sharp(t, n, f)}, with h honest silences {a} + {with_silences(t, n, f, 1) - a}h (second form alone: {second_form(t, n, f)})")

    print("2. Failed sets that f cheaters reach")
    for t, n in ((3, 5), (7, 10), (17, 25), (18, 26), (67, 100), (86, 128)):
        f = (t - 1) // 2
        got = strategy(t, n, f)
        want(f"{t} of {n}, {f} cheaters: {got} reached, sharp bound {sharp(t, n, f)}, printed {printed(t, n, f)}", got == sharp(t, n, f))
    row = [strategy(17, 25, j) for j in range(1, 9)]
    want(f"17 of 25, 1 to 8 cheaters: {row}, the printed bounds", row == [printed(17, 25, j) for j in range(1, 9)])

    print("3. Honest silences at 17 of 25, eight cheaters; Choose gave a set of T or more at each call")
    for h in (0, 1, 2, 3, 10):
        got = strategy(17, 25, 8, h)
        want(f"h = {h}: {got} reached, which is 49 + 18h; bound {with_silences(17, 25, 8, h)}", got == 49 + 18 * h <= with_silences(17, 25, 8, h))
    got = strategy(67, 100, 33, 1)
    want(f"67 of 100, 33 cheaters, h = 1: {got} reached, which is 611 + 68; bound {with_silences(67, 100, 33, 1)}", got == 611 + 68)

    print("4. The worst run over all placements and single moves, for h = 0, 1, ...; no call of Choose gave bottom")
    for t, n, c, most in ((3, 4, 1, 3), (3, 5, 1, 3), (4, 5, 1, 3), (4, 6, 1, 2), (5, 6, 1, 2), (5, 7, 1, 2), (5, 7, 2, 0)):
        got, cap = worst(t, n, c, most), [with_silences(t, n, c, h) for h in range(most + 1)]
        first = min(printed(t, n, c), sharp(t, n, c))
        want(f"{t} of {n}, {c} cheaters: {got}; bounds {cap}, and {first} at h = 0", got[0] <= first and all(a <= b for a, b in zip(got, cap)))
    try:
        got = worst(5, 6, 2, 0)
    except Bottom:
        got = "bottom"
    want(f"control, 5 of 6 with 2 cheaters, more than N - T: {got}", got == "bottom")

    print("5. The cover and the decoder against plain search, 400 random cases each")
    rng, good = random.Random(1), [True, True]
    for _ in range(400):
        pairs = tuple({mask(rng.sample(range(1, 10), 2)) for _ in range(rng.randrange(1, 25))})
        small = next(len(c) for c in subsets(range(1, 10), 9) if not among(pairs, mask(c)))
        cov = least(pairs, 9)
        good[0] &= size(cov) == small and not among(pairs, cov) and matching(cov, pairs) is not None
        f, m = rng.randrange(1, 4), rng.randrange(2, 10)
        liars = rng.sample(range(1, m + 1), rng.randrange(m))
        points = shares(mask(range(1, m + 1)), liars[::2], rng.sample(range(1, 12), rng.randrange(f + 1)), liars[1::4])
        near = {missed(b, points) for b in itertools.combinations(points, f + 1) if size(missed(b, points)) <= (m - f - 1) // 2}
        base = decode(points, f)
        good[1] &= near == (set() if base is None else {missed(base, points)})
    want("least covers, each with its pairs for Match", good[0])
    want("Decode", good[1])
    if failed:
        raise SystemExit("a check failed")
