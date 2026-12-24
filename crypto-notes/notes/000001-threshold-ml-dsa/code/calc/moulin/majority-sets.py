"""How the coordinator of majority Moulin chooses sets beside cheaters.

Run, from code/calc/moulin: python3 majority-sets.py   (about a minute)

It holds the algorithms Judge, Note and Choose of specs/moulin-majority.md and the rule of
specs/moulin-majority-ahead.md (keys before sets), and plays them against a search over all single moves
of the cheaters at small sizes and against random cheaters at 17 of 25. Lists of shares have one
coordinate. Controls weaken one rule and must end in a loop or in blame on an honest party.
"""
import itertools
import math
import random
import sys
from functools import lru_cache

import _majority_swap as swap
from _majority_shamir import at, fits, inv

M = 10007
sys.setrecursionlimit(100000)
failed = []


def want(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


def bound(t, n, j):
    f, e = (t - 1) // 2, n - t
    j0 = min(f, e) // 2
    return j if j <= j0 else j0 + 1 + (j if 2 * j <= e else e - j + math.comb(2 * j - e + 2, 2) - 1)


@lru_cache(None)
def decode(points, f):
    """Berlekamp-Welch. It gives f + 1 points of the decoded polynomial, or None."""
    e = (len(points) - f - 1) // 2
    if e < 0:
        return None
    rows = [[pow(x, r, M) for r in range(f + e + 1)] + [-y * pow(x, r, M) % M for r in range(e)] + [y * pow(x, e, M) % M] for x, y in points]
    done = {}
    for k in range(f + 2 * e + 1):
        pivot = next((r for r in rows if r[k]), None)
        if pivot:
            pivot = [x * inv(pivot[k], M) % M for x in pivot]
            clear = lambda r: [(a - r[k] * b) % M for a, b in zip(r, pivot)]
            rows, done = [clear(r) for r in rows], {**{j: clear(r) for j, r in done.items()}, k: pivot}
    if any(any(r) for r in rows):
        return None
    locator = [done[f + e + 1 + r][-1] if f + e + 1 + r in done else 0 for r in range(e)] + [1]
    kept = dict([p for p in points if sum(a * pow(p[0], r, M) for r, a in enumerate(locator)) % M][: f + 1])
    return kept if sum(at(kept, x, M) != y for x, y in points) <= e else None


@lru_cache(None)
def judge(points, f, known, match, slack=0):
    """It gives the new set of identified parties, and whether the coordinate stays open."""
    while True:
        rest = {x: y for x, y in points if x not in known}
        if fits(rest, f, M):
            return known, False
        aside = [p for p in match if not p & known]
        y = tuple((x, v) for x, v in rest.items() if not any(x in p for p in aside))
        g = decode(y, f)
        if g is None or sum(at(g, x, M) == v for x, v in y) < 2 * f + 1 - len(known) - len(aside) - slack:
            return known, True
        known = known | {x for x, v in rest.items() if at(g, x, M) != v}


steps = [0]


def among(pairs, out):
    return tuple(p for p in pairs if not p & out)


def apart(pairs):
    out = []
    for p in pairs:
        if not any(p & x for x in out):
            out.append(p)
    return out


def naive_cover(pairs, size):
    steps[0] += 1
    if not pairs or size <= 0:
        return None if pairs else set()
    for i in sorted(pairs[0]):
        rest = naive_cover(among(pairs, {i}), size - 1)
        if rest is not None:
            return rest | {i}
    return None


def quick_cover(pairs, size):
    """It takes the neighbour of a leaf, opens a cycle at once, and else branches on a highest degree."""
    steps[0] += 1
    if not pairs or size <= 0 or len(apart(pairs)) > size:
        return None if pairs else set()
    near = {}
    for p in pairs:
        for i in p:
            near.setdefault(i, set()).update(p - {i})
    leaf = next((i for i in sorted(near) if len(near[i]) == 1), None)
    top = max(sorted(near), key=lambda i: len(near[i]))
    choices = [near[leaf]] if leaf else [{top}] if len(near[top]) == 2 else [{top}, near[top]]
    for take in choices:
        rest = quick_cover(among(pairs, take), size - len(take)) if len(take) <= size else None
        if rest is not None:
            return rest | take
    return None


def least(pairs, most, cover=quick_cover):
    if most < 0:
        return None
    return next((c for c in (cover(pairs, s) for s in range(most + 1)) if c is not None), None)


def matching(cover, pairs):
    if not cover:
        return []
    for p in (x for x in pairs if cover[0] in x):
        rest = matching([i for i in cover if i not in p], among(pairs, p))
        if rest is not None:
            return [p] + rest
    return None


# A state is (identified, pairs, late, suspects, wide, stuck).
START = (frozenset(), (), (), frozenset(), False, False)


def choose(state, t, n, cut="", cover=quick_cover):
    known, pairs, late, suspects, wide, stuck = state
    f, e = (t - 1) // 2, n - t
    marked = known | set(late) | suspects
    if suspects and len(marked) + len(apart(among(pairs, marked))) > min(f, e) // 2:
        wide, suspects = True, frozenset()
    wide = wide and 2 * len(known) < f and cut != "wide"
    out = known | suspects
    for i in reversed(late):
        if least(among(pairs, out | {i}), e - len(out | {i}), cover) is None:
            break
        out = out | {i}
    live = among(pairs, out)
    for j in reversed(range(len(apart(live)) + 1)):
        both = apart(live)[:j]
        more = out.union(*both)
        found = least(among(live, more), e - len(more), cover)
        if found is not None and not stuck:
            match = tuple(both + matching(sorted(found), among(live, more)))
            allowed = [i for i in range(1, n + 1) if i not in more | found]
            return (known, pairs, late, suspects, wide, stuck), match, allowed if wide else allowed[:t]
    return state, (), None


def note(state, match, finding, t, n, cut=""):
    known, pairs, late, suspects, wide, stuck = state
    f, (kind, what), before = (t - 1) // 2, finding, known
    if kind == "pair" and what not in pairs:
        pairs += (what,)
    known = known | {i for i in range(1, n + 1) if sum(i in p for p in pairs) > f} | ({what} if kind == "cheater" else set())
    if kind == "silent":
        late = tuple(i for i in late if i != what) + (what,)
    if kind == "list":
        known, still_open = judge(what, f, known, match, 1 if cut == "threshold" else 0)
        if still_open and known == before:
            g = None if wide else decode(what, f)
            if wide:
                stuck, late = not late, late[1:]
            elif g is not None:
                suspects = suspects | {x for x, v in what if at(g, x, M) != v}
            else:
                wide, suspects = True, frozenset()
    return known, pairs, late, suspects, wide, stuck


def shaped(signers, on_other, through, stray):
    """True shares are 0. Some cheaters move to a polynomial through chosen honest points, others stray."""
    value = lambda i: math.prod(i - a for a in through) % M if i in on_other else pow(7, 3 * i + 11, M) if i in stray else 0
    return tuple((i, value(i)) for i in signers)


def subsets(items, most):
    return [c for k in range(most + 1) for c in itertools.combinations(items, k)]


def lists(signers, bad, f):
    here, good = [i for i in signers if i in bad], [i for i in signers if i not in bad]
    for liars in subsets(here, len(here))[1:]:
        for on_other in subsets(liars, len(liars)):
            for through in subsets(good, f) if on_other else [()]:
                points = shaped(signers, on_other, through, set(liars) - set(on_other))
                if not fits(dict(points), f, M):
                    yield "list", points


class Broken(Exception):
    pass


def longest(start, moves, bad):
    known, live = {}, set()

    def search(state):
        if state in known:
            return known[state]
        if state[0] - bad:
            raise Broken("an honest party is blamed")
        if state in live:
            raise Broken("a loop")
        live.add(state)
        known[state] = max((1 + search(x) for x in set(moves(state))), default=0)
        live.discard(state)
        return known[state]

    return search(start)


def worst(t, n, j, cut=""):
    def moves(state):
        state, match, signers = choose(state, t, n, cut)
        if signers is None:
            raise Broken("no set")
        here = [i for i in signers if i in bad]
        found = [(k, i) for k in ("cheater", "silent") for i in here]
        found += [("pair", frozenset((i, x))) for i in here for x in signers if x != i]
        return (note(state, match, x, t, n, cut) for x in itertools.chain(found, lists(signers, bad, (t - 1) // 2)))

    best = 0
    for bad in map(frozenset, itertools.combinations(range(1, n + 1), j)):
        best = max(best, longest(START, moves, bad))
    return best


def worst_keys_first(t, n, j, cut=""):
    """A state is (identified, queue, wide). Pairs arise before the set is picked, and last one batch."""
    f = (t - 1) // 2

    def moves(state):
        known, queue, wide = state
        wide = wide and 2 * len(known) < f and cut != "wide"
        invited = [i for i in range(1, n + 1) if i not in known]
        for i in reversed(queue):
            if len(invited) > t and i in invited:
                invited.remove(i)
        edges = [frozenset(p) for p in itertools.combinations(invited, 2) if set(p) & bad]
        for pairs in subsets(edges, len(edges)):
            cover = least(pairs, len(invited) - t)
            if cover is None:
                yield known, (), wide
                continue
            match = () if cut == "aside" else tuple(matching(sorted(cover), pairs))
            allowed = [i for i in invited if i not in cover]
            for i in allowed:
                if i in bad:
                    yield known | {i}, queue, wide
                    yield known, tuple(x for x in queue if x != i) + (i,), wide
            for _, points in lists(allowed if wide else allowed[:t], bad, f):
                more, _ = judge(points, f, known, match)
                yield (more, queue, wide) if more != known else (known, () if wide else queue, True)

    best = 0
    for bad in map(frozenset, itertools.combinations(range(1, n + 1), j)):
        best = max(best, longest((frozenset(), (), False), moves, bad))
    return best


def outcome(search, *args):
    try:
        return search(*args)
    except Broken as e:
        return str(e)


def random_cheaters(t, n, j, rng):
    """Each failure is a lie that replay identifies, a dispute, or a false share after the commit point."""
    bad, state, count = set(rng.sample(range(1, n + 1), j)), START, 0
    while True:
        state, match, signers = choose(state, t, n)
        here = [i for i in signers if i in bad]
        if not here:
            return count
        i, kind = rng.choice(here), rng.choices(("cheater", "pair", "list"), (115, 59, 29))[0]
        other = rng.choice([x for x in signers if x != i])
        what = {"cheater": i, "pair": frozenset((i, other)), "list": shaped(signers, (), (), {i})}[kind]
        state, count = note(state, match, (kind, what), t, n), count + 1
        assert state[0] <= bad


def two_committees(old, new, bad, late, pairs):
    """Covers with fewest old parties, and those that let a false list identify nobody."""
    f, g = (len(old) - 1) // 3, (len(new) - 1) // 3
    degree, ends = (len(old) - f - 1) // 2, sorted(set().union(*pairs))
    covers = [set(c) for c in subsets(ends, len(ends)) if all(p & set(c) for p in pairs)]
    covers = [c for c in covers if len(c & old) <= f and len((c | late) & new) <= g]
    covers = [c for c in covers if len(c & old) == min(len(x & old) for x in covers)]
    blind = [c for c in covers if any(not judge(p, degree, frozenset(), ())[0] for _, p in lists(sorted(old - c), bad, degree))]
    return [sorted(c) for c in covers], [sorted(c) for c in blind]


if __name__ == "__main__":
    print("1. The bound on failed sets")
    for t, n in ((3, 5), (7, 10), (17, 25), (67, 100), (86, 128)):
        f = (t - 1) // 2
        print(f"  {t} of {n}, {f} cheaters: {bound(t, n, f)}; with keys before sets {f + 1}; ROAST beside {n - t}: {n - t}")
    print("  17 of 25, 1 to 8 cheaters:", [bound(17, 25, j) for j in range(1, 9)])

    print("2. The worst run over all single moves")
    for t, n, j in ((3, 4, 1), (3, 5, 1), (4, 6, 1), (5, 7, 1), (5, 7, 2), (6, 8, 2)):
        got = outcome(worst, t, n, j)
        want(f"{t} of {n}, {j} cheaters: {got} failed sets, bound {bound(t, n, j)}", isinstance(got, int) and got <= bound(t, n, j))
    for cut, name in (("wide", "no wide set"), ("threshold", "the decoder's threshold one lower")):
        got = outcome(worst, 5, 7, 2, cut)
        want(f"control, {name}, 5 of 7: {got}", isinstance(got, str))
    for t, n, j in ((3, 4, 1), (3, 5, 1), (5, 7, 1), (5, 7, 2)):
        got = outcome(worst_keys_first, t, n, j)
        want(f"keys before sets, {t} of {n}, {j} cheaters: {got} failed batches, bound {j + 1}", isinstance(got, int) and got <= j + 1)
    for cut, name in (("wide", "no wide set"), ("aside", "no pairs set aside")):
        got = outcome(worst_keys_first, 5, 7, 2, cut)
        want(f"control, keys before sets, {name}, 5 of 7: {got}", isinstance(got, str))

    print("3. Cheaters who lie at random, 400 placements")
    rng = random.Random(5)
    for t, n, j in ((3, 5, 1), (17, 25, 1), (17, 25, 4), (17, 25, 8)):
        runs = [random_cheaters(t, n, j, rng) for _ in range(400)]
        want(f"{t} of {n}, {j} cheaters: mean {sum(runs) / 400:.2f}, worst {max(runs)}, bound {bound(t, n, j)}", max(runs) <= bound(t, n, j))

    print("4. The search for a clean set at 17 of 25, with no identification")
    every = math.comb(25, 17)
    print(f"  sets in all: {every}")
    for j in range(1, 9):
        clean = math.comb(25 - j, 17)
        a, b = every / clean, (every + 1) / (clean + 1)
        print(f"  {j} cheaters: {clean} clean sets; mean draws {a:.1f} ({swap.search(a) / 1e6:.0f} MB under the plain swap of engines), {b:.1f} with no repeat")

    print("5. Steps of the search for a cover, at 86 of 128")
    last = None
    for k in (26, 27, 28, 29, 30):
        state = (frozenset(), tuple(frozenset((i, 64 + i)) for i in range(1, k + 1)), (), frozenset(), False, False)
        count = []
        for cover in (naive_cover, quick_cover):
            steps[0] = 0
            choose(state, 86, 128, cover=cover)
            count.append(steps[0])
        print(f"  {k} disjoint pairs: plain branching {count[0]} steps, branching on degrees {count[1]}")
        grows, last = last and count[0] / last, count[0]
    print(f"  each further pair multiplies the first count by {grows:.2f}, so 33 pairs take over 10^7 steps ({last * 4**3:.1e})")
    most = 0
    for _ in range(60):
        pairs = list({frozenset((i, rng.choice([x for x in range(1, 129) if x != i]))) for i in range(1, 43) for _ in range(3)})
        steps[0] = 0
        least(tuple(sorted(pairs, key=sorted)), 42)
        most = max(most, steps[0])
    want(f"branching on degrees, 60 random graphs of 42 cheaters: at most {most} steps, under 1.47^42 = {1.47**42:.1e}", most < 1.47**42)

    print("6. Dispute pairs across two committees")
    for old, new, bad, late, pairs in ((4, 7, {1, 5, 6}, {5}, ((1, 11), (2, 6))), (7, 7, {1, 2, 8, 9}, set(), ((1, 10), (3, 8), (4, 9)))):
        covers, blind = two_committees(set(range(1, old + 1)), set(range(old + 1, old + new + 1)), bad, late, list(map(set, pairs)))
        print(f"  {old} to {new}, cheaters {sorted(bad)}, late {sorted(late)}, pairs {pairs}: covers {covers}")
        want(f"after {blind} a false list identifies nobody, so the same run can repeat", 0 < len(blind) < len(covers))
    print(f"  remembering failed covers can take {math.comb(15, 7) - 1} runs at 25 parties")
    if failed:
        raise SystemExit("a check failed")
