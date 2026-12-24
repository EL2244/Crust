#!/usr/bin/env python3
# Three checks for sections 9 and 10 of proofs/adaptive-moulin-majority-ahead.md.
# (1) A search over all schedules of claims, repairs, reads, lost disks and erasure on a chain, at N = 4.
# (2) An identified party that is carried over to a committee where it is honest frames an honest party at 5 of 7.
# (3) The rounds of requests after which all sound places hold their rows, in the worst case.
# Run: python3 code/calc/security/adaptive-ahead-claims.py
# Expected output: adaptive-ahead-claims.out
import random
from itertools import combinations

T, F = 3, 1


def search(members, votes, budget=1, trigger=T, cross=False, drop=False, wide=False, leave=False):
    """members[k]: machines of committee k. votes: the committees in the order in which they vote.
    A state holds: chain (index into votes), born (committees with keys), the places that hold a row, ever held one,
    are erased, are faulty, the set S' of the one resharing to each committee, and the pairs (machine, committee) with
    enough claims. The wide model allows more than the rules do: a place that ever held a row is heard for ever, a
    resharing may run at any time, and a place may erase at any time after the trigger could have reached it. This
    covers late views and all ways to collect claims. In the narrow model all views are current and only present
    holders are heard, so each loss that it finds is a real run. Last block b names votes[b] as voters and votes[b + 1]
    as next. With leave, a machine that is no longer named erases on any committee that votes after its last naming."""
    machines = sorted(set().union(*members))
    first, none = frozenset((0, x) for x in members[0]), frozenset()
    start = (0, 1, first, none, none, none, (members[0],) + (None,) * (len(members) - 1), none)

    def later(chain, k):
        a = max((i for i in range(chain + 1) if votes[i] == k), default=chain)
        return {votes[i] for i in range(a + 1, chain + 1)}

    def left(chain, x):
        named = [b for b in range(chain + 1) if any(x in members[k] for k in votes[b:b + 2])]
        return set(votes[named[-1]:chain + 1]) if leave and named and named[-1] < chain else set()

    def settle(s):
        chain, born, rows, ever, gone, bad, took, enough = s
        for x, i in sorted(enough):
            for k in range(born):
                if x in members[k] and (k, x) not in gone | bad and i in later(chain, k) | left(chain, x):
                    gone, rows = gone | {(k, x)}, rows - {(k, x)}
                    if drop:
                        enough = enough - {(x, k)}
        return chain, born, rows, ever, gone, bad, took, enough

    def whole(s):
        _, born, rows, _, gone, bad, took, _ = s
        for k in range(born):
            if took[k] is None:
                continue
            live = {x for x in members[k] if (k, x) not in gone | bad}
            hold = {x for x in live if (k, x) in rows}
            for _ in range(2):
                if len(hold) > F:
                    hold |= {u for u in live if u in took[k] or len(hold & took[k]) > F}
            if len(hold) >= T:
                return True
        return False

    def moves(s):
        chain, born, rows, ever, gone, bad, took, enough = s
        read = bad - gone
        stored = lambda y, t=took: (chain, born, rows | {y}, ever | {y} if wide else ever, gone, bad, t, enough)
        fits = lambda b: all(sum(y[0] == k for y in b) <= budget for k in range(len(members)))
        heard = [{j for j in members[k] if (k, j) in rows | ever | read or cross and any((i, j) in read for i in range(born))}
                 if took[k] is not None else set() for k in range(born)]
        if born < len(members):
            yield "K%d draws keys" % (born + 1), (chain, born + 1) + s[2:]
        if chain + 1 < len(votes) and votes[chain + 1] < born:
            yield "K%d votes" % (votes[chain + 1] + 1), (chain + 1,) + s[1:]
        for x in machines:
            live = {(k, x) for k in range(born) if x in members[k] and (k, x) not in gone}
            if live - bad and fits(bad | live):
                yield "%s is read" % x, s[:5] + (bad | live, took, enough)
            for y in sorted(live - bad):
                if fits(bad | {y}):
                    yield "%s loses K%d" % (x, y[0] + 1), (chain, born, rows - {y}, ever, gone | {y}, bad | {y}, took, enough)
                if wide and any(len(heard[i]) >= trigger for i in later(chain, y[0])):
                    yield "%s erases K%d" % (x, y[0] + 1), (chain, born, rows - {y}, ever, gone | {y}, bad, took, enough)
            for k in range(born):
                asks = wide or k in votes[:chain + 2] and not any((x, i) in enough for i in later(chain, k))
                if not wide and asks and len(heard[k]) >= trigger and (x, k) not in enough and (leave or k in votes[1:]):
                    yield "%s hears %s claim K%d" % (x, "".join(sorted(heard[k])), k + 1), s[:7] + (enough | {(x, k)},)
                if asks and x in members[k] and (k, x) not in rows | gone | bad and len(heard[k]) > F:
                    give = {j for j in members[k] - {x} if (k, j) in rows | read and (j in took[k] or x in took[k])}
                    if len(give) > F:
                        yield "%s repairs in K%d" % (x, k + 1), stored((k, x))
        for k in range(1, born):
            if took[k] is not None:
                for x in sorted(took[k]):
                    if (k, x) not in rows | gone | bad:
                        yield "%s stores in K%d" % (x, k + 1), stored((k, x))
            elif (wide or votes[chain + 1:chain + 2] == [k]) and any(
                    took[i] is not None and sum((i, x) in rows | read for x in members[i]) >= T for i in range(k)):
                ready = sorted(x for x in members[k] if (k, x) not in gone)
                for size in range(T, len(ready) + 1):
                    for S in combinations(ready, size):
                        for x in S:
                            if (k, x) not in bad:
                                yield ("resharing to %s of K%d, %s stores" % ("".join(S), k + 1, x),
                                       stored((k, x), took[:k] + (frozenset(S),) + took[k + 1:]))

    seen, level = {start: None}, [start]
    while level:
        after = []
        for s in level:
            for name, t in moves(s):
                t = settle(t)
                if t not in seen:
                    seen[t] = (s, name)
                    if not whole(t):
                        path = []
                        while seen[t]:
                            path.append(seen[t][1])
                            t = seen[t][0]
                        return len(seen), path[::-1]
                    after.append(t)
        level = after
    return len(seen), None


A, B, E = frozenset("abcd"), frozenset("abce"), frozenset("abef")
print("(1) is the key ever lost? N = 4, T = 3, one read or lost place in each committee")
for name, args, control in (("the rules, same machines", dict(members=[A, A], votes=[0, 1], wide=True), False),
                            ("the rules, one machine changes", dict(members=[A, B], votes=[0, 1], wide=True), False),
                            ("the rules, two machines change", dict(members=[A, E], votes=[0, 1], wide=True), False),
                            ("leavers erase on a committee that votes after their last naming, no fault",
                             dict(members=[A, E], votes=[0, 1], budget=0, leave=True), True),
                            ("a claim counts under any key of its machine", dict(members=[A, B], votes=[0, 1], cross=True), True),
                            ("a committee returns", dict(members=[A, A], votes=[0, 1, 0]), True),
                            ("a committee returns, and claims are dropped at erasure", dict(members=[A, A], votes=[0, 1, 0], drop=True), True),
                            ("f + 1 claims erase", dict(members=[A, B], votes=[0, 1], trigger=F + 1), True),
                            ("two faulty places", dict(members=[A, B], votes=[0, 1], budget=2), True)):
    n, path = search(**args)
    if control:
        print("    control, %s: %s" % (name, "lost in %d steps, as wanted" % len(path) if path else "DID NOT FAIL"))
        if path and "faulty" not in name:
            print("        " + "; ".join(path))
    else:
        print("    %s: %s, %d states" % (name, "FAIL " + "; ".join(path) if path else "kept", n))

p, f = 10007, 2


def judge(shares, identified):
    """Algorithm 11 of the specification with no pair set aside; a search over polynomials stands for the decoder."""
    Y = sorted(shares)
    for base in combinations(Y, f + 1):
        def at(x):
            total = 0
            for i in base:
                w = shares[i]
                for j in base:
                    if j != i:
                        w = w * (x - j) * pow(i - j, -1, p) % p
                total += w
            return total % p
        met = [i for i in Y if at(i) == shares[i]]
        if len(Y) - len(met) <= (len(Y) - f - 1) // 2:
            return [i for i in Y if i not in met] if len(met) >= 2 * f + 1 - identified else None
    return None


rng, framed = random.Random(3), [0, 0]
for _ in range(200):
    c = [rng.randrange(p) for _ in range(f + 1)]
    W = rng.sample(range(1, 8), 5)
    bad, h = W[:2], W[2:]
    d = rng.randrange(1, p)
    shares = {i: (sum(a * i**k for k, a in enumerate(c)) + (d * (i - h[0]) * (i - h[1]) if i in bad else 0)) % p for i in W}
    for stale in (0, 1):
        framed[stale] += judge(shares, stale) == [h[2]]
print("(2) 5 of 7, two cheaters: an honest party is identified in %d of 200 runs with findings kept by place (%s),"
      % (framed[0], "pass" if framed[0] == 0 else "FAIL"))
print("    and in %d of 200 with one stale entry (control: %s)" % (framed[1], "fails, as wanted" if framed[1] == 200 else "DID NOT FAIL"))


def rounds(N, wants_first=True):
    t = N - (N - 1) // 3
    d, g, worst, places = (t - 1) // 2, N - t, 0, range(1, N + 1)
    for bad in combinations(places, g):
        sound = [x for x in places if x not in bad]
        for S in combinations(places, t):
            for first in combinations(sound, t - g):
                if any(x not in S for x in first) and sum(x in S for x in first + bad) <= d:
                    continue  # a holder outside S' needed f + 1 cells from S'
                hold, cells, r = set(first), {u: set() for u in sound}, int(wants_first)
                while len(hold) < len(sound):
                    r += 1
                    for u in set(sound) - hold:
                        cells[u] |= {j for j in hold if j in S or u in S}
                    hold |= {u for u in sound if len(cells[u]) > d}
                worst = max(worst, r)
    return worst


found = [rounds(N) for N in range(4, 9)]
print("(3) rounds of requests, the first for names, at N = 4 to 8: %s; at most three: %s; control, at most two: %s"
      % (found, "pass" if max(found) <= 3 else "FAIL", "fails, as wanted" if max(found) > 2 else "DID NOT FAIL"))
