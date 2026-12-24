"""The walk of Theorem 2 in proofs/lower-bounds/robust.md (section 3), played against ROAST's rule.

Run:  python3 robust-walk.py      (under a minute)

N = 3f + 1 parties, none corrupt. A round goes to the whole list of its session and ends when all have answered. A held
party answers nothing until it is released, and then answers all that it owes. All others answer at once. The
coordinator opens a session on the parties that owe no answer whenever there are 2f + 1. The first session has 2f + 1
parties or all N, and the count of sessions includes it. The play is exact and uses no coins.
"""
import sys
from functools import lru_cache
from math import prod

failed, count = [], 0


def check(name, holds, shown=""):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + (": " + shown if shown else ""), flush=True)
    if not holds:
        failed.append(name)


def best(f, rounds):
    """Radices with the largest product under the premises of the theorem, the smallest first."""
    @lru_cache(None)
    def top(levels, left):
        return max([()] + [(x + 1,) + top(levels - 1, left - x) for x in range(1, left + 1)], key=prod) if levels else ()

    return tuple(sorted(top(f, min(rounds, 2 * f + 1))))


def allowed(f, rounds, r):
    n = 3 * f + 1
    return len(r) <= f and min(r) >= 2 and r[0] == min(r) <= n - 2 * f + 1 and sum(r) - len(r) <= rounds and sum(r) + f - len(r) <= n


def steps(r):
    """The reflected Gray code on the radices r, with r[0] on top: the level that changes, its old digit and its new one."""
    digit, way = [0] * len(r), [1] * len(r)
    while True:
        level = len(r) - 1
        while level >= 0 and not 0 <= digit[level] + way[level] < r[level]:
            way[level] = -way[level]
            level -= 1
        if level < 0:
            return
        digit[level] += way[level]
        yield level, digit[level] - way[level], digit[level]


def play(f, rounds, r, first, walk=None, hold=True):
    """Sessions that open until one ends or the walk ends, whether one ended, and the most rounds that a session ended."""
    n, j = 3 * f + 1, len(r)
    spare = iter(range(n))  # the first list is 0 to first - 1
    pools = [[next(spare) for _ in range(r[0])]] + [[next(spare)] for _ in r[1:]]
    further = [next(spare) for _ in range(f - j)]
    assert max(further + [pool[-1] for pool in pools]) < first
    for pool, size in zip(pools[1:], r[1:]):
        pool += [next(spare) for _ in range(size - 1)]
    owes, lists, done, waits = [[] for _ in range(n)], [], [], []
    held, owing = 0, 0

    def send(s):
        """Sends rounds of session s until one waits. True if the session ends."""
        nonlocal owing
        while done[s] < rounds:
            left = lists[s] & held
            if left:
                waits[s] = left.bit_count()
                owing |= left
                while left:
                    low = left & -left
                    owes[low.bit_length() - 1].append(s)
                    left ^= low
                return False
            done[s] += 1
        return True

    def release(p):
        nonlocal held, owing
        held &= ~(1 << p)
        owing &= ~(1 << p)
        owed, owes[p], ended = owes[p], [], False
        for s in owed:
            waits[s] -= 1
            if waits[s] == 0:
                done[s] += 1
                ended |= send(s)
        return ended

    def start(members):
        lists.append(members), done.append(0), waits.append(0)

    for p in further + [pool[0] for pool in pools]:
        held |= 1 << p
    start((1 << first) - 1)
    ended = send(0)
    for level, old, new in walk or steps(r):
        free = ((1 << n) - 1) & ~owing
        assert free.bit_count() == 2 * f + 1 and not free & held  # the rule opens a session, and its list is forced
        start(free)
        if not hold:
            ended = send(len(lists) - 1)
            break
        held |= 1 << pools[level][new]
        send(len(lists) - 1)
        assert owing.bit_count() == f + 1  # so no further session opens before the release
        ended = release(pools[level][old])
        if ended:
            break
    if not ended:
        assert n - owing.bit_count() == 2 * f + 1
        start(((1 << n) - 1) & ~owing)
    return len(lists), ended, max(done)


print("The printed cases, with radices of the largest product")
for f, rounds in ((8, 12), (8, 19), (33, 19)):
    r = best(f, rounds)
    total = sum(r) - len(r)
    for first in (2 * f + 1, 3 * f + 1):
        name = f"N = {3 * f + 1}, R = {rounds}, first list of {first}"
        opened, ended, most = play(f, rounds, r, first)
        check(f"{name}: the product of {len(r)} radices is {prod(r):,}, and no session ends in the walk",
              allowed(f, rounds, r) and not ended and opened >= prod(r), f"{opened:,} sessions open")
        check(f"{name}: the sum of r - 1 is {total}, and a session ends one round less", most == total - 1, f"{most} rounds")
        opened, ended, _ = play(f, total - 1, r, first)
        check(f"{name}: with {total - 1} rounds a session ends before the product is reached", ended and opened < prod(r), f"after {opened:,} sessions")


def radices(levels, left):
    for x in range(1, left + 1):
        yield (x + 1,)
        if levels > 1:
            yield from ((x + 1,) + rest for rest in radices(levels - 1, left - x))


print("\nAll radices that the theorem allows, in each order with a smallest one on top, at R equal to the sum and one under it")
for f in range(1, 7):
    cases = [r for r in radices(f, 2 * f + 1) if allowed(f, sum(r) - len(r), r)]
    holds = inside = fewer = tried = 0
    for r in cases:
        total = sum(r) - len(r)
        for first in (2 * f + 1, 3 * f + 1):
            holds += play(f, total, r, first)[0] >= prod(r)
            if total > 1:
                opened, ended, _ = play(f, total - 1, r, first)
                tried += 1
                inside += ended and opened <= prod(r)
                fewer += opened < prod(r)
    check(f"f = {f}: the product is reached in all {2 * len(cases):,} plays, and one round less ends a session inside the walk in all {tried:,}",
          holds == 2 * len(cases) and inside == tried, f"{fewer:,} of these open fewer sessions than the product, and the others as many")

print("\nControls")
opened, ended, _ = play(8, 12, best(8, 12), 17, hold=False)
check("control: if no party of the new list is held, this session ends at once", ended and opened == 2, f"{opened} sessions")
opened, ended, _ = play(8, 12, best(8, 12), 17, walk=[(7, 0, 1), (7, 1, 0), (7, 0, 1)])
check("control: a walk that comes back to earlier digits ends the session that opened there", ended and opened == 3, f"{opened} sessions")

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(1 if failed else 0)
