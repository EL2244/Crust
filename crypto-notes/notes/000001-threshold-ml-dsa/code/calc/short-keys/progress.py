"""Jobs of r rounds that a scheduler can start before one completes (proofs/nilas.md, section 8), by search of
all schedules with no late offer in small groups, beside the bound binom(N - T + r, r). A second search lets N - T parties send false
replies, tested on arrival or only once a round is whole, beside binom(N - T + r, r) and binom(N - T + r + 1, r + 1).
All bounds are cut at binom(N, T).

Run: python3 progress.py
"""
import itertools
import sys
from functools import lru_cache
from math import comb

sys.setrecursionlimit(100000)


def most_jobs(n, t, r):
    def canon(jobs):
        mark = {p: tuple(sorted((k, p in wait) for members, k, wait in jobs if p in members)) for p in range(n)}
        name = {p: i for i, p in enumerate(sorted(range(n), key=mark.get))}
        rename = lambda ps: tuple(sorted(name[p] for p in ps))
        return tuple(sorted((rename(members), k, rename(wait)) for members, k, wait in jobs))

    @lru_cache(None)
    def go(jobs):
        busy = {p for _, _, wait in jobs for p in wait}
        free = [p for p in range(n) if p not in busy]
        if len(free) >= t:
            return 1 + max(go(canon(jobs + ((c, 1, c),))) for c in itertools.combinations(free, t))
        best = 0
        for i, (members, k, wait) in enumerate(jobs):
            for p in wait:
                rest = tuple(x for x in wait if x != p)
                if not rest and k == r:
                    continue
                job = (members, k, rest) if rest else (members, k + 1, members)
                best = max(best, go(canon(jobs[:i] + (job,) + jobs[i + 1:])))
        return best

    return go(())


def most_jobs_with_lies(n, t, r, on_arrival):
    """A false reply that is tested on arrival counts as no reply. One that is tested with its whole round ends the job and
    shows the first liar. An identified party is never free again, and no other job is cancelled."""
    cheats = set(range(n - t))

    @lru_cache(None)
    def go(jobs, named):
        busy = {p for _, _, wait, _ in jobs for p in wait}
        free = [p for p in range(n) if p not in busy and p not in named]
        if len(free) >= t:
            return 1 + max(go(tuple(sorted(jobs + ((c, 1, c, ()),))), named) for c in itertools.combinations(free, t))
        best = 0
        for i, (members, k, wait, bad) in enumerate(jobs):
            others = jobs[:i] + jobs[i + 1:]
            for p in wait:
                rest = tuple(x for x in wait if x != p)
                for lie in ([False, True] if p in cheats else [False]):
                    lied = tuple(sorted(bad + (p,))) if lie else bad
                    if lie and on_arrival:
                        if p not in named:
                            best = max(best, go(jobs, named | {p}))
                    elif rest:
                        best = max(best, go(tuple(sorted(others + ((members, k, rest, lied),))), named))
                    elif lied:
                        best = max(best, go(others, named | {lied[0]}))
                    elif k < r:
                        best = max(best, go(tuple(sorted(others + ((members, k + 1, members, ()),))), named))
        return best

    return go((), frozenset())


for n, t, r in [(3, 2, 1), (5, 3, 1), (3, 2, 3), (4, 3, 2), (4, 3, 3), (4, 2, 3), (5, 4, 3), (5, 3, 2)]:
    print(f"{t} of {n}, {r} rounds: search {most_jobs(n, t, r)}, bound {min(comb(n - t + r, r), comb(n, t))}")
for n, t, r in [(3, 2, 1), (4, 2, 1), (5, 3, 1), (3, 2, 2), (4, 3, 2)]:
    print(f"{t} of {n}, {r} rounds, false replies: on arrival {most_jobs_with_lies(n, t, r, True)}, "
          f"bound {min(comb(n - t + r, r), comb(n, t))}; on whole rounds {most_jobs_with_lies(n, t, r, False)}, "
          f"bound {min(comb(n - t + r + 1, r + 1), comb(n, t))}")
for t, n in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]:
    print(f"{t} of {n}, 3 rounds: bounds {min(comb(n - t + 3, 3), comb(n, t))} and {min(comb(n - t + 4, 4), comb(n, t))}")
