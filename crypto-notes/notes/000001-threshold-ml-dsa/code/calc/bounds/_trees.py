"""Wagner's tree on challenges (proofs/lower-bounds/open-sessions.md), with a list of targets of its own size, a price
for each listed challenge, and one list shared by all sessions if the adversary can give each session any listed challenge."""
import importlib.util
import os
from functools import lru_cache

spec = importlib.util.spec_from_file_location("sessions", os.path.join(os.path.dirname(os.path.abspath(__file__)), "open-sessions.py"))
sessions = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sessions)
N = 256


@lru_cache(maxsize=None)
def meets(blocks, n, tau):
    """log2 of the chance that 2^len(blocks) challenges cancel block by block, as the tree joins them."""
    j = len(blocks)
    if blocks == (n,):
        return -sessions.ball(n, tau)
    return float(sessions.chance(2 ** j, [(b, sessions.groups(2 ** j, l + 1)) for l, b in enumerate(blocks)], n - sum(blocks), n, tau)) if j else 0.0


def sizes(blocks, n, tau, s, t, shared):
    """log2 of the lists at each level: those of listed challenges alone, and the one that holds the targets. A shared list is
    joined with itself, and the two orders of a pair are one entry."""
    p = [meets(blocks[:j], n, tau) for j in range(len(blocks) + 1)]
    listed = [2 ** j * s + p[j] - shared * (2 ** j - 1) for j in range(len(blocks))]
    return listed, [t + (2 ** j - 1) * s + p[j] - shared * (2 ** j - 1 - j) for j in range(len(blocks) + 1)]


def work(blocks, tau, shared, price=0.0, solutions=0.0):
    """log2 of hash calls and list entries for 2^solutions expected solutions, at the best size 2^s of the listed challenges,
    each of which costs 2^price calls."""
    a = len(blocks)

    def at(s):
        t = solutions - sizes(blocks, N, tau, s, 0.0, shared)[1][a]
        listed, held = sizes(blocks, N, tau, s, t, shared)
        many = [0.0 if shared else sessions.log2(2 ** (a - j) - 1) for j in range(a)]
        return sessions.total([x + m + (price if j == 0 else 0) for j, (x, m) in enumerate(zip(listed, many))] + held[:a])

    low, high = 0.0, 140.0
    for _ in range(60):  # the work is convex in s
        x, y = low + (high - low) / 3, high - (high - low) / 3
        low, high = (low, y) if at(x) < at(y) else (x, high)
    return at(low)


def best(start, tau, shared, price=0.0, solutions=0.0):
    """A local search for the blocks: move coordinates from one block to another while the work falls."""
    blocks, cost = start, work(start, tau, shared, price, solutions)
    for step in (4, 1):
        moved = True
        while moved:
            moved = False
            for i in range(len(blocks)):
                for j in range(len(blocks)):
                    b = list(blocks)
                    b[i], b[j] = b[i] + step, b[j] - step
                    if i != j and b[j] >= 0 and work(tuple(b), tau, shared, price, solutions) < cost - 1e-6:
                        blocks, cost, moved = tuple(b), work(tuple(b), tau, shared, price, solutions), True
    return blocks, cost
