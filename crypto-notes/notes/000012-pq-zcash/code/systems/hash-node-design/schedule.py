"""Step counts and ranks of the sync schedule (Sections BS.3 and BS.4).

Positions are in units. A stack holds the ranks of its blocks, oldest first.
"""
from statistics import median

PAGES = 8
EPOCHS_PER_YEAR = 365.25 * 86400 / (4096 * 75)


def push(stack, n):
    """Close unit n. Return the merges made and the blocks left untouched."""
    rank, merges = 1, 0
    while n & 1 and stack:
        rank = max(rank, stack.pop()) + 1
        n >>= 1
        merges += 1
    untouched = len(stack)
    stack.append(rank)
    return merges, untouched


def sessions(s, a, last):
    """Steps per page of the session [a, b), for b = a+1 .. last."""
    stack = []
    for n in range(s, a):
        push(stack, n)
    k = p = len(stack)
    steps, out = 0, []
    for n in range(a, last):
        merges, untouched = push(stack, n)
        steps += 1 + merges
        p = min(p, untouched)
        total = steps + len(stack) - max(p, 1)  # with the prefix merges
        assert total == 2 * (n + 1 - a) + k - max(p, 1)
        out.append(total)
    return out


def due(m, s, a, b):
    return m * sessions(s, a, b)[-1] + m - 1 if b > a else 0


def page_rank(units):
    """The greatest rank of a page's last prefix, for a counter started at 0."""
    stack, worst = [], 0
    for n in range(units):
        push(stack, n)
        rank = stack[0]
        for block in stack[1:]:
            rank = max(rank, block) + 1
        worst = max(worst, rank)
    return worst


N = 130
for a in range(N):
    from_zero = sessions(0, a, N)
    for s in range(a + 1):
        assert all(x <= y for x, y in zip(sessions(s, a, N), from_zero))
print(f"Up to {N} units: the formula for due holds, and no start costs more than start 0.")

for name, un in (("small", 13), ("large", 10)):
    print(f"{name} parameter set, {un} epochs per unit, {PAGES} pages")
    units = int(20 * EPOCHS_PER_YEAR / un)
    online = [due(PAGES, 0, n, n + 1) for n in range(units)]
    print(f"  one unit, first 20 years: median {median(online):.0f} steps, at most {max(online)}")
    for years in (1, 10):
        low = int(years * EPOCHS_PER_YEAR / un)
        print(f"  rebuilding {years} year(s), {low} or {low + 1} units:"
              f" {due(PAGES, 0, 0, low)} or {due(PAGES, 0, 0, low + 1)} steps"
              f" ({due(1, 0, 0, low)} or {due(1, 0, 0, low + 1)} for one page)")
    print(f"  greatest rank of a page in 8,192 epochs: {page_rank(8192 // un)}")
