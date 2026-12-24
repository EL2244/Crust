#!/usr/bin/env python3
"""Checks every allowed shape of era: w <= 4 labels, k <= 5 lookups, 3 to 126 epochs.

The inner nodes that contain an epoch, added units included, have distinct label slots in 1..w.
Exactly one node of the schedule ends at each boundary, and two nodes are nested or disjoint.
The script also counts the nodes of an era.
"""

from math import comb


def segment(a, w, k):
    """The nodes (start, end, label slot) of the segment that starts at epoch a."""
    if w == 0 or k == 0:
        return []
    m = a + comb(w - 1 + k, k)
    return [(a, m, w)] + segment(a, w - 1, k) + segment(m, w, k - 1)


counts = {}
for w in range(1, 5):
    for k in range(1, 6):
        Q = comb(w + k, k)
        if not 3 <= Q <= 126:
            continue
        schedule = segment(0, w, k) + [(0, Q, w + 1)]  # the last is the era node
        assert sorted(b for _, b, _ in schedule) == list(range(1, Q + 1))
        for a, b, _ in schedule:
            for c, d, _ in schedule:
                assert b <= c or d <= a or (a <= c and d <= b) or (c <= a and b <= d)
        added = [(b - 1, b, slot - 1) for a, b, slot in schedule if b - a > 1]
        for y in range(Q):
            slots = [s for a, b, s in schedule[:-1] + added if a <= y < b]
            assert len(set(slots)) == len(slots) and 1 <= min(slots) and max(slots) <= w
        counts[w, k] = len(schedule) + len(added)
most = max(counts, key=counts.get)
print("shapes ok", len(counts))
print(f"most nodes in an era: {counts[most]}, at (w, k) = {most}")
