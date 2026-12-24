#!/usr/bin/env python3
"""Sizes under V7: a group has size 8, a merge proof over slots of total size S has size S + ceil(S/32), and S is capped at 2^14."""

CAP = 2**14


def up(S):
    return S + -(-S // 32)


def tree(n, f):
    """Balanced tree of merge proofs with f slots over n groups: total size at the top, levels, merge proofs."""
    level, levels, merges = [8] * n, 0, 0
    while True:
        sums = [level[i : i + f] for i in range(0, len(level), f)]
        levels += 1
        if len(sums) == 1:
            return sum(sums[0]), levels, merges + 1
        merges += sum(len(c) > 1 for c in sums)
        level = [c[0] if len(c) == 1 else up(sum(c)) for c in sums]


for f in (2, 4):
    print('slots', f, [(n, tree(n, f)) for n in (16, 75, 910, 1700)])
print('most groups under one tree of four-slot merge proofs', max(n for n in range(1, 2048) if tree(n, 4)[0] <= CAP))
