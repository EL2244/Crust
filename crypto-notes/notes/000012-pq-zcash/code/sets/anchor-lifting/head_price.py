# The price of the head proof (Section 9): changes in on-chain bytes per payment, and the block prover's seconds.
# Each range runs from an ideal layout to the prototype's. Ideal: the named words of a live line take 192/136 hash calls
# in the block proof.
# Prototype: two calls in a word item (1.5 as ports), for every line of a size from 128.
from inputs import *

SAVED = 9 - 2  # bytes: late nullifiers save eight and the shorter core one; d1 gains two
# bytes: stub, window and counts; one more merge proof. Calls: the word item's own head
LOG, MERGE_LOG, WORD = 430, 543, 8
lines = lambda m: max(128, 2 ** lg(m))
one = lambda calls: size(calls, [0, 0, 0, 0, 1, 0, 0, 0])
# a top item and a thin full item, priced as a four-slot top
two = lambda calls: size(calls, [0, 0, 0, 0, 0, 1, 0, 0])
# As a full item the head proof has no chain: 66.5 rows a line for 74.5. A column takes one call per 4,096 rows, and 40
# are opened
item_calls = lambda N: HEAD[N]['calls'] - 40 * (ceil(74.5 * N / 4096) - ceil(66.5 * N / 4096))
# The prototype grinds as a group proof does; three bits fewer take an eighth of that time
head_s = (
    lambda N, rows=74.5: HEAD[N]['bare'] * (1 - (74.5 - rows) / 74.5 * N / 1024) + (HEAD[N]['s'] - HEAD[N]['bare']) / 8
)
slot = (lambda m: TOP1 + WORD + ceil(192 / 136 * m), lambda m: TOP1 + WORD + 2 * lines(m))
item = (
    lambda m: TOP1 + item_calls(lines(m)) + ceil(192 / 136 * m),
    lambda m: TOP1 + item_calls(lines(m)) + ceil(1.5 * lines(m)),
)
base = lambda m: TOP1 + HEAD_ITEM * m
NS = (910, 300, 150, 75, 30, 16)
print('change in bytes per payment (ideal, prototype), at payments per block', list(NS))
for name, proof, calls, log in (
    ('in a spare slot', one, slot, LOG),
    ('under one more merge proof', one, slot, LOG + MERGE_LOG),
    ('as a full item', two, item, LOG),
):
    print(
        ' ' + name,
        [
            tuple(round(mean(lambda m: proof(c(m)) - one(base(m)) + log - SAVED * m, n, n // 8), 1) for c in calls)
            for n in NS
        ],
    )
# Seconds. The first number of a case is the merging that the block prover does anyway: its last two merges, its last
# one, or none
CASES = {
    'spare slot': (MERGE4 + MERGE1, lambda m, c: head_s(lines(m)) + MERGE4 + MERGE1 + block_s(slot[c](m))),
    'full item, own merges': (
        MERGE4 + MERGE1,
        lambda m, c: head_s(lines(m), 66.5) + MERGE4 + MERGE1 + block_s(item[c](m)),
    ),
    'one more merge proof': (MERGE1, lambda m, c: head_s(lines(m)) + MERGE4 + MERGE1 + block_s(slot[c](m))),
    'full item, pulled top': (0, lambda m, c: head_s(lines(m), 66.5) + block_s(item[c](m))),
}
print('seconds: with head items, then with a head proof (ideal, prototype)')
for name, (before, f) in CASES.items():
    loss = [m for m in range(2, 1025) if f(m, 1) >= before + block_s(base(m))]
    print(
        ' ' + name,
        [(round(before + block_s(base(n)), 2), round(f(n, 0), 2), round(f(n, 1), 2)) for n in NS],
        'prototype layout slower up to',
        loss[-1],
    )
for n in (910, 75, 16):
    print('tops by level of a tree over', n, [len(mg([(8, None)] * n, lv)[0]) for lv in range(6)])
# The seam type: two calls open yc and two name its words, at four rows each, with four more glue rows
print(
    'seam type: %.0f%% more rows than the other type, %d at 1,024 lines, against %d for a group proof at K = 512'
    % (100 * 20 / 74.5, 1024 * 94.5, 832 + 8 * 512 * 23)
)
