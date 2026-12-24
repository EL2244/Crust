# Lemma 4: tries every second spend under chained records and a set of held anchors, with hashes taken as binding.
# Epochs have E blocks, the lag is L and the chain has T blocks. "full" has all the rules; the other three runs weaken
# one.
def wins(E, L, T, mut):
    ep = lambda l: max(l - 1 - L, 0) // E
    n = w = 0
    for i in range(T):
        b = i // E
        for h1 in range(i + 1, T):
            y1 = h1 // E
            if not any(y1 - 1 <= ep(l) for l in range(i + 1, h1 + 1)):
                continue
            for h2 in range(h1, T):
                y2 = h2 // E
                for l in range(i + 1, h2 + 1):
                    x = ep(l)
                    if x < y2 - 1:
                        continue  # only held anchors are in the table
                    for e in ([x] if mut != 'e not in anchor' else range(max(y2 - 1, 0), ep(h2) + 1)):
                        n += 1
                        if y1 in (e, e + 1):
                            continue  # refused by the window test
                        runs = [lo for lo in range(x) if (lo <= b or mut == 'lo free') and not lo <= y1 < x]
                        w += bool(b >= e or mut == 'no pick' or runs)
    return n, w


for mut in ('', 'e not in anchor', 'lo free', 'no pick'):
    r = [wins(E, L, 6 * E, mut) for E in (1, 2, 3, 4, 5) for L in range(E)]
    print(mut or 'full', 'cases', sum(a for a, _ in r), 'second spends accepted', sum(b for _, b in r))
