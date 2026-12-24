#!/usr/bin/env python3
"""The size of a pool on finished coins and the bytes of its signers (ideas/test-hidden/glaze-lasting-pool.md, on the steps of proofs/glaze-finished-coins.md), on the count of glaze_joined_prices.py and small_pool_prices.py.
Run: python3 glaze_finished_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Bytes are those of one party, sent; received in the mean. A new set lists the blocks that sign m messages with chance 0.99, and pays its part of a pool
of all makers for the blocks that it takes. Controls: the count returns printed prices of the groups and of the pool of squares, and a count with no Deal misses.
"""
import _small_pool as sp
import small_pool_prices as small
from _glaze_finished import *

add, listed, EL = costs.add, costs.listed, 5.5
times = lambda x, f: (x[0] * f, x[1] * f)
quartets = lambda r: up(r.k, 4)


def pool_of(r, count, deal=VALUES):
    """A pool of so many quartets by all N: the cheaper on the counts of this pool, inside the caps, of the two layouts that sp.best picks on its own counts (with no crosses and with crosses allowed), and Deal with its tags."""
    coins, w, found = 4 * count, small.weights(r.n), []
    for crossed in (False, True):
        x = sp.best(coins, r.chain, r.comb, w, crossed)
        if x:
            flags, groups, _ = x
            s, m, _, _ = sp.counts(r.chain, r.comb, flags)
            c = max(up((s + m + SLOTS_MORE) * coins, SLOTS), 4 * groups[0] + 3 * groups[1] + 2 * groups[2])
            found.append((c, c + 5 * groups[0] + 3 * groups[1] + groups[2], s * coins, (m + OPEN_MORE) * coins))
    x = min((y for y in found if y[0] <= CAPS[0] and y[1] <= CAPS[1]), key=lambda y: w[0] * y[0] + w[1] * y[1] + w[2] * y[3])
    return add(small.session(r.n, x), ((r.n - r.t) * (EL * deal * count + 32),) * 2), x[0]


def signature(r, m, count, voted=False):
    """Per signature, for a set that signs m times, on a pool of count quartets that is used up."""
    (own, blocks), s, q = small.signing(r), r.signers, quartets(r)
    calls, b = 1 / small.price(r, k=r.k)["passes"], small.enough(r, m)
    head = add(listed(s, 48 * b + 48 + 64), listed(s, 32), (KEY_PROOF + 22, (r.t - 1) * KEY_PROOF + 22 * s))
    block = (22 * q + 64 + 88 * q + 32, 22 * q + 64 * s)
    votes = (32 * s, 32 * (quorum(r.n, r.t) - 1)) if voted else (0, 0)
    return add(own, times(head, 1 / m), times(add(block, votes, times(pool_of(r, count)[0], q / count)), blocks), (0, calls * s * (88 * q + 32))), 2 / m + (3 + voted) * blocks + 2 * calls


two = lambda x, unit=1e3, f="%.0f": (f + "; " + f) % (x[0] / unit, x[1] / unit)
squares = lambda r, m: add(small.signing(r)[0], times(small.whole(r, "crossed", small.enough(r, m)), 1 / m))

if __name__ == "__main__":
    near = lambda x, y, room: all(abs(a / b - 1) <= room for a, b in zip(x, y))
    full = lambda r: small.later(r, "kinds", r.blocks)
    first = squares(small.by[221], 1)
    ok = near(full(by[142]), (95e3, 441e3), 0.01) and near(full(by[145]), (53e3, 423e3), 0.01) and near(first, (2581e3, 5160e3), 0.003)
    ok = ok and not near(pool_of(by[151], 4096, 0)[0], pool_of(by[151], 4096)[0], 0.05)
    print("controls: rows 142 and 145 %s and %s kB (printed 95; 441 and 53; 423), a first signature on row 221 %s (printed 2,581; 5,160): %s" % (two(full(by[142])), two(full(by[145])), two(first), "hold" if ok else "MISSED"))
    print("1. row, form | quartets, ciphertexts, MB of the pool, signatures | B per coin | kB per signature of a set that signs 1, 10, 100 times | rounds at 1 and 100 | attempts taken")
    for no, voted in ((151, False), (152, False), (153, False), (141, True), (142, True), (143, True), (147, True)):
        r = by[no]
        one = SLOTS // (sum(sp.counts(r.chain, r.comb)[:2]) + SLOTS_MORE) // 4
        for count in (one, 8 * one, 4096, 8192):
            w, c = pool_of(r, count)
            blocks = small.signing(r)[1]
            print("%d, %s | %d, %d, %s, %.0f | %.0f | %s | %.1f, %.1f | %.1f" % (no, "voted" if voted else "plain", count, c, two(w, 1e6, "%.1f"), count / quartets(r) / blocks, w[0] / count / 4,
                  ", ".join(two(signature(r, m, count, voted)[0]) for m in (1, 10, 100)), signature(r, 1, count, voted)[1], signature(r, 100, count, voted)[1], blocks * r.k))
    print("2. The same sets on a pool of squares of their own: row | kB per signature at 1, 10, 100 | on full pools")
    for no in (151, 152, 153, 141, 142, 143, 147):
        print("%d | %s | %s" % (no, ", ".join(two(squares(by[no], m)) for m in (1, 10, 100)), two(full(by[no]))))
    r, q = by[151], 4096
    x = signature(r, 1, q)[0]
    print("3. Row 151, one signature, 4,096 quartets, kB sent: key block %.1f, signing %.1f, pool %.1f of which Deal %.1f; memory of the points %.1f MB; blocks listed %d, taken %.2f"
          % (KEY_PROOF / 1e3, small.signing(r)[0][0] / 1e3, pool_of(r, q)[0][0] / q * small.signing(r)[1] / 1e3, 8 * EL * VALUES * small.signing(r)[1] / 1e3, EL * VALUES * q / 1e6, small.enough(r, 1), small.signing(r)[1]))
    print("   if each listed block were spent: %.0f kB; with nine values from one dealing of each maker and one opening each, Deal would take %.1f kB"
          % ((x[0] + pool_of(r, q)[0][0] / q * (small.enough(r, 1) - small.signing(r)[1])) / 1e3, (8 / 9 + 1) * EL * VALUES * small.signing(r)[1] / 1e3))
    r = by[142]
    part = lambda count: pool_of(r, count)[0][0] / count * quartets(r) * small.signing(r)[1]
    even = lambda count: ceil(pool_of(r, count)[0][0] / (236e3 - signature(r, 1, count, True)[0][0] + part(count)))
    print("4. Row 142, voted: a maker's part of the pool for a signature %.0f kB; signatures from which a pool sends under 236 kB each: %d on 504 quartets, %d on 4,096" % (part(4096) / 1e3, even(504), even(4096)))
    print("   log2 of the signatures of sets that sign once on row 151 under 2^72 listed attempts: %.1f" % (72 - log2(small.enough(by[151], 1) * by[151].k)))
    sys.exit(0 if ok else 1)
