#!/usr/bin/env python3
"""Other roads to a pool of Glaze's coins for any signer set, priced beside the pool of squares.
Run: python3 any_set_rivals.py   (from code/calc/variants; needs numpy, scipy and mpmath; about three minutes)

Bytes are those of one party, sent; received in the mean. All that is not a coin (signing, nodes, proofs on key blocks) comes from small_pool_prices.py.
No road here has a proof or a build, and no instance is priced: weights, key sizes and times of correlation generators are those of the cited tables.
A party receives T - 1 proofs on key blocks, but on the pool of squares, which keeps its printed count. Correlations for proofs by vector OLE are counted
from batches, or taken free from a second function, whose keys only part 4 sizes.
Controls: printed first signatures and later signatures come back, the saving of a merged block, the floor, the rounds on squares and the widths of returned sums meet those of lasting_late_prices.py and its engine, the fit returns row 142, published key sizes come back, and a wrong count misses.
"""
import re
from itertools import combinations

import _lasting_late as late
import _lasting_pool as engine
import _lasting_setup as setup
import _small_pool as sq
import _vole_bytes
import lasting_late_prices as ours
import small_pool_prices as small
from _glaze_groups import *
from _glaze_joined import NARROWER
from glaze_joined_prices import SLICE, full, mean_block, price, refit

by = {r.no: r for r in ROWS + NARROWER}
SHOWN, TIMES, GOAL, EL = (141, 142, 143, 221, 147), (1, 10, 100), 0.255, 5.5
add, listed, summed, handed = costs.add, costs.listed, costs.summed, costs.handed
times = lambda x, a: (a * x[0], a * x[1])
two = lambda x, unit=1e3, f="%.0f": (f + "; " + f) % (x[0] / unit, x[1] / unit)
coins = lambda r, b: 4 * up(b * r.k, 4)
slots = lambda r: sum(sq.counts(r.chain, r.comb)[:3])
calls = lambda r: 1 / price(r, k=r.k)["passes"]
keyed = lambda r: (KEY_PROOF, (r.t - 1) * KEY_PROOF)
frame = lambda r, b, rounds, tosses=3: add(keyed(r), listed(r.signers, 48 * b + 70 + 64 + tosses * 192), handed(r.signers, 32 * rounds))
one_toss = lambda r, b, rounds: add(frame(r, b, rounds, 0), listed(r.signers, 96))  # of the tosses only Glaze's own, of 96 B as in lasting_late_prices.py
floor = lambda r, b: add(small.signing(r)[0], one_toss(r, b, 0))
each = lambda r, m, pool_: add(small.signing(r)[0], times(pool_(r, small.enough(r, m), m), 1 / m))


def merged(r, x, toss=False):
    """A first signature with the range of kappa inside its one proof, in place of a proof on a key block."""
    b, more = small.enough(r, 1), [a - c for a, c in zip(ours.signing(r.no, toss, True)[0], small.signing(r)[0])]
    return add(x, more, times(add(keyed(r), listed(r.signers, 70)), -1), listed(r.signers, (48 * b + 96) * toss))


def late_on_masks(r, toss):
    """The late form with one residue for each mask and partner in place of rows, test and Check."""
    x = ours.best(r.no, "late", merged=True, toss=toss, rows=("late 256",))
    lanes, o = 3 if toss else 5, r.signers - 1
    shape = late.shape("late", r.chain, r.comb, r.k, x[1], x[2], True)
    rows = sum(a for name, a, _ in engine.fields(r.signers, *shape, "late 256", 2 * lanes * x[2]) if name in ("corrections", "early test")) + calls(r) * engine.check_call(r.signers, lanes, "late 256")[0]
    new = 16.5 * o * (48 + lanes * x[2]), 16.5 * o * (1 + lanes * calls(r))
    return add(x[0], (-rows, -rows), (new[0], new[0]), (new[1], new[1] / o)), rows, sum(new)


def squares(r, b, m):
    return small.whole(r, "crossed", b)


# ---- A: seeds from ring-LPN for each pair, tags under each verifier's key, and a check of the called coin on five lanes
PLANS = dict(zip((122880, 327680, 983040), (16.2, 17.6, 18.3)))
groups = lambda r, m: ceil(m * calls(r)) + 1
taken = lambda r, b, m: coins(r, b) * slots(r) + 4 * b + groups(r, m) * 5 * slots(r)


def seeds(r, b, m):
    call = add(summed(5 * slots(r) + 4), (5 * 3 * EL * (r.signers - 1), 5 * 3 * EL), handed(r.signers, 32))
    return add(one_toss(r, b, 11), summed(coins(r, b) * slots(r) + 5 * groups(r, m)), times(call, m * calls(r)))


# ---- a lasting module key: samples, product shares and openings, with masks of the checks at a price that the caller names
def sums(s, n, bits, cut, rows):
    """Samples and projections, which come back as sums over the integers."""
    log = ceil(log2(s))
    return n * (bits - cut) / 8 + 9 * rows, n * (bits - cut + log) / 8 + (9 + log / 8) * rows


def lasting(mask, bits=160, cut=54, rows=48, lanes=12, unit=1024):
    def pool_(r, b, m):
        s, c, word = r.signers, coins(r, b), up(bits, 8)
        n, signs = unit * up(c * slots(r), unit), c * sq.counts(r.chain, r.comb)[0]
        product = (n * (40 + (15 * s).bit_length()) / 8, EL * signs + EL * (n - signs) / s)
        checks = add(handed(s, mask * word * (rows + lanes)), (word * lanes,) * 2, (4 * word * (s - 1), 4 * word))
        return add(frame(r, b, 17), sums(s, n, bits, cut, rows), product, summed(c * slots(r) - signs), checks)
    return pool_


def apart(r):
    """A signature with the lean proofs by vector OLE, one for each verifier, less coins and less all that its pool hands out ahead."""
    y = price(r, "pairwise", k=r.k)
    return [1e3 * y[d] - y["attempts"] * c - y["ahead"] for d, c in zip(("sent", "got"), y["coins"])], y


named = lambda r, b: handed(r.signers, 385 * EL + 40 + 72 * b)  # the values for kappa, and a root and a name for each block
batches = lambda r, b: ((r.signers - 1) * _vole_bytes.correlations("pairwise", b, b, SLICE),) * 2  # for all blocks of a pool, spent or not


def by_lines(r, m, pool_, stores):
    """The same road with these proofs. The correlations come from batches, or from a second function at no bytes."""
    b = small.enough(r, m)
    key = add(named(r, b), times(batches(r, b), stores), times(add(keyed(r), listed(r.signers, 48 * b + 70)), -1))
    return add(apart(r)[0], times(add(pool_(r, b, m), key), 1 / m))


def whole(r, stores):
    """Whether these parts, on a full pool, return the price of glaze_joined_prices.py."""
    own, y = apart(r)
    b, m = y["size"] / r.k, y["size"] / y["attempts"]
    return all(abs(x + y["ahead"] - z) < 1 for x, z in zip(own, add(own, times(add(named(r, b), times(batches(r, b), stores)), 1 / m))))


# ---- F: finished coins, made by all N and spent by sets of more than (N + T - 1) / 2
def more(no, signers, dev, m1):
    r = by[no]
    start = round(r.b5 * sqrt(r.key.variance(signers) * signers / (r.rest * r.signers)))
    x = refit(r._replace(no=no + 100, signers=signers, dev1=dev[0], dev2=dev[1], dev0=dev[2], m1=m1, b5=start), GOAL)
    return x._replace(k=max(2, round(mean_block(x.level))))


def finished(r, blocks):
    """A pool by all N: the session on squares, two values of each coin moved to degree T - 1 and the nodes."""
    c = coins(r, blocks)
    x = small.shape("crossed", r.n, c, r.chain, r.comb)
    return add(small.session(r.n, x), (2 * EL * ((r.n - r.t) / r.m + 1) * c,) * 2, listed(r.n, 48 * blocks))


def spend(r, blocks, m, early=False):
    """Per signature, for a set that signs m times. A block is spent when it is bound to a message, or early, when it is listed. A call opens a second leaf (kappa, nu and five pads under masks, salt and path) and a second link."""
    (own, used), b, leaf = small.signing(r), small.enough(r, m), 137 * EL + 32 + 48 * ceil(log2(r.k))
    return add(own, times(add((leaf, leaf * (r.t - 1)), listed(r.signers, 4 * EL)), calls(r)), times(frame(r, b, 3, 1), 1 / m), times(finished(r, blocks), (b / m if early else used) / blocks))


def family(n, t, z):
    """The least number of pools that serve each pattern of z absent parties, by a count: a pool leaves out w parties, a of them absent, and 2|S| - |L| >= t."""
    covers = lambda w: sum(comb(w, a) * comb(n - w, z - a) for a in range(min(w, z) + 1) if n - w - 2 * (z - a) >= t)
    return up(comb(n, z), max(covers(w) for w in range(n - t + 1)))


def turan(n, z):
    """Pairs that meet each set of z parties: cut the parties into z - 1 parts and take the pairs inside them (Turan's theorem)."""
    return sum(comb(n // (z - 1) + (i < n % (z - 1)), 2) for i in range(z - 1))


tree_key = lambda t, n, lam, ring: t * ceil(log2(5 * n / t)) * (lam + ring) / 8

if __name__ == "__main__":
    near = lambda x, y, room: all(abs(a / b - 1) <= room for a, b in zip(x, y))
    printed = re.search(r"P: check lane.*?set-up: (.*?)\n", open(os.path.join(HERE, "silent_squares_costs.out")).read(), re.S).group(1)
    back = refit(by[142], GOAL)
    least = min(len(e) for k in range(1, 8) for e in combinations(list(combinations(range(6), 2)), k) if all(any(set(p) <= set(y) for p in e) for y in combinations(range(6), 3)))
    ok = near(each(by[221], 1, squares), (2581e3, 5160e3), 2e-3) and near(each(by[221], 100, squares)[:1], (111e3,), 5e-3) and near(small.later(by[142], "kinds", by[142].blocks), (95.4e3, 441e3), 2e-3)
    ok = ok and back.b5 == 5981 and abs(back.level - 2320) < 10 and [float(x.split(", ")[1]) for x in printed.split("; ")] == list(PLANS.values())
    ok = ok and near((tree_key(664, 2 ** 30, 128, 64), tree_key(664, 2 ** 48, 128, 64)), (370e3, 650e3), 0.02) and least == turan(6, 3) and not near((tree_key(664, 2 ** 29, 128, 64),), (370e3,), 0.02)
    ok = ok and all(whole(by[no], 1) and not whole(by[no], 0) for no in SHOWN)
    print("controls: squares on row 221 %s kB and %.0f at 100 signatures (printed 2,581; 5,160 and 111); row 142 %s (printed 95; 441); the fit gives B %d and level %d (row 5981, 2320);"
          % (two(each(by[221], 1, squares)), each(by[221], 100, squares)[0] / 1e3, two(small.later(by[142], "kinds", by[142].blocks)), back.b5, back.level),
          "keys of the expand-accumulate function %.0f and %.0f kB (printed 370 and 650); pairs for 3 of 6: %d; the parts of a price by vector OLE add up on a full pool, and miss with no batches: %s" % (tree_key(664, 2 ** 30, 128, 64) / 1e3, tree_key(664, 2 ** 48, 128, 64) / 1e3, least, "hold" if ok else "MISSED"))
    roads = {"pool of squares, as built": squares, "A, seeds for pairs, without their set-up": seeds, "lasting key, free masks (a floor)": lasting(0), "lasting key, masks from an LPN function or stock": lasting(1)}
    print("1. kB per signature for a new set that signs 1, 10 and 100 times | " + " | ".join(by[no].name for no in SHOWN))
    print("blocks for one signature; all but the coins | " + " | ".join("%d; %s" % (b, two(floor(r, b))) for r in map(by.get, SHOWN) for b in [small.enough(r, 1)]))
    for name, f in roads.items():
        print("%s | %s" % (name, " | ".join(", ".join(two(each(by[no], m, f)) for m in TIMES) for no in SHOWN)))
    for name, road, stores in (("the last, with proofs by vector OLE from a second function", lasting(1), 0), ("the same proofs from batches", lasting(1), 1),
                               ("A with these proofs, from a second function", seeds, 0), ("A with these proofs, from batches", seeds, 1)):
        print("%s | %s" % (name, " | ".join(", ".join(two(by_lines(by[no], m, road, stores)) for m in TIMES) for no in SHOWN)))
    print("batches need a set-up of %.0f MB each way with 24 partners, again after each restart" % (_vole_bytes.setups(25, 24) / 1e6))
    r = by[142]
    b = small.enough(r, 1)
    use, lazy = taken(r, b, 1), small.signing(r)[1] * (r.k * slots(r) + 4) + calls(r) * 5 * slots(r)
    print("2. A on row 142: slots of a first signature %d, or %.0f if blocks and spare slots come one at a time. Lanes | MB of set-up | GB of shares and tags | signatures | kB a signature with the set-up | core-seconds to expand, at 5 microseconds a lane and partner" % (use, lazy))
    for n, mb in PLANS.items():
        lanes, up_ = 32 * n, 24 * (mb + 0.8)
        print("%.1f million | %.0f | %.1f | %d, %d | %.0f, %.0f | %.0f" % (lanes / 1e6, up_, lanes * EL * (1 + 24 + 2 * 3 * 24) / 1e9, lanes / use, lanes / lazy,
              *[each(r, 1, seeds)[0] / 1e3 + 1e3 * up_ * x / lanes for x in (use, lazy)], 5e-6 * 24 * lanes))
    fresh = 24 * 128 ** 2 * 4 * EL
    print("   on places that stay (a rough count of four residues for each product of two noise values): %.1f MB for each further batch, %.0f kB a first signature on half a million lanes" % (fresh / 1e6, fresh / 1e3 * use / 2 ** 19))
    after = 3 * small.signing(r)[1] + 2 * calls(r)
    ok = ok and abs(small.pool_rounds(r, "crossed", b) + after - ours.on_squares(142, tree=False)[1]) < 1e-9
    print("   rounds from the nonces to the signature, chain in halves, three for a block: squares %.0f; A %.0f, with nonces, squares of sources, List, Toss and Link, and a check at each call"
          % (small.pool_rounds(r, "crossed", b) + after, 5 + sq.rounds(r.chain) + after + calls(r)))
    print("3. Products from a correlation function (Hasler and Reisert, Table 2, three levels): %.0f GB of keys, %.0f to %.0f s for the slots of a pool, %.0f to %.0f s if they come one at a time"
          % (24 * 1.62 * 2 ** 30 / 1e9, use * 16 * 0.39e-3, use * 16 * 2.95e-3, lazy * 16 * 0.39e-3, lazy * 16 * 2.95e-3))
    print("4. Masks from an expand-accumulate function, at the weight 664 printed for 128 bits, seeds of 256 bits and residues of 160: log2 outputs | kB of a key | MB of set-up with MACs on key and triangle | MB stored"
          " | sessions for a pair | calls of the generator: for a session, millions; for the set-up, billions")
    lasts, whole = (10 + 55) * 1024, setup.Form(rank=10, bits=160, **setup.MAIN)
    bare = setup.layout(whole)
    making = setup.session(25, (bare[0] - 9, bare[1] - 20, *bare[2:4]))[0] + sum(setup.parts(whole)[x][0] for x in ("lift", "deal"))
    print("   making and dealing the key, with no transfers from the engine, adds %.0f MB to each set-up below" % (making / 1e6))
    for e in (24, 30):
        n, depth = 2 ** e, ceil(log2(5 * 2 ** e / 664))
        start = 24 * (664 * (depth * 36 + 15 * 20) + 0.8e6 + 20 * lasts)
        print("%d | %.0f | %.0f | %.0f | %.1e | %.1f; %.0f" % (e, tree_key(664, n, 256, 160) / 1e3, start / 1e6, 48 * (tree_key(664, n, 256, 160) / 2 + 20 * lasts) / 1e6, (n - lasts) / 60, 60 * 32 * 3 * log(n) * depth / 1e6, 48 * 10 * n / 1e9))
    print("   a stock in batches of 122,848 values for 124 kB (vole_stores.py) adds %.1f kB to a session and serves %d sessions of a pair" % (16 * 124 * 60 / 122848, 122848 / 60))
    print("   proofs by vector OLE take %d more outputs of a second function, over P, in a session of five blocks: %d or %.1e sessions of a pair" % (385 + 5 * 431, 2 ** 24 / (385 + 5 * 431), 2 ** 30 / (385 + 5 * 431)))
    rows = [more(142, 21, (102500, 24500, 50000), 70), by[145], more(147, 16, (100000, 24000, 50000), 80)]
    print("5. F, finished coins: row (estimated but for all 25) | B, level, chain, block | attempts | ciphertexts, MB and signatures of the pool | kB per signature for a set that signs 1, 10, 100 times | the first, if listed blocks are spent")
    for x in rows:
        one = SLOTS // slots(x) // 4 * 4 // x.k
        for blocks in (one, 8 * one, full(x, x.k) // x.k):
            w, used = finished(x, blocks), small.signing(x)[1]
            print("%s | %.4f, %.2f, %d, %d | %.1f | %d, %s, %.0f | %s | %s" % (x.name, x.b5 / 1e5, x.level / 1e3, x.chain, x.k, used * x.k, small.shape("crossed", x.n, coins(x, blocks), x.chain, x.comb)[0],
                  two(w, 1e6, "%.1f"), blocks / used, ", ".join(two(spend(x, blocks, m)) for m in TIMES), two(spend(x, blocks, 1, True))))
    print("   17 sign on row 142, on blocks that a vote of 21 gave them (a tag of 32 B from each voter to each signer), full pool: %s" % ", ".join(two(add(spend(r, r.blocks, m, True), (17 * 32 / m, 21 * 32 / m))) for m in TIMES))
    print("   rests that a party checks for all sets of 21 or more: %d, against %d for sets of 17" % (sum(comb(24, a - 1) for a in range(21, 26)), comb(24, 16)))
    print("   the same row on the lasting key, 21 sign once: free masks %s, masks at one residue %s; on a pool of squares %s" % tuple(two(each(rows[0], 1, f)) for f in (lasting(0), lasting(1), squares)))
    print("6. Pools that serve each pattern of z absent parties among 25, at least: " + ", ".join("%d at %d" % (family(25, 17, z), z) for z in range(4, 9)) + "; on pools of 23 alone exactly %d at 5; each pool sends %.1f MB or more"
          % (turan(25, 5), finished(rows[0]._replace(n=23), 5)[0] / 1e6))
    fixed = small.session(17, (0, 0, 0, 0))[0]
    rest = add(small.signing(r)[0], frame(r, b, 0))[0] + EL * coins(r, b) * (r.chain + 22)
    print("7. The engine with keys for one session, refitted (by scale): all moduli a tenth shorter %.2f MB; degree 8,192 with 140 bits %.2f MB; there joint key, sample and product alone %.2f MB"
          % ((0.9 * fixed + 16384 * (98 + 48) / 8 + rest) / 1e6, (fixed / 2 * 140 / 164 + 8192 * (90 + 48) / 8 + rest) / 1e6, 8192 * (2 * 101 + 64 + 90 + 48) / 8e6))
    short = refit(r._replace(comb=64), GOAL)
    short = short._replace(k=max(2, round(mean_block(short.level))))
    print("8. The comb of 64 on row 142: B %.4f, level %.2f, slots %d for %d, attempts %.1f for %.1f; kB on free masks %s for %s, at 100 signatures %s for %s"
          % (short.b5 / 1e5, short.level / 1e3, slots(short), slots(r), small.signing(short)[1] * short.k, small.signing(r)[1] * r.k,
             *[two(each(x, m, lasting(0, unit=256))) for m in (1, 100) for x in (short, r)]))
    exact = 8 * 2 * 45
    print("   two stages: a block of %d saves %d slots, and one exact coin of eight digits at 45 bits takes %d, 1.39 times a pass" % (r.k, 22 * r.k, exact))
    print("   harmonics that a comb must meet at a noise of 0.0161 nat and a ripple of 2^-40.5: %d; a sum of tables on three and four bits has 24 entries" % ceil(sqrt(40.5 * LN2 / 2) * LN2 / (math.pi * 0.0161)))
    print("   products by transfers: a tag of 16.5 B for each of %d slots and 16 partners takes %.2f MB" % (coins(r, b) * slots(r), coins(r, b) * slots(r) * 16 * 16.5 / 1e6))
    least = floor(r, b)
    print("9. Table 7, a first signature on row 142 with a merged block: road | plain | tossed")
    for name, x in (("all but the coins", least), ("masks from an LPN function, main form", each(r, 1, lasting(1))), ("pair seeds", each(r, 1, seeds))):
        print("%s | %s | %s" % (name, two(merged(r, x)), two(merged(r, x, True))))
    print("masks from an LPN function, late form | %s | %s; they replace %.0f kB by %.0f" % (two(late_on_masks(r, False)[0]), two(late_on_masks(r, True)[0]), *[y / 1e3 for y in late_on_masks(r, False)[1:]]))
    print("pair seeds with their set-up, merged, plain: pools %s; slots one at a time %s" % tuple(", ".join("%.0f" % (merged(r, each(r, 1, seeds))[0] / 1e3 + 1e3 * 24 * (mb + 0.8) * x / (32 * n)) for n, mb in PLANS.items()) for x in (use, lazy)))
    mine = ours.best(142, "late", merged=True)[0]
    ok = ok and near(merged(r, add(mine, keyed(r), listed(r.signers, 70), [c - a for a, c in zip(ours.signing(142, False, True)[0], small.signing(r)[0])])), mine, 1e-9) and near(
        [a - c for a, c in zip(least, merged(r, least))], [a - c for a, c in zip(ours.best(142, "late")[0], mine)], 0.02)
    ok = ok and all(near(merged(r, least, x), add(ours.signing(142, x, True)[0], listed(r.signers, (48 * b + 96) * (1 + x) + engine.NONCE)), 1e-9) for x in (False, True))
    ok = ok and sums(r.signers, 3072, 160, 54, 48) == add(*[x[1:] for x in engine.fields(r.signers, 3072, 0, 0) if x[0] in ("samples", "projections")])
    sys.exit(0 if ok else 1)
