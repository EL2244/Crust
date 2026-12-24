#!/usr/bin/env python3
"""The conditions on the rows of proofs/glaze-finished-coins.md, the program of its pool and the terms of its bound.
Run: python3 glaze_finished_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about ten minutes on two cores)

Part A runs glaze_groups_rows.py, with its controls, on rows 151 to 153 beside rows 142, 147 and 148, and gives the loss on each list. Part B checks the tails at a far that two rows share, quorums, the order of masks (on names written out here), the values of the
MACs, the points and the terms, each with a control that fails, and the list of rows 142, 151 and 152 with none. It only prints weights, the list 147, 153 and the counts of the layout.
"""
import contextlib
import io
import multiprocessing
import random
import runpy
from itertools import combinations

import _glaze_groups as groups
import _small_pool as sp
from _glaze_finished import *

ok = True


def check(good, text):
    global ok
    ok = ok and bool(good)
    print(("" if good else "FAILS: ") + text)


def tails(r, far):
    """log2 of the four cuts on totals, with the two cuts for n ones moved by the level less the level of far."""
    b, level, move, out = row_budget(r), r.level / 1000, (r.level - far) / 1000, []
    for h in r.honest:
        up_, down = lambda x: (b.above(h) - b.g * x).min(), lambda x: (b.below(h) + b.gd * x).min()
        out.append(logsumexp([up_(level + P * UNIT - r.chain * LN2), down(level + W - P * UNIT), up_(11.4 + move) - r.chain * LN2, down(-12.1 + move) - r.chain * LN2]) / LN2)
    return max(out)


def order_holds(early):
    """The openings of the MAC part by round, as (round, mask, values read). A mask may be read by no other opening of the same or an earlier round."""
    opens = [(1, "m%d" % p, {"E%d" % p, "m%d" % p}) for p in range(4)]
    opens += [(1 if early else 2, "r%d%s" % (l, x), {"D%d" % l, x, "r%d%s" % (l, x)}) for l in range(4) for x in ["u%d" % j for j in range(4)] + ["m%d" % p for p in range(4)]]
    return len({m for _, m, _ in opens}) == len(opens) and all(m not in reads for t, m, _ in opens for u, n, reads in opens if n != m and u <= t)


def macs(rng, wrong):
    """The MAC of E by Times on exact squares, and the redraw: free keys, then m from E, then the square mask from m."""
    e, d, m, r = (rng.randrange(P) for _ in range(4))
    times = lambda x, y, t, s: (t * t + 2 * t * s + s * s - x * x - (y if wrong else y * y)) * pow(2, -1, P) % P
    o1, o2 = (e - m) % P, (d + m - r) % P
    e2, d2 = rng.randrange(P), rng.randrange(P)
    m2 = (e2 - o1) % P
    r2 = (d2 + m2 - o2) % P
    return (times(d, m, o2, r) + o1 * d) % P == d * e % P and (times(d2, m2, o2, r2) + o1 * d2) % P == d2 * e2 % P


def weight(points, at, x):
    out = 1
    for y in points:
        out = out if y == x else out * (at - y) * pow(x - y, -1, P) % P
    return out


if __name__ == "__main__":
    groups.ROWS, groups.LISTS, pool2 = [by[142], by[147], by[148]] + NEW, ((142, 151), (142, 152), (151, 152), (142, 151, 152), (147, 153)), multiprocessing.Pool
    multiprocessing.Pool = lambda n: pool2(2)
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        runpy.run_path(os.path.join(HERE, "glaze_groups_rows.py"), run_name="__main__")
    print("A. glaze_groups_rows.py on rows 142, 147, 148 and 151 to 153")
    print(text.getvalue(), end="")
    check("all conditions and controls hold" in text.getvalue(), "part A holds")
    print("B. Weights, tails, lists, quorums, masks, MACs, points, layout and terms")
    for r in NEW:
        w = r.key.weights(r.signers)
        print("%d | 2^24 gamma for j >= 2: %s | variance of a rest %.4f, floor %d | rests that a party checks %d" % (r.no, {p: int(x * 2 ** BITS) for p, x in w.items() if p[1] > 1}, r.rest, r.floor, comb(r.n - 1, r.signers - 1)))
    cut = [tails(r, FAR[r.no]) for r in NEW]
    check(max(cut) <= -190 < tails(by[152], FAR[152] + 10500), "log2 of the tails at the pool's far: %s; control, a far 10.5 nats off: %.0f" % (", ".join("%.0f" % x for x in cut), tails(by[152], FAR[152] + 10500)))
    fails = [key_fails(by[no])(by[no].big_b)[0] for no in (142, 151, 152)]
    check(sum(fails) < 0.028, "a key fails on the list 151, 152 with chance %.3f, and with row 142 %.3f; R costs %.3f and %.3f bit" % (sum(fails[1:]), sum(fails), -log2(1 - sum(fails[1:])), -log2(1 - sum(fails))))
    small = sum(key_fails(by[no])(by[no].big_b)[0] for no in (147, 153))
    print("on the list 147, 153 it fails with chance %.3f, and R costs %.3f bit" % (small, -log2(1 - small)))
    least = lambda n, s: min(len(set(a) & set(range(s))) for a in combinations(range(n), s))
    check(all(least(n, quorum(n, t)) >= t > least(n, quorum(n, t) - 1) for n, t in ((5, 3), (7, 4), (10, 7), (12, 7), (13, 9))),
          "two quorums share T parties, and two sets of one less need not, on five small sizes; quorums: %s" % ", ".join("%d of %d makers at T = %d" % (quorum(n, t), n, t) for n, t in ((25, 17), (23, 17), (21, 17), (19, 13))))
    check(order_holds(False) and not order_holds(True), "each mask of the MAC part is read by no other opening of its round or before; control, Times in the round of E - m")
    rng = random.Random(1)
    check(all(macs(rng, False) for _ in range(200)) and not any(macs(rng, True) for _ in range(200)), "MACs are true and the redraw keeps all openings, 200 of 200; control, m in place of its square: 0 of 200")
    sums = []
    for _ in range(50):
        bad = rng.sample(range(1, 26), 16)
        s = rng.sample(range(1, 26), rng.choice((17, 21, 25)))
        short = s[:16]
        beta = lambda x: weight([0] + bad, x, 0)
        sums.append((sum(weight(s, 0, x) * beta(x) for x in s if x not in bad) % P, sum(weight(short, 0, x) * beta(x) for x in short if x not in bad) % P))
    check(all(a == 1 for a, _ in sums) and not any(b == 1 for _, b in sums), "the honest weighted points hold each value once, on 50 sets of 17, 21 and 25; control, sets of 16: never")
    for n in (9, 10, 13):
        s, m, _, _ = sp.counts(n, 128)
        print("chain %d: slots of a coin %d, openings %d, rounds of the pool %d (%d with the tree), coins on one ciphertext %d" % (n, s + m + SLOTS_MORE, m + OPEN_MORE, 12 + sp.rounds(n), 12 + sp.rounds(n, tree=True), SLOTS // (s + m + SLOTS_MORE) // 4 * 4))
    term = lambda keys: max(72 - log2(r.k) + log2(r.honest[-1]) - keys * log2(P) for r in by.values())
    check(term(4) < -102 and term(3) > -64, "log2 of the term for the check at 2^72 attempts, on the worst row: %.1f; control, three keys: %.1f" % (term(4), term(3)))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if ok else 1)
