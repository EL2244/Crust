"""What a new blind for each batch adds to Table 2 of proofs/frazil-alone.md, on the counts of moulin_alone_costs.py.

Run:  python3 moulin_alone_blinds.py              (about four minutes on four cores)
      python3 moulin_alone_blinds.py --controls   lets a list spend no kit that it masked ahead; the second and third checks must then fail

All items of a list name one blind. Under a blind that lasts the stock never ends, and lists stay long. Under a new blind for each batch a list draws on the
attempts, kits and coins of one batch. So the last lists are short, items are left over, and each batch pays the deposit for its blind.
A dynamic program over the attempts and kits that are left picks, for each list, one of the schedules of Table 2, or drops the rest of the batch.
A list names as many positions as the stock allows, up to 16. The numbers of kits and of coins in a batch are chosen too, and what is left over is charged.
Each figure is the exact mean of a rule that a coordinator can follow, or of a mix of two under one profile. The search tries the best profiles of the lasting
blind and a grid of prices for a round, so a finer search may find a little less.
"""
import sys
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

WRONG = "--controls" in sys.argv
sys.argv = sys.argv[:1]
exec((Path(__file__).resolve().parent / "moulin_alone_costs.py").read_text().split('\nprint("1. Controls")\ncheck(f"a helper')[0])
LONG, GOOD, MARKS = 16, ["3", "3s"], {1: (4.2, 4.5, 5), 0: (3.2, 3.5)}      # the longest list; the rows and columns of Table 2
PLANS = {1: [(a, kind, 0) for a in range(1, 7) for kind in ("plain", "ahead", "two")] + [(a, "behind", b) for a in range(1, 7) for b in range(1, 5)], 0: [(a, kind, 0) for a in range(1, 7) for kind in ("plain", "ahead")]}
NAMES = {1: dict(plain="{0} a step", ahead="{0} a step, the next masks on Answer", two="{0} a step, two steps ahead", behind="{0}, then {2} one step behind"), 0: dict(plain="{0} a step", ahead="{0} a step, masks ahead")}


def walk(plan, four, n, hit, wrong=WRONG):
    """One list of n positions whose first pass is at the position hit (n if there is none): rounds after List, kits masked, opens, bodies, steps with bodies."""
    a, kind, b = plan
    sizes, left = [], n
    while left:      # the positions of each step
        sizes.append(min(left, b if kind == "behind" and len(sizes) % 2 else a))
        left -= sizes[-1]
    last = next((i for i in range(len(sizes)) if sum(sizes[:i + 1]) > hit), len(sizes) - 1)      # the last step that sends bodies
    upto, steps = lambda i: sum(sizes[:i + 1]), last + 1
    if kind == "behind":      # the second step of a pair runs one round behind the first
        both = upto(last + 1 - last % 2)
        rounds, kits, opens = 4 * (last // 2) + 3 + last % 2, both, both
    else:
        lead = dict(plain=0, ahead=1, two=2)[kind]
        rounds, kits, opens = lead + (2 + four - lead) * steps, upto(last + lead), four * upto(last + (lead == 2))
    return rounds, (upto(last) if wrong else kits), opens, upto(last), steps


class Stock:
    """One profile. price() takes the items, blinds and bytes after the message of one batch, and repeats the sums of alone()."""

    def __init__(s, M, f, T, slots, four, x, T1, T2, r):
        s.M, s.f, s.T, s.slots, s.four, s.T1, s.T2, s.r = M, f, T, slots, four, T1, T2, r
        s.size, s.EK, G = slots * round(36 / slots), 32 if M + slots > 32 else 33, ROWS[x]["G"]
        gates, extra = GATES["deep"]
        s.show, s.bits = 1 / slots if slots > 1 else (2 * f + 1) / M, nonce_bits(17, gates) - 1280 * (x != "3")
        s.kit, s.kp, s.products = KIT[G][0] + KIT[G][1] + 22, KIT[G][2], sum(c * (g + extra) for (c, _), g in zip(PARTS, gates))
        s.test, s.fit = chances(ROWS[x], M, f, T1, T2, r, 0)[:2]
        s.for_kit = EP + (EP * T + s.EK * (G + 2 * T) if four else 2 * EP * T + s.EK * G * T)
        s.for_coin, s.turn = s.EK * (1 + (1 if four else 3) * T), (2 * f + 1 - T) / (M - T)
        s.checked = lru_cache(None)(lambda K: ring_check(M, f, slots, s.size * s.products + K * s.kp, 22, s.size * 2816 * 7 + K * 40)["sent"])
        s.lists = lru_cache(None)(s.outcomes)

    def outcomes(s, n):
        """For a list of n positions, by schedule and first pass: chance, attempts spent, signatures | rounds with List, bytes of a signer, kits spent."""
        hit, T = np.arange(n + 1), s.T
        rounds, kits, opens, bodies, steps = np.array([[walk(p, s.four, n, h) for h in hit] for p in PLANS[s.four]]).transpose(2, 0, 1)
        online = 64 + s.EK + T * s.EK + 7 * kits + EP * (opens if s.four else kits) + s.EK * opens + steps * T * EP + bodies * ((1 + s.four) * T * s.EK + 3680 / (T - s.f))
        return (1 - s.test) ** hit * np.where(hit < n, s.test, 1), np.minimum(hit + 1, n), s.fit * (hit < n), 1 + rounds, online, kits

    def price(s, kits, coins, blinds, online, signed):
        """kB per signature: the busiest party, a signer, a helper."""
        M, T, a = s.M, s.T, s.size
        base = a * s.bits * s.show * (1.01 if s.slots > 1 else 1) / 8 + kits * s.kit * s.show / 8 + s.checked(kits)
        dh = (a * NONCE + blinds * 128 * EP + kits * s.for_kit + coins * s.for_coin) * s.turn
        every = a * (3680 * s.T1 + 192 * s.r * s.T2)
        lo, hi = a * (3680 * max(s.T1 - T, 0) + 192 * s.r * max(s.T2 - T, 0)) / (M - T), a * (3680 * min(s.T1, M - T) + 192 * s.r * min(s.T2, M - T)) / (M - T)
        y = min(hi, max(lo, (T * (online - dh) + every) / M))
        sg, hp = base + online + (every - (M - T) * y) / T, base + dh + y
        return max(sg, hp) / signed / 1e3, sg / signed / 1e3, hp / signed / 1e3

    def endless(s, n, blinds):
        """(rounds, kB) of each schedule on lists of n positions, from a stock that never ends."""
        chance, spent, signs, rounds, online, kits = s.lists(n)
        lists = s.size / (chance @ spent)
        return [(ro / (chance @ signs), s.price(k * lists, lists, blinds, on * lists, lists * (chance @ signs))[0]) for ro, on, k in zip(rounds @ chance, online @ chance, kits @ chance)]

    def rule(s, most, per_round, share, worth):
        """The schedule for each stock of attempts and kits (-1 drops it) that makes the sum of prices least: per_round bytes for a round, the share of
        a signer's bytes in the load of the busiest party, and 'worth' for a signature. Also the means of rounds, bytes, signatures and lists from a full batch."""
        V, take, mean = np.zeros((s.size + 1, most + 1)), np.full((s.size + 1, most + 1), -1), np.zeros((4, s.size + 1, most + 1))
        for A in range(1, s.size + 1):
            top = min(LONG, A)
            for ks in [np.array([k]) for k in range(1, top)] + [np.arange(top, most + 1)]:
                chance, spent, signs, rounds, online, kits = s.lists(min(top, ks[0]))
                cost = (per_round * rounds + share * online - worth * signs) @ chance + (1 - share) * s.turn * s.for_coin
                value = cost[:, None] + np.einsum("h,phk->pk", chance, V[(A - spent)[None, :, None], ks[None, None, :] - kits[:, :, None]])
                best = value.argmin(0)
                go = value[best, np.arange(len(ks))] < 0
                V[A, ks], take[A, ks] = np.where(go, value[best, np.arange(len(ks))], 0), np.where(go, best, -1)
                now = np.array([(rounds @ chance)[best], (online @ chance)[best], np.full(len(ks), chance @ signs), np.ones(len(ks))])
                mean[:, A, ks] = go * (now + np.einsum("h,qhk->qk", chance, mean[:, (A - spent)[:, None], ks[None, :] - kits[best].T]))
        return take, mean[:, s.size]

    def by_coins(s, take, K):
        """The means of rounds, bytes and signatures under this rule from K kits, for each number of coins in the batch."""
        at, sums = np.zeros((s.size + 1, K + 1, s.size + 1)), np.zeros((3, s.size + 1))
        at[s.size, K, 0] = 1      # the chance of a stock, by the number of lists so far
        for A in range(s.size, 0, -1):
            for k in np.flatnonzero((take[A, :K + 1] >= 0) & (at[A].sum(1) > 1e-15)):
                chance, spent, signs, rounds, online, kits = s.lists(min(LONG, A, k))
                p = take[A, k]
                sums += np.outer([rounds[p] @ chance, online[p] @ chance, signs @ chance], at[A, k])
                np.add.at(at, (A - spent, k - kits[p], slice(1, None)), np.outer(chance, at[A, k, :-1]))
        return np.cumsum(sums, 1)[:, :-1]      # column c: the batch has c + 1 coins


def lower(points):
    """The points on the lower hull of kB over rounds."""
    out = []
    for x in sorted(points, key=lambda x: x[:2]):
        if out and x[1] >= out[-1][1]:
            continue
        while len(out) > 1 and (out[-1][1] - out[-2][1]) * (x[0] - out[-2][0]) >= (x[1] - out[-2][1]) * (out[-1][0] - out[-2][0]):
            out.pop()
        out.append(x)
    return out


def at(points, r):
    """The least kB at r rounds in the mean, with the two points that are mixed."""
    h = lower(points)
    if r < h[0][0]:
        return np.inf, h[0], h[0]
    x, y = next(((x, y) for x, y in zip(h, h[1:]) if r <= y[0]), (h[-1], h[-1]))
    return (x[1] + (y[1] - x[1]) * (r - x[0]) / (y[0] - x[0]) if y is not x else x[1]), x, y


def search(s):
    """Points (rounds, kB, kits, coins, signatures) of one batch: with the mean number of coins charged, and with a fixed number."""
    most, loose, rules = 8 * s.size, [], []

    def run(per_round, share, worth):
        for _ in range(2):
            take, mean = s.rule(most, per_round, share, worth)
            rules.append(take)
            new = [(ro / sg, s.price(K, li, 1, on, sg)[0], K, li, sg, len(rules) - 1) for K, (ro, on, sg, li) in enumerate(mean.T) if sg > 1 and K % 2 == 0]
            loose.extend(new)
            worth = min(1e3 * x[1] + per_round * x[0] for x in new)
        return worth
    for share in (s.T / s.M, 0.02, 0.98):
        worth = 3e5
        for per_round in np.geomspace(300, 6e5, 12):
            worth = run(per_round, share, worth + 6 * per_round)
    for r in MARKS[s.four]:      # the slope of the hull at each mark is the price of a round there
        for _ in range(3):
            _, x, y = at(loose, r)
            if x is not y:      # else the mark lies past an end of the hull
                slope = 1e3 * (x[1] - y[1]) / (y[0] - x[0])
                for share in (s.T / s.M, 0.02, 0.98):
                    run(slope, share, 1e3 * x[1] + slope * x[0])
    fixed = []
    near = {x[2:3] + x[5:] for r in MARKS[s.four] for d in (-0.02, 0, 0.02) for x in at(loose, r + d)[1:]}
    for K, i in sorted(near):
        for more in (0, 4):
            fixed += [(ro / sg, s.price(K - more, c + 1, 1, on, sg)[0], K - more, c + 1, sg) for c, (ro, on, sg) in enumerate(s.by_coins(rules[i], K - more).T) if sg > 1]
    return lower(loose), lower(fixed)


def cell(job):
    (name, M, f, T, slots), four = job
    res = alone(M, f, T, slots, four, GOOD)
    ranked = [sorted((x["top"], p) for p in {y["profile"] for y in res} for x in [pick([y for y in res if y["profile"] == p], r, "top")] if x) for r in MARKS[four]]
    tried = sorted({p for order in ranked for _, p in order[:2]} | {next(p for _, p in order if p[0] == "3") for order in ranked[:1]})
    found = {p: search(Stock(M, f, T, slots, four, *p[:4])) for p in tried}
    out = []
    for r, order in zip(MARKS[four], ranked):
        (loose, _), (fixed, p) = (min((at(x[i], r), p) for p, x in found.items()) for i in (0, 1))
        capped = min(at(Stock(M, f, T, slots, four, *q[:4]).endless(LONG, 1), r)[0] for q in tried)
        out.append((r, order[0][0], capped, loose[0], fixed[0], p, fixed[1], fixed[2]))
    return out


if __name__ == "__main__":
    print("1. Controls")
    worst = [0, 0]
    for (_, M, f, T, slots), four in ((SIZES[1], 1), (SIZES[4], 0), (SIZES[8], 1), (SIZES[9], 0)):
        for y in alone(M, f, T, slots, four, GOOD)[::7]:
            s = Stock(M, f, T, slots, four, *y["profile"][:4])
            plan = [NAMES[four][p[1]].format(*p) for p in PLANS[four]].index(y["at"].split("; ")[1])
            rounds, kits, opens, bodies, steps = next(x[1:] for x in plans(s.test, four) if x[0] == y["at"].split("; ")[1])
            lists = s.size * s.test
            worst[0] = max(worst[0], abs(s.price(kits * lists, lists, 0, 1e3 * y["after"] * lists * s.fit, lists * s.fit)[0] - y["top"]))
            worst[1] = max(worst[1], *(abs(u - v) for u, v in zip(s.endless(80, 0)[plan], (y["rounds"], y["top"]))))
    check("on the means of a schedule the price is that of moulin_alone_costs.py, within %.0e kB" % max(worst[0], 1e-9), worst[0] < 1e-9)
    check("lists of 80 positions, walked step by step, give its rounds and kB within %.0e" % max(worst[1], 1e-9), worst[1] < 1e-9)
    s = Stock(25, 12, 13, 1, 1, "3s", 18, 25, 13)
    take, mean = s.rule(288, 6e4, 13 / 25, 4e5)
    K, C, rng, runs = 120, 22, np.random.default_rng(3), 20000
    got = np.zeros((runs, 3))
    played = lru_cache(None)(lambda p, n, hit: walk(PLANS[1][p], 1, n, hit, False))
    for j in range(runs):      # batches played out on random passes
        A, k, c = s.size, K, C
        while c and A and k and take[A, k] >= 0:
            n = min(LONG, A, k)
            hit = min(n, rng.geometric(s.test) - 1)
            ro, kits, *_ = played(take[A, k], n, hit)
            got[j] += 1 + ro, hit < n and rng.random() < s.fit, 1
            A, k, c = A - min(hit + 1, n), k - kits, c - 1
    exact, error = s.by_coins(take, K)[:, C - 1], got.std(0) / sqrt(runs)
    check("13 of 25, 36 attempts, %d kits and %d coins: %.2f rounds and %.2f signatures a batch by the program, %.2f +- %.2f and %.2f +- %.2f in %d batches played out" % (
        K, C, exact[0], exact[2], got[:, 0].mean(), error[0], got[:, 1].mean(), error[1], runs), abs(exact[0] - got[:, 0].mean()) < 4 * error[0] and abs(exact[2] - got[:, 1].mean()) < 4 * error[1])
    if WRONG:
        sys.exit(len(bad) != 2)
    check("with a coin for each attempt the count by coins is that of the program", np.allclose(s.by_coins(take, K)[:, -1], mean[:3, K]))
    print("\n2. kB sent by the busiest party: rounds: a blind that lasts (Table 2) | its deposit in each batch and lists of 16, from a stock that never ends | one batch, with the mean number of coins | one batch"
          " | what the new blind adds | profile; kits, coins and signatures of the two rules that are mixed")
    jobs = [(x, four) for x in SIZES for four in (1, 0)]
    with Pool(4) as pool:
        done = dict(zip(jobs, pool.map(cell, jobs, 1)))
    adds = {}
    for x in SIZES:
        print("  ", x[0])
        for four in (1, 0):
            for r, table, capped, loose, fixed, p, u, v in done[x, four]:
                adds.setdefault((r, x[4] > 1), []).append(fixed - table)
                print(f"      {r}: {table:.1f} | {capped:.1f} | {loose:.1f} | {fixed:.1f} | {fixed - table:.1f} | row {p[0]}, panels {p[1]} and {p[2]}, {p[3]} digits; " + " and ".join("%d, %d, %.1f" % y[2:5] for y in ((u, v) if u is not v else (u,))))
    check("no batch of its own costs less than the stock that never ends", all(y[1] <= y[2] + 1e-9 and y[3] <= y[4] + 1e-9 and y[2] <= y[3] + 0.02 for x in done.values() for y in x))
    print("\n3. What the new blind adds, kB, least and most: with no slots | on slots")
    for r in (4.2, 4.5, 5, 3.2, 3.5):
        print(f"   {r} rounds: " + " | ".join("%.1f to %.1f" % (min(adds[r, on]), max(adds[r, on])) for on in (False, True)))
    sys.exit(1 if bad else 0)
