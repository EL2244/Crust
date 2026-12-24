"""Scores inside the relation, blocks lost to cheaters, and the bytes of proofs/pingo-robust.md.

Run: python3 blame_costs.py              (about three minutes)
     python3 blame_costs.py --controls   adds a tenth to each commitment and to B in the samples; each check of sections 1 and 2 must then fail
"""
from functools import lru_cache

import _blame_progress as proved
from _audit import EDGE, ROWS, SLACK, norm_point, widths
from _few import _fit
from _pingo import *

MORE, failed, rng = (1.1 if "--controls" in sys.argv else 1.0), [], np.random.default_rng(1)
SIGN, Y, RUN, AUDIT, SCORE = 4627, 3200, 4, 1 / 8, 1 / 2  # a claim's signature, an audited nonce, blocks under one turn, the two rates
# At level 12: an attempt misses, by the bound and by the search; it breaks the bound on z, by the bound and by the search; the step, of which j
# cheaters at level 40 add j at most. All but the first and the last are from blame_audit.out. Bounds are rounded up.
MISS = {7: (0.26, 0.090, 0.129, 0.058, 0.178), 13: (0.35, 0.121, 0.155, 0.071, 0.114), 17: (0.42, 0.152, 0.175, 0.072, 0.080)}
RATE = 0.28  # GB of streams per second with cSHAKE, as in proofs/pingo.md
SIZE = lambda t: [(16 if t == 7 else 15, 1280), (13, 1536), (21, 11), (11, 33)]  # the entries of the dispute on responses


def check(name, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", name, round(found, 2), "printed", printed)
    failed.extend([] if ok else [name])


def pool_of(t, f, n, size):
    """(sent, received, rounds) of a whole pool, in which each signer shows a polynomial for the toss."""
    up, down, rounds = pool_bytes(t, f, t, n, attempts=size)
    return up + size * coin_bits(t, n) / 8 + 32 * f, down + size * coin_bits(t, n) / 8, rounds


def responses(t, f):
    """(sent in R1, sent in R2, received, GB of streams) by a signer in the dispute on responses."""
    one = ceil(sum(k * bits(m, t, f, 46) for m, k in SIZE(t)) / 8) + 25 * 32 + 32 * (f + 1)
    streams = ((t - 1) * comb(t - 2, f) + comb(t - 1, f)) * (sum(k * (4 + (m + 46) / 4) for m, k in SIZE(t)) + 26 * 32) / 1e9
    return one, 23 * (t + 1 + 2 * f) + 1, 64 + (t - 1) * (64 + 17 * 32 + 32 * (f + 1) + 250 + 23 * (2 + 2 * f)), streams


def pair(t, n, f, tie=False):
    """(bytes, rounds) of one end of a pair dispute: a claim, sums of at most 81 parts a round, a leaf with its path."""
    leaves, size = (comb(n - 2, f - 1) + 1, 23) if tie else (comb(t - 2, f - 1), 32)
    rounds = max(1, ceil(log(leaves, 81) - 1e-9))
    return SIGN + size * (1 + rounds * ceil(leaves**(1 / rounds) - 1e-9)) + (3712 if tie else 32) + 64 * ceil(log2(comb(n - 2, f - 1) + 2)), rounds + 3


def replay(t, f):
    return 32 * (comb(t, f) + comb(t, 2)) / t + 64 + 128 * 64 + 32 * ceil(comb(t - 1, f) / 128) + SIGN + 1300


def points(t, n, p, passes, audit=0.0, score=0.0, new=True, trigger=0.0):
    """Schedules (rounds, sent, (K, blocks, calls), received with f readers, blocks used), on the base's grid of K."""
    f, chain_, out = (n - 1) // 3, ROWS[t, n][2], []
    for K in map(int, np.unique(np.geomspace(1, 5 / CALM[t] + 4, 40).astype(int))):
        up, down, few = prices(t, f, t, chain_, K)
        up[0] += 1.92 * (MORE - 1)
        one = 1 - (1 - p)**K
        if new:
            if K == 1 and audit:
                continue
            proof, brief, (r1, r2, r3, _) = sum(proof_bytes(t, f, t)) + 32 + 64 * ceil(log2(K)), 64 + 16 * 32, responses(t, f)
            one = 1 - (1 - audit) * (1 - p)**K - audit * (1 - p)**(K - 1)
            up[0] += 32 * f / POOL / 1000
            up[1] += trigger * (r1 + r2) / 1000  # the polynomial takes the bytes of the keepers' values
            up[2] += (32 * (f + 1)**2 / t / RUN + audit * Y + (1 - one) * score * (proof + 32 * (f + 1) + 1)) / 1000
            few = (f * (proof + 32) + (t - 1 - f) * brief + 32 * f + 50 + trigger * r3) / 1000
            down[2] += ((32 * (f + 1) + 80) / RUN + 2 + (1 - one) * score * ((t - 1) * brief + 32 * f + 50)) / 1000
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)):
            run = lambda per, call, fixed: session(blocks, one, passes, K * per + fixed, call, 0, 2, 2, want)
            out.append((*run(*up), (K, blocks, want), run(down[0], few, down[2])[1], run(0, 0, 1)[1]))
    return out


def scores(b, count, sides, nu=1 + 8 / NORM, size=400000):
    """Samples of the sums of the lowest and the highest scores of 'count' cheaters, in nats."""
    chance, high = shells()
    low = np.append(chi.ppf(CUT, 257), high[:-1]) if sides == 2 else 0 * high
    l = rng.choice(16, (size, count), p=chance / chance.sum())
    g = rng.standard_normal((size, count))
    w = nu * b * g / np.sqrt(g**2 + rng.chisquare(256, (size, count)))
    ends = np.stack([w * low[l], w * high[l]])
    return (ends.min(axis=0) - margin(b) - b * b / 2).sum(axis=1), (ends.max(axis=0) + margin(b) - b * b / 2).sum(axis=1)


print("1. With all additions off, the base's bytes at five rounds, sent and received with f readers")
CALM = {t: exp(-ROWS[t, n][1]) * -expm1(-WINDOW) for t, n in ROWS}
FORMAT = {t: HINTS(ROWS[t, n][4]) * z_rate(PS, ROWS[t, n][3]) - _fit.MARGIN for t, n in ROWS}
for (t, n), sent, few in zip(ROWS, (16.6, 26.1, 35.7), (22.3, 45.9, 66.0)):
    pts = points(t, n, CALM[t], FORMAT[t], new=False)
    check(f"{t} of {n}", at_rounds(pts, 5), sent, 0.004)
    print(f"     received {other(pts, 5, 3):.1f}, printed {few}")

print("\n2. Scores of f cheaters by quadrature: row | p | q0 / p, largest means of p- / p and p+ / p | their deviations | q0 / p with the upper end of a shell only, on a sample")
for t, n in ROWS:
    f, b, s = (n - 1) // 3, ROWS[t, n][0], proved.scores(t, n)
    print(f"{t} of {n} | {s['p']:.4f} | {s['q0'] / s['p']:.3f}, {s['mean'][0] / s['p']:.3f}, {s['mean'][1] / s['p']:.3f} |"
          f" {sqrt(s['var'][0]) / s['p']:.3f}, {sqrt(s['var'][1]) / s['p']:.3f} | {np.exp(scores(b, f, 1)[0]).mean():.3f}")
    high = np.sort(np.exp(scores(MORE * b, f, 2)[1]))[::-1]
    check(f"{t} of {n}: the part of p+ / p from its top tenth, on 400,000 samples, in percent", 100 * high[:40000].sum() / len(high), round(100 * proved.top(t, n, 0.1)[0] / s["p"], 2), 0.004)
if MORE > 1:
    print(len(failed), "of 6 checks fail")
    sys.exit(len(failed) != 6)

print("\n3. Calm: row, audit rates | kB sent, received with f readers at five rounds | per party with the coordinator's traffic | sent by the coordinator")
TRIGGER = {t: 2560 * ndtr(-(EDGE - SLACK) / ROWS[t, n][3]) for t, n in ROWS}
RATES = ((1 / 16, 1 / 4), (AUDIT, SCORE), (1 / 4, 1 / 2), (1 / 4, 1), (1, 1))
for t, n in ROWS:
    for audit, score in ((0, 0),) + RATES:
        pts = points(t, n, CALM[t], FORMAT[t], audit, score, trigger=TRIGGER[t])
        up, few = at_rounds(pts, 5), other(pts, 5, 3)
        print(f"{t} of {n}, {audit:.3f}, {score:.3f} | {up:.1f}, {few:.1f} | {(t - 1) * (up + few) / n:.0f} | {(t - 1) * few:.0f}")


@lru_cache(None)
def theorem(t, n, K, audit, score):
    """An estimate of the blocks lost to cheaters, for blocks of K attempts, with the cuts."""
    cuts = proved.best(t, n, K, MISS[t][0], MISS[t][4], audit, score)
    return dict(proved.theorem(t, n, K, MISS[t][0], MISS[t][4], audit, score, cuts), cuts=cuts)


def leaning(t, n, chance):
    """The share of releases on attempts of this chance, if scores lean on them."""
    return proved.top(t, n, chance)[0] / proved.scores(t, n)["q0"]


print(f"\n4. An estimate of the blocks lost to cheaters, at the rates {AUDIT} and {SCORE}: row, K | M0, M1, S0, S1, a | q2 / p, its level / p | q3 / p, q4 / p, q5, q6 | deviation of a block, e(a) | A0, A1, A2, L, L' | x0, x-bar | L + 8 L'")
print("   then, if the toss fixes all scores, on 20,000 pools: the deviation of a pool's sum, the mean gain from leaving a pool at the best place, the same in the best of 1,000 pools, and the mean part above a")
BLOCK = {}
for t, n in ROWS:
    calm = min((x for x in points(t, n, CALM[t], FORMAT[t], AUDIT, SCORE, trigger=TRIGGER[t]) if x[2][1] == 1), key=lambda x: abs(x[0] - 5))
    K, f, s = calm[2][0], (n - 1) // 3, proved.scores(t, n)
    BLOCK[t], r = calm, theorem(t, n, K, AUDIT, SCORE)
    print(f"{t} of {n}, {K} | {r['cuts']} | {r['q2']:.3f}, {r['level']:.3f} | {r['q3']:.4f}, {r['q4']:.4f}, {r['q5']:.1e}, {r['q6']:.1e} | {r['d']:.3f}, {r['e']:.3f} |"
          f" {r['a0']:.1f}, {r['a1']:.1f}, {r['a2']:.1f}, {r['L']:.1f}, {r['strike']:.2f} | {r['x0']:.3f}, {r['xbar']:.3f} | {r['L'] + 8 * r['strike']:.1f}")
    low, high = (s["p"] * np.exp(x[:399000]).reshape(-1, K) for x in scores(ROWS[t, n][0], f, 2))
    u = (np.arange(16) + 0.5) / 16
    whole = np.prod(1 - u[:, None, None] * low, axis=2)
    given = np.prod(1 - low, axis=1) + MISS[t][0] * (high * (whole[:, :, None] / (1 - u[:, None, None] * low)).mean(axis=0)).sum(axis=1)
    walks = np.random.default_rng(t).choice(given.mean() - given, (20000, POOL // K)).cumsum(axis=1)
    gain = walks.max(axis=1).clip(0)
    print(f"   {walks[:, -1].std():.2f}, {gain.mean():.2f}, {gain.reshape(20, 1000).max(axis=1).mean():.2f}, {np.maximum(gain - r['cuts'][4], 0).mean():.4f}")
    failed.extend([t] * bool(given.std() > r["d"] or np.maximum(gain - r["cuts"][4], 0).mean() > r["e"] or s["capped"] > 2.0**-40))
print("   Beside f cheaters inside all bounds, single blocks: row | calm | by the search, with scores that lean on misses | by the bound; each as rounds, kB sent, received, per party"
      " | shares of releases that miss and that draw the dispute, seconds of streams for disputes per signature: by the search; by the bound")
for t, n in ROWS:
    calm, cells, shares, K = BLOCK[t], [], [], BLOCK[t][2][0]
    r = theorem(t, n, K, AUDIT, SCORE)
    for passes, trigger in ((1 - leaning(t, n, MISS[t][1]), leaning(t, n, MISS[t][3])), (1 - (r["xbar"] - r["x0"]) / (1 - r["x0"]), leaning(t, n, MISS[t][2]))):
        cells.append([x for x in points(t, n, proved.scores(t, n)["q0"], passes, AUDIT, SCORE, trigger=trigger) if x[2] == calm[2]][0])
        shares.append(f"{1 - passes:.2f}, {trigger:.2f}, {trigger / passes * responses(t, (n - 1) // 3)[3] / RATE:.1f}")
    print(f"   {t} of {n} | " + " | ".join(f"{x[0]:.1f}, {x[1]:.1f}, {x[3]:.0f}, {(t - 1) * (x[1] + x[3]) / n:.0f}" for x in [calm] + cells) + " | " + "; ".join(shares))

print("\n5. kB sent by a party: row | R1, R2, received, GB of streams | pair, rounds | pair on a tie, rounds | opened pool | pool of 1,000: sent, received, rounds | pool of 100 | a silent party")
for t, n in ROWS:
    f, k = (n - 1) // 3, lambda xs: ", ".join(f"{x / 1000:.1f}" for x in xs)
    big, small, r = pool_of(t, f, ROWS[t, n][2], 1000), pool_of(t, f, ROWS[t, n][2], 100), responses(t, f)
    print(f"{t} of {n} | {k(r[:3])}, {r[3]:.2f} | {k(pair(t, n, f)[:1])}, {pair(t, n, f)[1]} | {k(pair(t, n, f, True)[:1])}, {pair(t, n, f, True)[1]} | {replay(t, f) / 1000:.1f} | "
          f"{k(big[:2])}, {big[2]} | {k(small[:2])}, {small[2]} | {(big[0] + RUN * BLOCK[t][2][0] * 1922) / 1000:.0f}")

print("\n6. Until f cheaters are out, by the estimate of section 4: row, rates | L, L', x-bar | blocks for each, for all | MB sent per signer, received")
print("   A name drops two pools of 1,000 and a run of four committed blocks, and the dearest dispute is counted each time, with a dispute on responses for each of the L + 8 L' lost blocks.")
for t, n in ROWS:
    f, K, trigger = (n - 1) // 3, BLOCK[t][2][0], leaning(t, n, MISS[t][2])
    for audit, score in RATES:
        r, pool, d = theorem(t, n, K, audit, score), pool_of(t, f, ROWS[t, n][2], 1000), responses(t, f)
        passes = 1 - (r["xbar"] - r["x0"]) / (1 - r["x0"])
        stay = [x for x in points(t, n, proved.scores(t, n)["q0"], passes, audit, score, trigger=trigger) if x[2] == BLOCK[t][2]][0]
        up, down, lose = stay[1] / stay[4], stay[3] / stay[4], r["L"] + 8 * r["strike"]
        each, extra = lose / (1 - r["xbar"]), pool[0] + max(d[0] + d[1] + pair(t, n, f, True)[0], replay(t, f)) + lose * (d[0] + d[1])
        print(f"{t} of {n}, {audit:.3f}, {score:.3f} | {r['L']:.1f}, {r['strike']:.2f}, {r['xbar']:.2f} | {each:.0f}, {f * each:.0f} | "
              f"{f * (each * up + (pool[0] + RUN * K * 1922 + extra) / 1000) / 1000:.1f}, {f * (each * down + (2 * pool[1] + (1 + lose) * d[2] + 2 * SIGN) / 1000) / 1000:.1f}")


def lost(t, K, spoil=0.0, push=0.0, only=False, sight=False, runs=20000):
    """One cheater spoils a share of its nonces beyond all tests, or pushes a share of its scores out of the window, until it is named.
    With only, it pushes down each attempt that it has not spoiled. With sight, it reads honest scores first and pushes down a lone pass.
    Gives the blocks lost beyond the calm rate."""
    p, total, calm = CALM[t], 0.0, 1 - (1 - (1 - AUDIT) * (1 - CALM[t])**K - AUDIT * (1 - CALM[t])**(K - 1)) * FORMAT[t]
    for _ in range(runs):
        while True:
            bad, scored = rng.random(K) < spoil, np.ones(K, bool)
            false = ~bad if only else rng.random(K) < push
            if rng.random() < AUDIT:
                k = rng.integers(K)
                scored[k] = False
                if bad[k]:
                    total += 1 - calm
                    break
            good = (rng.random(K) < p) & scored
            false = good & (good.sum() == 1) if sight else false
            passing = np.flatnonzero(good & ~false)
            fails = not len(passing) or bad[rng.choice(passing)] or rng.random() > FORMAT[t]
            total += fails - calm
            if not len(passing) and rng.random() < SCORE and false[rng.choice(np.flatnonzero(scored))]:
                break
    return total / runs


print("\n7. A simulation of one steady cheater: row | blocks lost until it is named: all, half and a fifth of its nonces spoiled | all, half and a fifth of its scores pushed down"
      " | half spoiled and the others pushed down | silence | with links that are not private")
for t, n in ROWS:
    K = BLOCK[t][2][0]
    found = [lost(t, K, spoil=s, runs=4000) for s in (1, 0.5, 0.2)], [lost(t, K, push=s, runs=4000) for s in (1, 0.5, 0.2)], lost(t, K, spoil=0.5, only=True, runs=4000)
    print(f"{t} of {n} | " + " | ".join(", ".join(f"{v:.1f}" for v in part) for part in found[:2]) + f" | {found[2]:.1f} | 1 | {lost(t, K, sight=True, runs=4000):.1f}")
    failed.extend([t] * bool(max(found[0] + found[1] + [found[2]]) > theorem(t, n, K, AUDIT, SCORE)["L"]))

print("\n8. Masks: row | sum of D^2 / W^2 of R1 in the unit where a proof has 305 | log2 of kept pieces | bits lost beyond the base's: masks; with 2^-5.9; with the second cut")
for t, n in ROWS:
    f, (one, two, noise), b = (n - 1) // 3, widths(t, n), ROWS[t, n][0]
    ny, ne = ceil(one * sqrt(norm_point(170, 128)) / 1000) * 1000, ceil((noise * sqrt(norm_point(170)) + 4092 * sqrt(1536)) / 1000) * 1000
    roots = 10 * (4 * ny**2 / 4**21 + 8 * ny / 4**11) + 4 * ne**2 / 4**21 + 8 * ne / 4**11  # the first root is at most 2N, and the rest at most four times that
    add, kappa = (10 * ny**2 / 4**SIZE(t)[0][0] + ne**2 / 4**13 + roots) / 64, (b * 2**14 / STEP / 7)**2 / 4.0**14

    def loss(s, edge):
        c0 = 0.51 / 7.988 * (2.0**64 * max((f + 1) * s, t * (s / 2 + 20)) + 2.0**62 * max((f + 1) * kappa, t * (kappa / 2 + 1))) / 4.0**43
        return min((x * c0 + edge) / log(2) + 192 / x for x in np.geomspace(2, 2**12, 3000))
    base, more, edge = loss(305, 2.0**-9), loss(305 + add, 2.0**-9), loss(305 + add, 2.0**-5.9)
    print(f"{t} of {n} | {ceil(add)} | {log2(2.0**64 * 2 * t * (311 + 2860)):.2f} | {more - base:.3f}; {edge - base:.3f}; {edge - base + t * 2.0**(72 - 86) / log(2):.3f}")


def events(f, s, honest):
    """The most events that f cheaters can force if the queue starts with 'honest' honest entries of s stays."""
    @lru_cache(None)
    def go(queue, free, named):
        moves = [(1, queue + ((1, c + 1),), free[:i] + free[i + 1:], named) for i, c in enumerate(free)]  # late
        moves += [(1, queue, free[:i] + free[i + 1:], named + 1) for i in range(len(free))]  # named
        moves += [(0, queue[:i] + queue[i + 1:], free, named + 1) for i, e in enumerate(queue) if e[0]]  # named in the queue
        best = 0
        for gain, q, rest, k in moves:
            while len(q) > f - k:
                j = min(range(len(q)), key=lambda x: (q[x][1], x))
                q, rest = q[:j] + q[j + 1:], rest + ((q[j][1],) if q[j][0] else ())
            best = max(best, gain + go(q, tuple(sorted(rest)), k))
        return best
    return go(((0, s),) * honest, (0,) * f, 0)


print("\n9. The queue: f | most events if it starts with no honest entry | with f honest entries of 1 to 4 stays")
for f in (2, 3, 4):
    found = [events(f, s, f) for s in (1, 2, 3, 4)]
    print(f"{f} | {events(f, 1, 0)} | {found}")
    failed.extend([f] * bool(events(f, 1, 0) > f or any(e > s * f for s, e in zip((1, 2, 3, 4), found))))
one = 1.01 * 2.0**-12
print(f"10. log2 of the chance that an audit makes an honest party late: {log2(1.01 * 2.0**-40 + one * comb(1023, 8) * one**8):.2f}; of the terms that read no call at 17 of 25:"
      f" {log2(2.0**-219 + 17 * 2.0**(64 - 159) + 2.0**(64 - 240) + 8 * 2.0**(72 - 169.9) + 2.0**(72 - 350) + 2.0**(76 - 181) + 17 * 2.0**(72 - 166.5) + 25 * 2.0**-130):.2f}")

print("\n11. Calm on two more rows of the base, which the theorems do not cover: row | kB sent by a signer, mean over all parties | per party with the coordinator's traffic")
for (t, n), row in {(5, 7): (0.0427, 0.90, 12, 115000, 20250), (9, 13): (0.0475, 1.35, 13, 117500, 20500)}.items():
    ROWS[t, n], CALM[t] = row, exp(-row[1]) * -expm1(-WINDOW)
    pts = points(t, n, CALM[t], HINTS(row[4]) * z_rate(PS, row[3]) - _fit.MARGIN, AUDIT, SCORE, trigger=2560 * ndtr(-(EDGE - SLACK) / row[3]))
    up, few = at_rounds(pts, 5), other(pts, 5, 3)
    print(f"{t} of {n} | {up:.1f}, {up * t / n:.1f} | {(t - 1) * (up + few) / n:.0f}")
sys.exit(bool(failed))
