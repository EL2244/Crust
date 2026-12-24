"""Costs of the rows of proofs/glaze-helpers-whole.md, in the session model of the base.

Run: python3 helped_costs.py              (about three minutes)
     python3 helped_costs.py --controls   raises each level by a fifth; each check of section 1 must then fail
Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready.
"""
from _helped_model import *
from _helped_rows import ROWS, key, level, name, turns, whole

STRETCH, failed = (1.2 if "--controls" in sys.argv else 1.0), []
rate = lambda r: passing(r[5], r[6], whole(r))
tries = lambda r: exp(r[8] / 100) / -expm1(-WINDOW) / rate(r)
pool_of = lambda r: 1000 if r[3] < 6 else 4000


def check(what, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", what, round(float(found), 2), "against", round(float(printed), 2))
    failed.extend([] if ok else [what])


def played(p, passes, K, m, count=200000):
    """(rounds, series) for a signature, by playing blocks one at a time."""
    rng, rounds, series, left, signed = np.random.default_rng(1), 0, 0, 0, 0
    for hit, good in zip(rng.random(count) < 1 - (1 - p)**K, rng.random(count) < passes):
        series, left = series + (left == 0), (left or m) - 1
        rounds, left, signed = rounds + (5 if hit else 2), 0 if hit else left, signed + (hit and good)
    return rounds / signed, series / signed


print("1. The model beside printed rows (pingo.md, Table 6; helpers_ahead_costs.out, on its counts), and beside a play of series")
for what, (t, f, a, top, passes, n, load, sets), printed in (("5 of 5", (5, 2, 3, 1.07, 0.972, 12, 0.6, 5), (9.5, 13.5)), ("four sets", (5, 2, 3, 1.34, 0.958, 13, 2 / 3, 6), (13.0, 16.4)),
                                                              ("17 of 25", (17, 8, 17, 2.02, 0.933, 15, 1, 1), (35.7, 91.0))):
    pts = online(t, f, a, top * STRETCH, passes, n, load, 1, sets)
    check(f"{what}: kB sent at five rounds", at_rounds(pts, 5), printed[0], 0.01)
    check(f"{what}: received", other(pts, 5, 3), printed[1], 0.01)
x = best(ahead(4, 1.94 * STRETCH, 0.936, 15, "coin", counts=(101, 43, 5, 30)), 10)
check("5 of 9 with a secret coin, ten rounds: a signer", x[1], 29, 0.03)
check("the same: it receives", x[3], 39, 0.05)
x = ahead(4, 1.94 * STRETCH, 0.936, 15, "plain", only=(4, 3))[0]
for what, found, wanted in zip(("rounds", "series"), (x[0], x[7]), played(exp(-1.94) * -expm1(-WINDOW), 0.936, 4, 3)):
    check(f"series of three blocks of four: {what} for a signature", found, wanted, 0.01)
if STRETCH > 1:
    print(len(failed), "of 10 checks fail")
    sys.exit(len(failed) != 10)

print("\n2. Row | format passes | attempts")
for r in ROWS:
    print(f"{name(r)} | {rate(r):.3f} | {tries(r):.1f}")

entry = lambda m: 4 + 2 * (m + 43) / 8
one = sum(k * entry(m) for m, k in ENTRIES.values()) + 19 * 32
print("\n3. Helpers online: kB sent at 4.5; 5; 6; 8 rounds | at 5 rounds: received, sent after the message, attempts used | pool of 1,000 with the roots of its blocks: kB sent, received, rounds | first signature, sent"
      " | MB of streams for a call | kB of seeds on disk")
for r in ROWS:
    if "o" in r[10]:
        (_, t, n, f, a), (load, checks, sets), coin = r[:5], turns(r), coin_bits(r[4], r[9]) / 8
        pts, (up, down, rounds) = online(t, f, a, r[8] / 100, rate(r), r[9], load, checks, sets), pool_online(t, f, a, r[9], load, checks, sets)
        own = online(t, f, a, r[8] / 100, rate(r), r[9], 1 if checks < 1 else load, 1, sets)  # an active signer of one set
        used, spent = other(own, 5, 5), other([(*y, y[5] / y[2]) for y in own], 5, 6)  # attempts and blocks that the mix of two schedules uses for a signature
        blocks = min(sets, ceil(3 * spent))
        small = pool_online(t, f, a, r[9], load if checks == 1 else 1, 1, blocks, ceil(3 * used))[0]
        roots, act, share = 64 * POOL * spent / used, load if checks == 1 else 1, load / checks  # share: the calls of the busiest holder in which it is active
        first = at_rounds(own, 5) + (small + 2 * used * (coin + act * roots / POOL) - used * pool_online(t, f, a, r[9], act, 1, sets)[0] / POOL) / 1000
        call = ((a - share) * comb(t - 2, f) + share * comb(t - 1, f)) * one + 2 * (f + 1) * 32 * comb(t - 1, f)
        up, down = pool_online(t, f, a, r[9], act, 1, sets)[0] + act * roots, pool_online(t, f, a, r[9], act, 1, sets)[1] + a * roots
        print(f"{name(r)} | " + "; ".join(f"{at_rounds(pts, x):.1f}" for x in (4.5, 5, 6, 8)) + " | " + ", ".join(f"{other(pts, 5, k):.1f}" for k in (3, 4, 5))
              + f" | {(up + POOL * coin) / 1000:.0f}, {(down + POOL * coin) / 1000:.0f}, {rounds} | {first:.0f} | {call / 1e6:.3g} | {32 * comb(n - 1, level(r) - 1) / 1000:,.1f}"
              + (f" | in one fixed set an active signer sends {at_rounds(own, 5):.1f} and receives {other(own, 5, 3):.1f}" if checks < 1 else ""), flush=True)

print("\n4. Helpers ahead, for each form and mean number of rounds: kB sent by a signer, a helper (in the mean, if spare holders take turns by pool), all parties")
print("   | received by a signer, a helper | sent after the message | attempts prepared, series, calls | MB of a pool at a helper")
for r in ROWS:
    if "a" in r[10]:
        (_, t, n, f, a), pool = r[:5], pool_of(r)
        print(f"{name(r)}, pools of {pool}: rounds of a pool {pool_ahead(f, r[9], 'plain', pool)[4]}, {pool_ahead(f, r[9], 'coin', pool)[4]}")
        for form, many in (("plain", (6, 8, 10)), ("coin", (8, 10, 15))):
            pts, turn = ahead(f, r[8] / 100, rate(r), r[9], form, pool, f / (n - f - 1)), f / (n - f - 1)
            for rounds in many:
                x = best(pts, rounds)
                print(f"   {form}, {rounds}: {x[1]:.1f}, {x[2]:.1f}, {a * x[1] + (n - a) * x[2]:.0f} | {x[3]:.1f}, {x[4]:.1f} | {x[5]:.1f} | {x[6]:.0f}, {x[7]:.2f}, {x[8]:.2f} | {x[2] / turn * pool / x[6] / 1000:.1f}")
            size = ceil(4 * tries(r))
            x = ahead(f, r[8] / 100, 1.0, r[9], form, size, only=(size, 1))[0]
            print(f"   {form}: a pool of one series of {size} takes {x[2] / x[7]:.0f} kB from a helper, in {pool_ahead(f, r[9], form, size)[4]} rounds", flush=True)

print("\n5. Work ahead: f | deposits for a series, kB: plain, coin; once for a pool | MB of streams for a series at a helper: plain; the powers add")
for f in (2, 3, 4, 5, 6, 8):
    series = (f + 1) * comb(2 * f - 1, f) * (one + 2) + 345 * 32 * (f + 1)**2
    print(f"{f} | {32 * (345 * (f + 1) + 1) / 1e3:.1f}, {32 * (98 * (f + 1) + 1) / 1e3:.1f}; {32 * (128 * (f + 1) + 2) / 1e3:.1f} | {series / 1e6:.3g}; {(31 * 32 * comb(2 * f, f) + 22 * 32 * (f + 1) * comb(2 * f - 1, f)) / 1e6:.3g}")
sys.exit(bool(failed))
