"""Rows and costs of proofs/pingo-helpers-ahead.md, in the session model of _few.py.

Run: python3 helpers_ahead_costs.py              (about two minutes)
     python3 helpers_ahead_costs.py --controls   lengthens every shift by a fifth; each check of section 1 must then fail
Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready.
"""
from _wider_check import *

STRETCH, failed, fitted = (1.2 if "--controls" in sys.argv else 1.0), [], {}
even, table = rime("_sharing").even, rime("_table").row
# places modulo P for a signer's masks, values of the folding, rounds from a call to the response, products for a series
FORMS = dict(plain=(346, 21, 3, 0), coin=(99, 43, 5, 30))


def check(name, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", name, round(float(found), 2), "against", round(float(printed), 2))
    failed.extend([] if ok else [name])


def plans(f, r, pool, form, word=32, turn=1.0, only=None, pack=1):
    """(rounds, a signer sends, a helper sends, a signer receives, a helper receives, sent after the message, attempts prepared, series, m, K).
    A series has m blocks of K attempts and ends at a call or with its last block. turn: the share of pools in which a spare holder helps.
    pack: places in one deposit. Masks and blinds then have degree f + pack - 1, so 2f + 2 pack - 1 holders make the pool, on seeds for all their sets of f."""
    t, out, (places, values, release, products) = f + 1, [], FORMS[form]
    d, p = Design(2 * f + 2 * pack - 1, f, t, load=1, gates=False, kappas=1, pool=pool), exp(-r["top"]) * -expm1(-WINDOW)
    for K in ([only[0]] if only else map(int, np.unique(np.geomspace(1, 5 / p + 4, 36).astype(int)))):
        coin, fixed, proof, _, _ = d.parts(r["n"], K, 13)
        kappa, hit = 128 * d.entry_bits(14) / 8, 1 - (1 - p)**K
        for blocks, want in (((1, 1),) if only else ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3))):
            run = lambda per_block, call: session(blocks, hit, r["passes"], per_block / 1000, call / 1000, 0, 2, release, want)
            calls = sum(comb(blocks, j) * hit**j * (1 - hit)**(blocks - j) * min(j, want) for j in range(blocks + 1)) / blocks
            for m in ([only[1]] if only else range(1, 13)):
                more = 1 / (1 - (1 - calls)**m)
                size, path = m * K * more, 64 * (ceil(log2(m * K)) - ceil(log2(K)))
                levels = ceil(log(max(4, products * pool / (m * K)), 4))  # the check on the products of a pool
                test = (levels * 6 * word + 4 * word * (2 * f + 1) + (levels + 5) * 64 * f) * (products > 0)
                both = size * test / pool + more * products * word
                body = path + 2 + word * values - 672
                signer = size * (coin[0] + (fixed[0] + 64 * f) / pool) + 64 * more + both
                helper = size * (coin[0] + 32 / pack + (fixed[0] - kappa + 32 * t + (word * (128 * t + 1) + 32) / pack) / pool) + more * (word * (places + 1) * t + 32 * (t + 1)) / pack + both
                late = proof[0] + body + 1000 * RESPONSE + (word + 32) * (t + 1) + word * (products > 0)
                down = size * (coin[1] + (fixed[1] + 32 * (d.T - 1)) / pool) + 64 * f * more + both + f * (proof[1] + body) + 2 * t + 114 + word * (products > 0)
                out.append((*run(K * (1000 * CELLS + 2) + 112, late + signer), turn * run(0, helper)[1], run(K * 1000 * CELLS + 112 * t + 70, down)[1],
                            run(0, size * (coin[1] + (fixed[1] - f * kappa) / pool) + both)[1], run(2 * K + 48, late)[1], run(0, 1000 * size)[1], run(0, 1000 * more)[1], m, K))
    return out


def best(points, rounds):
    """The mix of two schedules at this mean number of rounds with the least price, among the 90 cheapest on each side: the bytes of the busiest party plus a tenth of the bytes of both kinds."""
    price = lambda x: max(x[1], x[2]) + 0.1 * (x[1] + x[2])
    keep = sorted(points, key=price)
    fast, slow = np.array([x for x in keep if x[0] <= rounds][:90]), np.array([x for x in keep if x[0] > rounds][:90])
    if not len(fast):
        return None
    mixes = fast if not len(slow) else np.concatenate([fast] + [x + (slow - x) * ((rounds - x[0]) / (slow[:, :1] - x[0])) for x in fast])
    return mixes[np.argmin(np.maximum(mixes[:, 1], mixes[:, 2]) + 0.1 * (mixes[:, 1] + mixes[:, 2]))]


def played(p, passes, K, m, count=200000):
    """(rounds, series) for a signature, by playing blocks one at a time."""
    rng, rounds, series, left = np.random.default_rng(1), 0, 0, 0
    for hit, good in zip(rng.random(count) < 1 - (1 - p)**K, rng.random(count) < passes):
        series, left = series + (left == 0), (left or m) - 1
        rounds, left = rounds + (5 if hit else 2), 0 if hit else left
        played.signed += hit and good
    return rounds / played.signed, series / played.signed


print("1. The model beside printed rows (proofs/pingo.md, Tables 5 and 6), and beside a play of blocks and series")
for t, n, f, a, v, key, printed in ((5, 5, 2, 3, ramp(3, 5, 2), GAUSS, (3.0, 9.6)), (7, 10, 3, 4, ramp(4, 10, 3), GAUSS, (5.2, 13.7)), (5, 5, 2, 3, even(3, 5, 3), STOCK, (6.0, 16.5))):
    r = fit_row(Design(t, f, a), n * comb(n - 1, a - 1), v, key, cells=(10,), stretch=STRETCH)
    check(f"{t} of {n}, {a} active: attempts", r["attempts"], printed[0], 0.05)
    check(f"{t} of {n}, {a} active: kB at five rounds", at_rounds(r["points"], 5), printed[1], 0.03)
x, played.signed = plans(4, dict(top=1.94 * STRETCH, passes=0.936, n=15), 1000, "plain", only=(4, 3))[0], 0
for name, found, wanted in zip(("rounds", "series"), (x[0], x[7]), played(exp(-1.94) * -expm1(-WINDOW), 0.936, 4, 3)):
    check(f"5 of 9, series of three blocks of four: {name} for a signature", found, wanted, 0.01)
if STRETCH > 1:
    print(len(failed), "of 8 checks fail")
    sys.exit(len(failed) != 8)

print("\n2. Rows: key, T of N | variance | deviations | B | level | chain | format passes | attempts | 2^72 (Z - 1) | log2 of a total beyond 7.3 nats, largest over the count of cheaters")
print("   then for each form and mean number of rounds: kB sent by a signer, a helper (in the mean, if spare holders take turns by pool), all parties")
print("   | received by a signer, a helper | sent after the message | attempts prepared, series | MB of a pool at a helper")
for kind, f, n in (("ramp", 2, 5), ("ramp", 2, 9), ("ramp", 3, 7), ("ramp", 3, 10), ("ramp", 4, 9), ("ramp", 4, 13), ("ramp", 5, 11), ("ramp", 6, 13), ("ramp", 6, 19), ("ramp", 8, 17),
                   ("stock", 2, 5), ("stock", 3, 7), ("triangle", 2, 5), ("triangle", 3, 7), ("triangle", 4, 9), ("triangle", 6, 13), ("triangle", 8, 17)):
    t, pool, turn = f + 1, (1000 if f < 6 else 4000), f / (n - f - 1)
    v, key, rests = dict(ramp=(0, GAUSS, n * comb(n - 1, f)), stock=(even(t, n, t) if kind == "stock" else 0, STOCK, n * comb(n - 1, f)), triangle=(1.25, STOCK, f + 5))[kind]
    v = v or ramp(t, n, f)
    r, centred = (fit_row(Design(2 * f + 1, f, t, load=1, gates=False, kappas=1), rests, v, key, cells=(10,), centred=x) for x in (False, True))
    fitted[kind, f, n] = r
    z = max(exp(lack(r["top"], t, c, r["b"], MASS, margin(r["b"]), pi * STEP**2 / 2) + 72 * log(2)) for c in range(t)) + 0.01 + t * 2.0**72 * CUT
    assert z <= 0.28 and r["b"] <= 0.17 and r["n"] * log(2) + 7.3 < 2**13 * STEP + r["top"] and r["top"] + WINDOW + 7.3 < 2**13 * STEP
    print(f"{kind} {t} of {n} | {v:.3f} | {r['first']}; {r['second']} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | {r['passes']:.3f} | {r['attempts']:.1f} | {z:.3f}"
          f" | {ceil(max(far_tail(t, c, r['b'], margin(r['b']), 7.3) for c in range(t)))}")
    for form, many in (("plain", (6, 8, 9, 10)), ("coin", (8, 9, 10, 15))):
        pts = plans(f, r, pool, form, turn=turn)
        for rounds in many:
            x = best(pts, rounds)
            print(f"   {form}, {rounds}: {x[1]:.1f}, {x[2]:.1f}, {t * x[1] + (n - t) * x[2]:.0f} | {x[3]:.1f}, {x[4]:.1f} | {x[5]:.1f} | {x[6]:.0f}, {x[7]:.2f} | {x[2] / turn * pool / x[6] / 1000:.1f}")
        at = 8 if form == "plain" else 10
        short, c, c8 = best(plans(f, r, pool, form, 26, turn), at), *(best(plans(f, centred, pool, form, turn=turn), x) for x in (at, 8))
        size = ceil(4 * exp(r["top"]))
        one = plans(f, r | dict(passes=1.0), size, form, only=(size, 1))[0]
        print(f"   {form}, {at}: a prime of 208 bits {short[1]:.1f}, {short[2]:.1f}; a centred row {c[1]:.1f}, {c[2]:.1f} ({c8[1]:.1f} at 8); a pool of one series {one[2] / one[7]:.0f} kB from a helper; pools of {pool}", flush=True)

print("\n3. Rime with no helper and more than T attempts in a session, as its proof asks, kB at 6; 8; 10 rounds")
for name in ("ESTIMATES_65", "STOCK_65"):
    for t, n in ((3, 5), (4, 7), (5, 9))[:3 if name[0] == "E" else 1]:
        row_ = table(name, t, n)
        pts = [x for x in points(row_.M**-t, row_.c, CELLS, RESPONSE, 0.178) if x[2] > t]
        print(f"{name}, {t} of {n}: " + "; ".join(f"{at_rounds(pts, x):.1f}" for x in (6, 8, 10)))
r = fit_row(Design(25, 12, 13, load=1, gates=False, kappas=1), 25 * comb(24, 12), ramp(13, 25, 12), cells=(10, 11))
print(f"13 of 25, thirteen draw nonces: {r['attempts']:.0f} attempts; kB of commitments at 5; 8 rounds:", "; ".join(f"{other(r['points'], x, 6) * cell(r['bits'])[0] / 1000:.0f}" for x in (5, 8)))

print("Rows outside the theorem, kB of the busiest party: plain at 8; secret coin at 8, 10 and 15 rounds")
for name, f, n, v, rests in (("9 of 25, recentred", 8, 25, ramp(9, 25, 8), 25 * comb(24, 8)), *((f"{f + 1} of {2 * f + 1}, pairs and a triangle on Gaussian pieces", f, 2 * f + 1, 1.25 * 1.01, f + 5) for f in (3, 4, 6, 8))):
    r = fit_row(Design(2 * f + 1, f, f + 1, load=1, gates=False, kappas=1), rests, v, cells=(10,))
    pts = {form: plans(f, r, 1000 if f < 6 else 4000, form, turn=f / (n - f - 1)) for form in FORMS}
    print(f"{name}: " + "; ".join(f"{max(best(pts[form], x)[1:3]):.0f}" for form, x in (("plain", 8), ("coin", 8), ("coin", 10), ("coin", 15))))

print("\n4. Work: f | set seeds | MB of streams for a series at a helper, for a call at a signer | noises of groups, at N = 2f + 1")
one = sum(k * (16 + 2 * (m + 42) / 8) for m, k in ENTRIES.values()) + 21 * 32 + 2
for f in (2, 3, 4, 6, 8):
    print(f"{f} | {comb(2 * f, f)} | {(f + 1) * comb(2 * f - 1, f) * one / 1e6:.3g}, {(f * comb(2 * f - 1, f) + comb(2 * f, f)) * one / 1e6 + 347 * 32 * f * (f + 1) / 1e6:.3g}"
          f" | {sum(comb(2 * f, g - 1) for g in range(1, f + 1)):,}")

print("\n5. Packed deposits in the plain form at eight rounds, on the ramp rows with spare holders. All holders of a pool pay for the coins, entries grow with the count of seeds,")
print("   and the check of the engine keeps its price among 2f + 1. Row, places in a deposit | holders of a pool | set seeds of a holder; times those of the plain form")
print("   | on the schedule that section 2 picks: kB sent by a signer, a helper, all parties; share of all bytes saved | on the schedule with the fewest bytes of all parties: kB; share saved")
for (kind, f, n), r in fitted.items():
    for k in range(1, (n - 2 * f + 1) // 2 + 1) if n > 2 * f + 2 else ():
        t, holders = f + 1, 2 * f + 2 * k - 1
        pts = plans(f, r, 1000 if f < 6 else 4000, "plain", turn=(holders - t) / (n - t), pack=k)
        x, least = best(pts, 8), best([(y[0], t * y[1] + (n - t) * y[2], 0) for y in pts], 8)[1]
        whole = t * x[1] + (n - t) * x[2]
        plain = (whole, least) if k == 1 else plain
        print(f"{t} of {n}, {k} | {holders} | {comb(holders - 1, f):,}; {comb(holders - 1, f) / comb(2 * f, f):.1f} | {x[1]:.1f}, {x[2]:.1f}, {whole:.0f}; {100 * (1 - whole / plain[0]):.1f}%"
              f" | {least:.0f}; {100 * (1 - least / plain[1]):.1f}%", flush=True)
sys.exit(bool(failed))
