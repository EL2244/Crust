"""Rows and costs for proofs/ogive.md, beside the rivals in one model of sessions.

Run: python3 ogive_costs.py              (about two minutes)
     python3 ogive_costs.py --controls   lowers pass rates and lengthens a shift; each of the first four checks must then fail
Both sides send responses of 20 bits and choose their widths for bytes. A cell may mix two schedules.
Rounds count from the message on. They take it that pools and blocks are ready, and that spare commitments of the rivals wait for the repeats of failed sessions.
A stock is priced by the bytes that a party sends to make it, and its memory is not counted. Blocks hold 64 attempts, where the benchmark takes up to 24.
"""
import sys
from pathlib import Path

HERE, STRETCH = Path(__file__).absolute().parent, 1.1 if "--controls" in sys.argv else 1
exec((HERE / "committees_costs.py").read_text().split('r = row("STOCK_65", 2, 5)')[0])
from scipy.stats import chisquare      # noqa: E402

import _centred as CE      # noqa: E402
import committees_pool as cp      # noqa: E402
from _few import ROUNDING      # noqa: E402
from _ogive import Kit, alias, kit_counts, layers, pool_bytes, stage_bits      # noqa: E402

THREE, TWO, HALF, BLOCK, failed = (3.1, 3.2, 3.5, 4, 5), (2.15, 2.25, 2.5), 1.600, 64, []
GRIDS = ((4, 7), (3, 7), (3, 6), (4, 6))      # log2 of the steps in ln 2, and of the circle
num = lambda x: "-" if x is None else f"{x:.1f}"
kept = lambda v, L: exp(-3072 * exp(-2 * np.pi**2 * v * (16 * L / 8380416)**2))      # the chance that a draw on the image grid of 16 L points is kept
coarse = lambda v: next(L for L in (22, 24, 31, 32, 33, 44, 48, 62, 64) if kept(v, L) >= 0.06)
image = lambda v, grid: 0.096 * np.log2(16 * coarse(v)) * 1.005 + 0.001 if grid else 0.960      # kB for half of an image: indices on the grid, or cells


def hull(pts):
    out = []
    for x in sorted(pts):
        out += [x] * bool(not out or x[1] < out[-1][1])
    return out


line = lambda pts, at=THREE: "; ".join(num(at_rounds(hull([p[:2] for p in pts]), r)) for r in at)


def check(name, holds):
    print("ok  " if holds else "FAIL", name, flush=True)
    failed.extend([] if holds else [name])


def stages(p, c, per, stage, fixed, call, most=64, wide=17):
    """(rounds, sent, first, later, places) for lists whose first stage has 'first' places and each later one 'later'."""
    out = []
    for first in range(1, wide):
        for later in range(1, first + 1):
            miss, n, cost, places, at = (1 - p)**first, 1, stage(first), first, first
            while miss > 1e-9:
                n, cost, places, new = n + miss, cost + miss * stage(later), places + miss * later, at + later > most
                n, cost, at, miss = n + miss * new, cost + miss * new * fixed, later if new else at + later, miss * (1 - p)**later
            out.append(((2 + n) / c, (per / p + cost + fixed + call) / c, first, later, places / c))
    return out


def three(p, c, nb, kit, cells=0.960):
    """Form (i): sent, and received on the same schedules."""
    up = stages(p, c, cells + 0.208 / BLOCK, lambda s: (stage_bits(s, nb) / 8 + s * kit) / 1000, 0.064, HALF + 0.064, wide=25)
    down = stages(p, c, 2 * cells + 0.336 / BLOCK, lambda s: (nb * s / 8 + 16 + s * kit) / 1000, 0.096 + 0.100, 0.032 + 0.016, wide=25)
    return [(*a, b[1]) for a, b in zip(up, down)]


def two_pairs(p, c, cells=0.960, half=HALF):
    up = stages(p, c, cells + 0.192 / BLOCK + 0.048 / 1024, lambda s: 0.032 * s + (s + 7) // 8 / 1000, 0.064 + 0.064, half)
    down = stages(p, c, 2 * cells + 0.480 / BLOCK, lambda s: 0.016, 0.064 + 0.100, 0.032 + 0.016)
    return [(*a, b[1]) for a, b in zip(up, down)]


def slots(own, groups, w, most):
    """For lists of L = 1 to 'most' places with w slots: (chance of a pass within the slots, attempts spent), with no reclaim without a pass."""
    steps = [(own**sum(x) * (1 - own)**(groups - sum(x)), x if groups == 2 else (x[0] & x[2], x[1] & x[0], x[2] & x[1])) for x in np.ndindex(*(2,) * groups) if not all(x)]
    state, win, spent, out = {(0,) * groups: 1.0}, 0, 0, []
    for k in range(1, most + 1):
        new, y = {}, sum(state.values()) * own**groups
        win, spent = win + y, spent + y * k
        for used, x in state.items():
            for y, mine in steps:
                after = tuple(u + m for u, m in zip(used, mine))
                if max(after) < w:
                    new[after] = new.get(after, 0) + x * y
        state = new
        out.append((win, spent + (1 - win) * k))
    return out


def answer(own, c, groups, half=HALF, cells=0.960):
    """Two rounds: (rounds, sent, w, L). The request names w and L."""
    key, out = 0.032 * (groups - 1), []
    for w in range(1, 9):
        for L, (win, spent) in enumerate(slots(own, groups, w, int(2.2 * w / own**(groups - 1)) + 2), 1):
            if L >= w:
                out.append((2 / (win * c), ((cells + 0.003) * spent + w * half + L * (key + 0.001) + 0.064 * groups) / (win * c), w, L))
    return out


def rime(kind, n, grid=False):
    """Rows (pass of one test, rate of combining, kB for half of an image) of Rime at 2 of n, scaled to other widths and sizes as in committees_costs.py."""
    (ln_m, v0), scale = printed(kind, 2, min(n, 5)), sqrt((1 + (n - 2) / 4) / 1.75) if n > 5 else 1
    return [(exp(-ln_m * scale * sqrt(v0 / v)), c, image(v, grid)) for _, v, c in widths(2, 2 * (not grid))]


def rival(kind, n, signers, response=3.2):
    a, more = 2 / signers, 0.080 * (kind == "shaped")
    fixed, flags, masked = a * (0.177 + more) + (1 - a) * 0.096, [], []
    for own, c, _ in rime(kind, n)[::2]:
        flags += points(own * own, c, 1.92 * a, response * a, fixed)
        masked += [session(K, own * own, c, a * (1.92 + own * response), 0, fixed, 2, 0, K) for K in range(1, 30)]
    return masked, flags


def fit(top, grid=False):
    """Form (i): the row with the fewest bytes at 3.2 rounds, and the schedules of all rows whose range fits their circle."""
    best, every = None, []
    for lg, nb in GRIDS:
        cm.STEP = log(2) / 2**lg
        for hidden, v, B, _, c in list(rows(top, 3, 2 * (not grid)))[:13:2]:
            level = ceil(level_for(B, 3) * 1000) / 1000
            lo, hi = ranges(B, level, 3)[:2]
            low = ceil(-lo / 2**lg)
            if hi <= 2**nb - 1 - low * 2**lg:
                pts = three(exp(-level), c, nb, KITS[lg, nb], image(v, grid))
                every, x = every + pts, at_rounds(hull([q[:2] for q in pts]), 3.2)
                if x and (best is None or x < best[0]):
                    best = x, lg, nb, hidden, v, B, level, lo, hi, low, c, pts
    cm.STEP = log(2) / 2**best[1]
    return *best, every


print("1. Checks")
r = row("STOCK_65", 2, 5)
check("the model of sessions returns Rime's 15.1 kB at 2 of 5 in sessions of three", abs(session(3, r.M**(-2 * STRETCH), r.c, 1.92, 3.68, 0.177)[1] - 15.1) < 0.1)
x = joint(bound(None, 2, 30, 20000)[0] * STRETCH**2, 3, 2, UP)
check("it returns 11.8, 8.4 and 7.5 kB of Glaze on committees at 3 of 5", show(x[7], (3.3, 4, 5)) == "11.8 | 8.4 | 7.5")
rng, p = np.random.default_rng(1), 0.26
first = rng.geometric(p, 8000000)
got = next(q for q in stages(p**STRETCH, 1, 1, lambda s: 0, 0, 0) if q[2:4] == (6, 3))
check("stages of six and three places: rounds and places by simulation", abs(got[0] - 3 - np.ceil(np.maximum(first - 6, 0) / 3).mean()) < 0.003 and abs(got[4] - 6 - 3 * np.ceil(np.maximum(first - 6, 0) / 3).mean()) < 0.01)
a = rng.random((200000, 9, 2)) < 0.62
hit, full = a.all(2), (a.cumsum(1) >= 3).any(2)
win = hit.any(1) & (hit.argmax(1) <= np.where(full.any(1), full.argmax(1), 9))
check("three slots on nine places: the chance of a pass by simulation", abs(slots(0.62**STRETCH, 2, 3, 9)[-1][0] - win.mean()) < 0.003)
if STRETCH > 1:
    sys.exit(len(failed) != 4)
cp.RUNS = 1 << 16
for lg, nb in ((3, 6), (4, 7)):
    k, size, low = Kit(1, lg, nb), 2**nb, 2**(lg + 1)
    E, masks, b = k.run()
    n = rng.integers(-low, size - low, cp.RUNS)
    bit = np.bitwise_xor.reduce(b[(masks.sum(axis=0) + n + low) % size, :, np.arange(cp.RUNS)], axis=1)
    law_ = np.append((1 - 2**(-1 / 2**lg)) * 2**(-np.arange(size - low - 1) / 2**lg), 2**(-(size - low - 1) / 2**lg))
    check(f"a kit on {size} values: {k.sent} bits sent, {k.slots} products in the relations, no false relation", k.bad == 0)
    check(f"its bit at the masked count is [E >= n] for all counts from {-low} to {size - low - 1}", bool((bit == (E >= n)).all()))
    check(f"E is geometric up to {size - low - 1}, which holds the tail", chisquare(np.bincount(E, minlength=size - low), cp.RUNS * law_).pvalue > 0.001)
    k = Kit(1, lg, nb, lie=k.verdict_at + 5)
    check("a flipped verdict bit fails its relation", k.run() is not None and k.bad > 0)
print(f"masses of the low part exceed the ideal ones by at most 2^{alias(4)[2]:.2f} on 16 cells and 2^{alias(3)[2]:.2f} on 8")
COUNTS = {g: kit_counts(*g, 2) for g in GRIDS}
KITS = {g: pool_bytes(1024, *x) / 1024 for g, x in COUNTS.items()}
print("kits: steps, circle | bits | bytes in pools of 1,024; 256; 64:", "; ".join(f"{2**g[0]}, {2**g[1]} | {x[0]} | " + ", ".join(f"{pool_bytes(s, *x) / s:.0f}" for s in (1024, 256, 64)) for g, x in COUNTS.items()))
print("layers of a kit:", "; ".join(f"{layers(*g, a)} at {2**g[0]}, {2**g[1]}, {a}" for g, a in (((3, 6), 2), ((3, 7), 2), ((3, 7), 3), ((4, 7), 2))), "| a pool takes five rounds more")

at = lambda pts, r: min((q for q in pts if q[0] <= r), key=lambda q: q[1])
print("\n2. Three signers. Rows: pieces, N | steps, circle, blocks under zero | hid | V/10^5 | B | level | range | combines | attempts | order, bits lost")
found, least, short = {}, [], (UP[0], HALF + 0.064, UP[2])
for grid in (False, True):
    for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
        for n in (3, 4, 5) if grid else (3, 4, 5, 7, 10, 13):
            top = bound(dist, n - 3, 3 * comb(n, 3), 20000)[0]
            cm.STEP, name_ = STEP, name + " on a grid" * grid
            old = joint(top, 3, 2 * (not grid), short)
            old += (sum((points(old[5] * exp(old[3] - x[3]), x[4], short[0] - 0.960 + image(x[1], grid), *short[1:]) for x in list(rows(top, 3, 2 * (not grid)))[:13:2]), old[7] * (not grid)),)
            _, lg, nb, hidden, v, B, level, lo, hi, low, c, pts, every = found[name_, n] = fit(top, grid)
            a, loss = best_order(B, level, 3)
            print(f"{name_}, {n} | {2**lg}, {2**nb}, {low} | {hidden} | {v / 1e5:.0f} | {B:.4f} | {level:.3f} | {lo} to {hi} | {c:.3f} | {exp(level) / c:.2f} | {a}, {loss:.1f}"
                  + f" | {16 * coarse(v)} points, {1000 * image(v, 1):.0f} B, kept {kept(v, coarse(v)):.2f}" * grid, flush=True)
            (k, mass), delta, _ = lack(B, level, 3)
            peak = k[np.logaddexp.accumulate(mass[::-1])[::-1] > -200 * log(2)][-1]
            assert a * np.log1p(exp(delta[np.logaddexp.accumulate(mass) > -200 * log(2)][0])) < 130 * log(2) and V0 / v * B * B > STEP**2 / 31 and clip(B, level, 3) < 0.401
            least.append(exp(-cm.STEP * peak - level / 3) / (1 + exp(delta[k == peak][0])))
            found[name_, n] += (old,)
print(f"a pass has chance {floor(1e4 * min(least)) / 1e4:.4f} or more below the tail 2^-200, so 2^20 trials fail with chance under 2^-{floor(2**20 * min(least) * (0.687 - 1.207 / 4) / 8 / log(2))}")
print("kB sent at", THREE, "rounds, at the best widths for each cell: the chain | committees | turns | turns, shaped || at 3.2: schedule, places, received; turns in two rounds at", TWO)
for (name, n), x in found.items():
    q = at(x[11], 3.2)
    tail = f"{q[2]} then {q[3]}: {q[0]:.2f} rounds, {q[1]:.1f} sent, {q[4]:.1f} places ({q[4] * x[10] / exp(x[6]):.1f} for a spent attempt), {q[5]:.1f} received"
    if "grid" in name:
        print(f"{name}, {n} | {line(x[12])} | {line(x[13][8])} || {tail}")
        continue
    t = rival(name, n, 3)
    print(f"{name}, {n} | {line(x[12])} | {line(x[13][8])} | {line(t[1])} | {line(rival('shaped', n, 3)[1]) if name == 'stock' else ''} || {tail}; {line(t[0], TWO)}", flush=True)
print("three of three, all signers together at 3.7 rounds:", ", ".join(f"{3 * at_rounds(hull([q[:2] for q in found[name, 3][12]]), 3.7):.1f}" for name in ("stock", "Gaussian")))
_, lg, nb, hidden, v, B, level, lo, hi, low, c, pts, every, old = found["stock", 5]
cm.STEP, p, q = log(2) / 2**lg, exp(-level), at(pts, 3.2)
print(f"3 of 5, stock, {q[2]} then {q[3]}: cells {0.963 / (p * c):.2f}, kits {q[4] * KITS[lg, nb] / 1000:.2f}, response {(HALF + 0.064) / c:.2f}, the rest {q[1] - (0.963 / p + HALF + 0.064) / c - q[4] * KITS[lg, nb] / 1000:.2f} kB; after the message {q[1] - 0.963 / (p * c) - q[4] * KITS[lg, nb] / 1000:.1f}")
print("  pools of 256 and of 64 kits:", " | ".join(line(three(p, c, nb, pool_bytes(s, *COUNTS[lg, nb]) / s)) for s in (256, 64)), f"| a first pool of 16 kits: {pool_bytes(16, *COUNTS[lg, nb])} bytes")
cm.LOG_QA = 67
print(f"  counting 2^67 attempts: level {level_for(B, 3):.3f}; {line(three(exp(-level_for(B, 3)), c, nb, KITS[lg, nb]))}")
cm.LOG_QA = 70
print("  received by committees at 3.2 rounds:", f"{received(old[5], old[6], short, DOWN, 3.2):.1f}", "; by turns:", f"{received(*turns('stock', 2, 5, 3)[3:], (1.28, 2.133, 0.15), (1.28, 0, 0.43), 3.2):.1f}",
      "; by committees with challenges from the coordinator:", f"{received(old[5], old[6], (*short[:2], short[2] + 0.032), (0.048 + POOL, 1.926, 0.568), 3.2):.1f}")
pool = lambda size: pool_bytes(size, *COUNTS[lg, nb]) / 1000
block, stage = lambda size: 0.960 * size + 0.208, lambda s: stage_bits(s, nb) / 8000
print(f"  a full stock: {pool(1024) + block(64):.0f} kB sent, and the pool serves {1024 / q[4]:.0f} signatures; a first signature on 16 kits, kB and chance: "
      + "; ".join(f"{pool(16) + block(K) + 0.064 + stage(9) + (K > 9) * (1 - p)**9 * stage(7) + 1.664:.1f}, {(1 - (1 - p)**K) * c:.2f} on {K} commitments" for K in (9, 16))
      + f"; committees at 3.2 rounds on a first pool of 16: {2.888 + at_rounds(points(old[5], old[6], short[0] - POOL, *short[1:]), 3.2):.1f}, on pools of 16 throughout: {at_rounds(points(old[5], old[6], short[0] + 0.1553, *short[1:]), 3.2):.1f}")


def between(count, size, kits, runs):
    """Mean kB for a signature if all is lost after 'count' signatures: lists of 16, blocks of 'size' and pools of 'kits'."""
    r, total = np.random.default_rng(5), 0
    for _ in range(runs):
        free = left = 0
        for _ in range(count):
            while True:
                while free < 16:
                    free, total = free + size, total + block(size)
                if left < 16:
                    left, total = kits, total + pool(kits)
                first = r.geometric(p)
                total, left, free = total + 0.064 + stage(9) + (first > 9) * stage(7) + (first <= 16) * 1.664, left - 9 - 7 * (first > 9), free - min(first, 16)
                if first <= 16 and r.random() < c:
                    break
    return total / runs / count


print("  signatures between restarts, kB on the best small stock:", "; ".join(f"{n}: {min(between(n, b, j, 6000 // n) for b in (1, 4, 16) for j in (16, 32, 64, 256)):.1f}" for n in (2, 4, 10, 30, 100)),
      f"| on the full stock at ten: {between(10, 64, 1024, 600):.1f}")

print("\n3. Two pairs. pieces | row | pass of one test, combines, attempts | three rounds | turns | two rounds | turns | schedules")
for name in ("stock", "Gaussian", "shaped"):
    if name != "shaped":
        r = row("STOCK_65" if name == "stock" else "MASKED_65", 2, 2)
        c = r.c if name == "stock" else next(x[2] for x in widths(2, 2, lo=r.hidden, hi=r.hidden + 1))
        t = points(r.M**-2, c, 0.96, 1.6, 0.137), [session(K, r.M**-2, c, 0.96 + 1.6 / r.M, 0, 0.137, 2, 0, K) for K in range(1, r.K + 1)]
        q = at(two_pairs(r.M**-2, c), 3.2)
        print(f"{name} | printed, V {r.V}, K {r.K} | {1 / r.M:.3f}, {c:.3f}, {r.M**2 / c:.2f} | {line(two_pairs(r.M**-2, c))} | {line(t[0])} | {line(answer(1 / r.M, c, 2), TWO)} | {line(t[1], TWO)}"
              f" | {q[2]} then {q[3]}: {q[0]:.2f}, {q[4] * c / r.M**2:.1f} places for a spent attempt, {q[5]:.1f} received")
        print("    with one number of slots for all lists:", " | ".join(f"{w}: {line([x for x in answer(1 / r.M, c, 2) if x[2] == w], TWO)}" for w in range(2, 7)))
        hid, cells = round(sqrt(2 * r.V)), image(r.V, True)      # on a grid nothing is rounded, so the hint reads the two nonces alone
        c = next(x[2] for x in widths(2, 0, lo=hid, hi=hid + 1))
        print(f"    the printed row on a grid: hid {hid}, {16 * coarse(r.V)} points, kept {kept(r.V, coarse(r.V)):.2f}, combines {c:.3f} | {line(two_pairs(r.M**-2, c, cells))} | two rounds {line(answer(1 / r.M, c, 2, cells=cells), TWO)}")
    for grid in (False, True):
        t, both = rival(name, 2, 4), [(two_pairs(own * own, c, cells), answer(own, c, 2, cells=cells)) for own, c, cells in rime(name, 2, grid)[::2]]
        a3, a2 = sum((x[0] for x in both), []), sum((x[1] for x in both), [])
        q, u = at(a3, 3.2), at(a2, 2.25)
        print(f"{name} | widths for bytes{', on a grid' * grid} | | {line(a3)} | {'' if grid else line(t[1])} | {line(a2, TWO)} | {'' if grid else line(t[0], TWO)} | {q[2]} then {q[3]}: {q[0]:.2f}, {q[1]:.1f} sent, {q[5]:.1f} received; {u[2]} slots on {u[3]}: {u[0]:.2f}, {u[1]:.1f}", flush=True)

print("grids for two pairs, by hid: points, bytes for half of an image, kept:", "; ".join(f"{h}: {16 * coarse(v)}, {1000 * image(v, 1):.0f}, {kept(v, coarse(v)):.2f}" for h, v, _ in widths(2, 0, lo=19000, hi=22001, step=1000)))

print("\n4. Options (estimates)")
for name in ("stock", "Gaussian"):
    for grid in (False, True):
        both = [(two_pairs(own * own, c, cells, 1.25), answer(own, c, 2, 1.25, cells)) for own, c, cells in rime(name, 2, grid)[::2]]
        print(f"two pairs, 1.25 kB for a packed part{', on a grid' * grid}, {name}: {line(sum((x[0] for x in both), []))} | two rounds {line(sum((x[1] for x in both), []), TWO)}")
for n in (3, 4, 5):
    w = np.array([[3 if u == i else (0 if u in s else 1) for u in range(n)] for s in combinations(range(n), 3) for i in s])
    nom, tilts = key_check(w, None, 150)
    cost = lambda v, step: min(least_level(lambda x: 2.0**70 * mean_cost(sqrt(2 * nom / (576 * v)), o, nu, x, v, 3, step**2 / 2) > 1640) for nu, o in tilts)
    costs, theirs = ([(cost(v, step), c) for _, v, c in widths(3, 2, lo=19500, hi=21501, step=500)] for step in (log(2) / 16, STEP))
    best = min(((three(exp(-x), c, 7, KITS[4, 7]), x, c) for x, c in costs), key=lambda x: at_rounds(hull([q[:2] for q in x[0]]), 3.2) or 99)
    print(f"no pad, stock, {n}: level {best[1]:.3f}, attempts {exp(best[1]) / best[2]:.2f} | {line(best[0])} | committees with a hidden verdict {line(sum((points(exp(-x), c, short[0] + 0.092, *short[1:]) for x, c in theirs), []))}", flush=True)
for name, on in (("stock", lambda nu: nu * (8.9 + 17 * nu)), ("Gaussian", lambda nu: nu * (8.3 + 27 * nu))):
    size = 49 * (40 + 1536) * 20 / 3 if name == "stock" else 49 * (40 * GAUSS[0] + 1536 * GAUSS[1])
    for n in (3, 4, 5):
        pts = [sum((answer(exp(-on(sqrt((1 + (n - 3) / 9) * size / v))), c, 3, cells=image(v, grid)) for _, v, c in widths(3, 2 * (not grid), lo=19500, hi=22001, step=500)), []) for grid in (0, 1)]
        print(f"three pairs with local tests in two rounds, {name}, {n}: {line(pts[0], TWO)} | turns {line(rival(name, n, 3)[0], TWO)} | on a grid {line(pts[1], TWO)}", flush=True)
cap = importlib.import_module("_pingo").cap


def centred(groups, m, key, rounding, shares=30):
    """(typical length, B, pass, kB for half of an image) on a front of widths with a centred row. With no rounding the images lie on a grid."""
    out = []
    for b, c, first, five, wide in sorted(CE.pads(groups, m, key, lambda x: cap(x, 0.013 / shares), rounding, 1, _fit.MARGIN)):
        v1, v2, v0 = first**2 / groups, five**2 / groups - rounding, wide**2 / groups - rounding
        if c > 0.9 and (not out or c > out[-1][2] + 0.005):
            out.append((sqrt(49 * m * (1280 * key[0]**2 / v1 + 256 * key[1]**2 * (5 / v2 + 1 / v0))), b, c, image(v2, not rounding)))
    return out


for grid in (False, True):
    for name, key in (("stock", (sqrt(20 / 3),) * 2), ("Gaussian", tuple(np.sqrt(GAUSS)))):
        on = (lambda nu: nu * (8.9 + 17 * nu)) if name == "stock" else lambda nu: nu * (8.3 + 27 * nu)
        cell_ = ROUNDING * (not grid)
        for n in (3, 4, 5):
            _, lg, nb, _, _, B, level, *_ = found[name, n]
            rows_ = centred(3, 1 + (n - 3) / 9, key, cell_ * 2 / 3, 3 * comb(n, 3))
            cm.STEP = log(2) / 2**lg
            knots = np.linspace(min(r[1] for r in rows_), max(r[1] for r in rows_), 5)
            levels = [level_for(k, 3) for k in knots]
            mine = sum((three(exp(-np.interp(b, knots, levels)), c, nb, KITS[lg, nb], x) for _, b, c, x in rows_), [])
            old = sum((points(0.99 * exp(-15.87 * b), c, short[0] - 0.960 + x, *short[1:]) for _, b, c, x in rows_), [])
            t = sum((points(exp(-2 * on(1.03 * nu)), c, x * 4 / 3, 2.133, 0.15) for nu, _, c, x in centred(2, 1 + (n - 2) / 4, key, cell_)), [])
            local = sum((answer(exp(-on(1.03 * nu)), c, 3, cells=x) for nu, _, c, x in rows_[::3]), [])
            print(f"a centred row on all sides{', on a grid' * grid}, {name}, {n}: chain {line(mine)} | committees {line(old)} | turns {line(t)} | three pairs in two rounds {line(local, TWO)}", flush=True)
        rows_ = [(exp(-on(1.03 * nu)), c, x) for nu, _, c, x in centred(2, 1, key, cell_)][::2]
        t2 = [session(K, o * o, c, x + 1.6 * o, 0, 0.137, 2, 0, K) for o, c, x in rows_ for K in range(1, 20)]
        print(f"  two pairs, {name}: {line(sum((two_pairs(o * o, c, x) for o, c, x in rows_), []))} | turns {line(sum((points(o * o, c, x, 1.6, 0.137) for o, c, x in rows_), []))} | two rounds "
              f"{line(sum((answer(o, c, 2, cells=x) for o, c, x in rows_), []), TWO)} | turns {line(t2, TWO)}", flush=True)
cm.STEP = STEP
for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
    for g in (2, 3, 4):
        top, up = bound(dist, 0, g, 8000, part=2)[0], (1.92 / g + (143 + 9 * g) / 8000 + 0.008, 3.2 / g + 0.032 * (g * g - 1), 0.112 + 0.080 * (g * g - 1))
        x = joint(top, g, g, up, 1024)
        test = line(sum((points(x[5] * exp(x[3] - y[3]), y[4], *up) for y in list(rows(top, g, g))[:19:2]), x[7]))
        if g == 2:
            print(f"the joint test of committees on two disjoint groups, {name}: {test}")
            continue
        ln_m, v0 = printed(name, g, g)
        rows_ = [(exp(-g * ln_m * sqrt(v0 / v)), c) for _, v, c in list(widths(g, g))[::2]]
        place = 0.032 * (g - 1) * (1 + 1 / g) + 1 / 8000      # a key toward each other group, a share of the locks, and the flag
        mine = sum((stages(p, c, 1.92 / g + (0.032 + 0.080 * g) / BLOCK, lambda s: place * s, 0.064 * g, 3.2 / g, wide=65) for p, c in rows_), [])
        print(f"{g} disjoint groups of {g}, {name}: {line(mine)} | turns {line(sum((points(p, c, 1.92 / g, 3.2 / g, 0.177 / g + 0.048 * (g - 1)) for p, c in rows_), []))} | the joint test of committees {test}", flush=True)
sys.exit(bool(failed))
