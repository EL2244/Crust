"""Lives and bytes of the signers that skip the test, on the ladder of changed verifiers (ideas/walls/more-room.md).

Run:  python3 more_room_capped.py              prints the tables and checks the model against each design's printed figures
      python3 more_room_capped.py --controls   raises rooms and budgets by a tenth, adds 8 bits for range keys and divides the second width by 1.1^8 for Whiteout's bytes; each check on printed figures must fail

Nilas, Flurry and range keys follow short-keys/_rows.py, Whiteout whiteout/_classes.py,
the bound on leaks bounds/leak.py and the room for two rounds published/room.py. Formats with no limit on hints do not
steer. Under 55 hints each design keeps the whole gap that its steering was measured to pass.
"""
import ast
import sys
from math import exp, log, log2, sqrt

import numpy as np

import _capped as m
from _capped import CALC, S1, TAU, life, on_curve, rows
from _room import F0, F1, F2, LADDER, Q

CONTROLS = "--controls" in sys.argv
OFF = 1.1 if CONTROLS else 1.0
m.WHOLE_GAP, m.CHEATED_GAP = sqrt((11800 * OFF) ** 2 + m.LOW13), m.CHEATED_GAP * OFF
m.second_passes.__defaults__ = (None, m.WHOLE_GAP, 0.99)
NAMES = dict(zip(LADDER, ("0", "1", "2a", "2", "3a", "3", "4", "5")))
failed, count = [], 0


def check(name, got, printed, slack, controlled=True):
    global count
    holds = all(abs(a / b - 1) <= slack for a, b in zip(got, printed))
    print(("ok   " if holds else "FAIL ") + name + ": " + ", ".join(f"{x:,.4g}" for x in got))
    if controlled or not CONTROLS:
        count += 1
        failed.extend([] if holds else [name])


def holds(name, ok):
    check(name, [1.0 if ok else 0.0], [1.0], 0, controlled=False)


def functions(path, names, **given):
    """The named functions and constants of another script, without running it."""
    tree = ast.parse((CALC / path).read_text())
    named = lambda n: [t.id for x in getattr(n, "targets", []) for t in (x.elts if isinstance(x, ast.Tuple) else [x]) if isinstance(t, ast.Name)]
    keep = [n for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom)) or getattr(n, "name", None) in names or set(named(n)) & set(names)]
    exec(compile(ast.Module(keep, []), path, "exec"), given)
    return given


short = lambda x: f"{float(f'{x:.3g}'):,.0f}"
line = lambda name, xs: print(f"  {name:44s}" + "".join(f"{x:>15s}" for x in xs))

# ---- 1. Nilas ----
print("1. Nilas: signatures per key at no more than current bytes | kB sent per signature at current life")
TODAY = {3: (4720, 4470), 17: (5104, 2230), 67: (5136, 494)}
HARD, found = (25.9, 7.2), {}
check("current rows at T = 17 and 67 (2,230 and 494 signatures)", [m.nilas(F0, t, b, z, only=[(26.0, 7.5)])["life"] for t, b, z in ((17, 11, 18), (67, 12, 17))], (2230, 494), 0.05)
check("the fit of lives (4,470, 2,230, 1,060, 494, 235)", [life(rows.nilas(t)["B"] * OFF) for t in (3, 17, 33, 67, 128)], (4470, 2230, 1060, 494, 235), 0.01)
line("step", NAMES.values())
for t in TODAY:
    for name, hard, test in (("both theorems, current test", HARD, "built"), ("both theorems, a norm for each polynomial", HARD, "poly"),
                             ("both theorems, bounds on ranks", HARD, "ranks"), ("first theorem, bounds on ranks", None, "ranks"),
                             ("first theorem, nobody named", None, None)):
        if t != 17 and test == "ranks":
            continue
        for f in LADDER:
            rs = [r for b in range(5, 14) for z in range(14, 22) for r in [m.nilas(f, t, b, z, hard, test)] if r]
            found[t, name, f] = (max((r for r in rs if r["sent"] <= TODAY[t][0]), key=lambda r: (r["life"], -r["sent"])),
                                 min((r for r in rs if r["life"] >= 0.97 * TODAY[t][1]), key=lambda r: r["mean"]))
        line(f"T = {t}, {name}", [short(found[t, name, f][0]["life"]) for f in LADDER])
        line("", [f"{found[t, name, f][1]['mean'] / 1000:.2f}" for f in LADDER])
POLY, NONE = "both theorems, a norm for each polynomial", "first theorem, nobody named"
print("  rows at T = 17 with a norm for each polynomial: step, bits of w and z, deviations of y and y', posterior, draws, factor, log2 mass of w1")
for f in LADDER:
    for r in found[17, POLY, f]:
        w = [rows.weights(y) for y in r["y"]]
        mass = 768 * log2((2 * int(f.alpha + Q / 2 ** r["bits"] + 1) + 1) / Q)
        print(f"    {NAMES[f]:3s}{r['bits']:3d}{r['bz']:3d}{r['y'][0]:8.0f}{r['y'][1]:8.0f}{r['post'][0]:7.2f}{r['post'][1]:6.2f}", len(w[0]), len(w[1]), f"{exp(rows.log_k(*r['post'])):.4f} {mass:.0f}")
every = [r for pair in found.values() for r in pair]
holds("each row has a sampler of at most six draws, a factor under 1.004 and a cap under 2^21",
      all(len(rows.weights(y)) <= 6 for r in every for y in r["y"]) and all(rows.log_k(*r["post"]) < log(1.004) and r["B"] / TAU < 2 ** 21 for r in every))
uniform = lambda g: sqrt(g * (g + 1) / 3)
print("  room for one target in many keys, on z and on the gap:", ", ".join(f"{NAMES[f]}: {(724481 - f.bz) // TAU} and {(724481 - f.bu - f.low) // TAU}" for f in LADDER),
      f"; bits of t1 {1536 * 10:,} or {1536 * 13:,}, of a shift to 4,089 {1280 * log2(8179):,.0f}")
print("  block sizes of short shifts: (3,280, 4)", m.block(uniform(3280), uniform(4)), "; (4, 20)", m.block(uniform(4), uniform(20)), "; (40, 20)", m.block(uniform(40), uniform(20)))
print("  block sizes by the primal estimate: stock key", m.block(2.58, 2.58), "; second theorem built", m.block(*HARD), "; at posteriors 7.7 and 7.6", m.block(7.45, 7.3))


def sessions(f, t, r, cheat, rotate=True, n=3000):
    """The share of simulated sessions that fail, with real challenges and keys, and with T - 1 cheaters on their best play."""
    rng, (y1, y2), (s1, s2), step, bad = np.random.default_rng(t), r["y"], r["s"], Q / 2 ** r["bits"], 0
    low, var = m.low_parts(f, r["bits"]), r["y"][1] ** 2 + (Q / 2 ** r["bits"]) ** 2 / 12 + TAU * r["s"][1] ** 2
    _, h1, n1 = m.spoil_first(f, t, y1, s1, "poly")
    _, h2, n2, polys = m.spoil_second(f, t, y2, s2, r["bits"], "poly")
    for _ in range(n // 100):
        c, honest = m.ring.values(m.ring.challenges(rng, 100))[:, None], 1 if cheat else t
        times = lambda key: m.ring.coefficients(c * m.ring.values(key)[None])
        z = times(rng.normal(0, s1 * sqrt(t), (5, 256))) + rng.normal(0, y1 * sqrt(honest), (100, 5, 256))
        gap = times(rng.normal(0, s2 * sqrt(t), (6, 256)) - rng.integers(1 - 2 ** (f.d - 1), 2 ** (f.d - 1) + 1, (6, 256)))
        gap += rng.normal(0, y2 * sqrt(honest), gap.shape) + sum(rng.uniform(-step / 2, step / 2, gap.shape) for _ in range(honest))
        for _ in range(t - honest):
            a, off = np.zeros((5, 256)), rng.uniform(-step / 2, step / 2, (6, 256))
            a[:, :n1] = h1 * sqrt(y1 ** 2 + TAU * s1 ** 2)
            b = off.copy()
            b[:polys, :n2] = np.floor((h2 * sqrt(var) - off[:polys, :n2]) / step) * step + off[:polys, :n2]
            places = rng.permutation(256) if rotate else np.arange(256)
            spin = (m.ring.ROOTS[None] ** (rng.integers(0, 512, (100, 1)) * rotate))[:, None]
            z += m.ring.coefficients(spin * m.ring.values(a[:, places])[None])
            gap += m.ring.coefficients(spin * m.ring.values(b[:, places])[None])
        bad += ((np.abs(z).max((1, 2)) > f.bz) | (np.abs(gap - rng.choice(low, gap.shape)).max((1, 2)) >= f.bu)).sum()
    return bad / n


for f in (F1, F2):
    named, free = found[17, POLY, f][0], found[17, NONE, f][0]
    sim = [sessions(f, 17, named, True), sessions(f, 17, named, True, rotate=False, n=200), sessions(f, 17, free, False), sessions(f, 17, free, True, n=500)]
    print(f"  step {NAMES[f]}, T = 17, simulated: cheaters spoil {sim[0]:.3f} (bound 0.044), {sim[1]:.2f} with no rotation; on the longest row honest "
          f"sessions fail {sim[2]:.4f} (model {1 - free['passes']:.4f}) and cheaters spoil {sim[3]:.2f}")
    holds("the bound covers the play, which needs the rotation, the model meets the honest rate, and the longest row names nobody",
          sim[0] <= 0.044 and sim[1] == 1 and abs(sim[2] - 1 + free["passes"]) < 0.005 and sim[3] > 0.5)

# ---- 2. Flurry ----
print("\n2. Flurry: sessions per key when all makers sign; when exactly T sign | kB sent at current life")
FLURRY_GAP = sqrt((12800 * OFF) ** 2 + m.LOW13)


def flurry(f, n, bits, hard=(25.2, 5.6)):
    s = (S1, rows.width([1, 3 if f.omega else 7]))
    y1 = sqrt(110000 ** 2 / n - TAU * S1 ** 2) if f.omega else m.widest(lambda y: f.short(sqrt(n * (y * y + TAU * S1 ** 2))) >= 0.99)
    y2 = m.widest(lambda y: m.second_passes(f, n, y, s[1], bits, whole=FLURRY_GAP, steered=0.982) >= (0.98 if f.omega else 0.99))
    b, a = m.budget((y1, y2), s, m.posteriors(1.61, hard))
    y = [rows.needed(s[j], a[j], max(b, 1)) for j in (0, 1)]
    passes = f.short(sqrt(n * (y[0] ** 2 + TAU * S1 ** 2))) * m.second_passes(f, n, 0.9999 * y[1], s[1], bits, whole=FLURRY_GAP, steered=0.982)
    return dict(B=b, post=a, y=y, bits=bits, sent=3792 + 192 * bits, mean=(3792 + 192 * bits) / max(passes, 1e-9))


check("current budgets at 25 and 100 makers (164,900 and 39,300)", [flurry(F0, 25, 12)["B"], flurry(F0, 100, 13)["B"]], (164900, 39300), 0.05)
check("current lives at 17 of 25 (29,800 and 314)", [life(164900 * OFF * 9, 640), life(164900 * OFF / 9, 640)], (29800, 314), 0.01)
line("step", NAMES.values())
flurries = {}
for t, n in ((3, 5), (7, 10), (17, 25), (67, 100)):
    now, h = rows.flurry(n), n - t + 1
    for hard in ((25.2, 5.6), None) if n == 25 else ((25.2, 5.6),):
        for f in LADDER:
            rs = [flurry(f, n, b, hard) for b in range(4, 14)]
            flurries[n, hard, f] = (max((r for r in rs if r["sent"] <= now["sent"]), key=lambda r: r["B"]),
                                    min((r for r in rs if r["B"] >= 0.97 * now["B"][6]), key=lambda r: r["mean"]))
        got = [flurries[n, hard, f] for f in LADDER]
        line(f"{t} of {n}, " + ("both theorems" if hard else "first theorem"), [short(life(r[0]["B"] * h, 640)) for r in got])
        line("", [short(life(r[0]["B"] / h, 640)) for r in got])
        line("", [f"{r[1]['mean'] / 1000:.2f} ({r[1]['bits']})" for r in got])
r = flurries[25, (25.2, 5.6), F2][0]
print(f"  row at step 2, 25 makers: {r['bits']} bits, deviations {r['y'][0]:.0f} and {r['y'][1]:.0f}, posterior {r['post'][0]:.2f} and {r['post'][1]:.2f}")
smooth = {NAMES[f]: max(m.theta.dual_sum(*r["y"]) for r in flurries[100, (25.2, 5.6), f]) for f in (F1, F2)}
print("  log2 of the dual theta sum at 100 makers, the worse of both rows (built -1307):", {k: round(v) for k, v in smooth.items()})
holds("the rows at 100 makers smooth as the row at 128 does built (-765)", max(smooth.values()) < -765)

# ---- 3. Range keys ----
print("\n3. Range keys: kB per attempt at 25 and 100 parties, for 1,024 and for 8,192 nonces per key, as far as the budget goes")
rk = functions("short-keys/range_keys.py", ("Q", "B_BITS", "BUDGET", "XI_Y", "packed", "shape", "upload"))
total = lambda n: (lambda whole, online, nonces: ((whole / nonces + online) / 1000, nonces))(*rk["upload"](n))
rk["B_BITS"][9] += CONTROLS * 8
rk["BUDGET"][67] = int(rk["BUDGET"][67] * OFF)
check("current 29.0 and 130.4 kB", [total(25)[0], total(100)[0]], (29.0, 130.4), 0.002)
for want in (1024, 8192):
    out = []
    for f in LADDER:
        cells = []
        for n, t, row in ((25, 9, 9), (100, 34, 67)):
            best = None
            for b in range(5, 14):
                r = m.nilas(f, t, b, 22, HARD, "poly")
                if r:
                    rk["B_BITS"][row], rk["BUDGET"][row], rk["shape"].__defaults__ = b, int(r["B"]), (want,)
                    best = min(best or total(n), total(n))
            cells.append(f"{best[0]:.0f}")
        out.append("; ".join(cells))
    line(f"up to {want:,} nonces", out)

# ---- 4. Whiteout ----
print("\n4. Whiteout: widths at a pass rate of 0.98, budget on rung 3 and on rung 2, signatures per key and kB sent")
leak = functions("bounds/leak.py", ("CONTROLS", "Q", "TAU", "STEP", "GRID", "hints_pass", "below", "half"))
leak.update(G2=261888, OMEGA=55, TAU=49)
steered = [(w, leak["hints_pass"](w, 2 ** 13)) for w in (22500, 23500, 24500, 25500, 26500, 27500)]


def widths(f, level):
    """Pairs of total widths that pass with this chance."""
    if f is F0:
        return [(117000 * OFF, 22000 * OFF)] if level > 0.95 else [(124000 * OFF, 24500 * OFF)]
    out = []
    for share in np.linspace(0.1, 0.9, 9):
        second = level ** (1 - share)
        whole = np.interp(-second, [-p for _, p in steered], [w for w, _ in steered])
        out.append((f.width(level ** share, 1), sqrt(whole ** 2 - f.low_var) if f.omega else f.width(second, 2)))
    return out


LEVEL = [on_curve(r) for r in np.geomspace(1.1, 5, 200)]


def whiteout(f, rung, level=0.98):
    pairs, prior = (LEVEL, (64, 8 if f.omega else 64)) if rung == 3 else (m.posteriors(1.563, None), (64, 64))
    return max((*m.budget(w, prior, pairs), w) for w in widths(f, level))


def spent(b, w, t, n, signers, cap=16, prior=(64, 8)):
    """Signatures per key and bytes sent per session, by the allowance, classes and weights of specs/whiteout.md."""
    dropped = max(x for x in range(cap + 1) if 100 * signers * (4 ** x // 12) <= 2 * w[1] ** 2)
    hide = ((w[0] ** 2 - TAU * prior[0] ** 2) / signers, (w[1] ** 2 - TAU * prior[1] ** 2) / signers - 4 ** dropped / 12)
    weight = max(w[j] ** 2 / (hide[j] - 9) for j in (0, 1)) / (signers - t + 1) ** 2
    return life((b - 9 * 392 * n * 1.5) / (n - t + 1) / weight, 392), 48 + 3680 + 192 * (23 - dropped)


check("current budgets 4.9, 5.9 and 0.27 million", [whiteout(F0, 3)[0] / TAU, whiteout(F0, 3, 0.9)[0] / TAU, whiteout(F0, 2)[0] / TAU], (4.9e6, 5.9e6, 2.7e5), 0.04)
cells = ((3, 5), (17, 25), (67, 100))
check("current 530,000, 31,000 and 1,900 for one set, 2.8, 1.7 and 1.6 million for all", [spent(4.9e6 * TAU * OFF, (117000, 22000), t, n, s, 12)[0] for s_ in (0, 1)
      for t, n in cells for s in [(t, n)[s_]]], (530000, 31000, 1900, 2.8e6, 1.7e6, 1.6e6), 0.07)
check("current 5.9, 6.1 and 6.3 kB", [spent(2e8, (117000, 22000 / OFF ** 8), t, n, t, 12)[1] / 980 for t, n in cells], (5.9, 6.1, 6.3), 0.02)
line("step", NAMES.values())
three, two = [whiteout(f, 3) for f in LADDER], [whiteout(f, 2) for f in LADDER]
line("widths / 1,000", [f"{w[0] / 1e3:.0f}; {w[1] / 1e3:.0f}" for _, _, w in three])
line("hidden widths on rung 3", [f"{a[0]:.1f}; {a[1]:.1f}" for _, a, _ in three])
line("budget on rung 3, millions", [f"{b / TAU / 1e6:.1f}" for b, _, _ in three])
line("budget on rung 2, millions", [f"{b / TAU / 1e6:.2f}" for b, _, _ in two])
line("budget on rung 3 at a pass rate of 0.9", [f"{whiteout(f, 3, 0.9)[0] / TAU / 1e6:.1f}" for f in LADDER])
for t, n in cells:
    line(f"{t} of {n}, one set, rung 3", [short(spent(b, w, t, n, t, prior=(64, 64))[0]) for b, _, w in three])
    line(f"{t} of {n}, one set, rung 2", [short(spent(b, w, t, n, t, prior=(64, 64))[0]) for b, _, w in two])
    line(f"{t} of {n}, kB sent", [f"{spent(b, w, t, n, t)[1] / 980:.1f}" for b, _, w in three])

smooth = lambda w, n: m.theta.dual_sum(w[0] / sqrt(2 * n), w[1] / sqrt(2 * n))
print(f"  log2 of the dual theta sum at a party's width over sqrt(2): built at 132 parties {smooth((117000, 22000), 132):.0f},"
      f" step 1 at 400 {smooth(three[1][2], 400):.0f}, step 2 at 700 {smooth(three[3][2], 700):.0f}")

# ---- 5. The bound on leaks, and 6. the room for two rounds ----
print("\n5. Attempts until a key that shows each response is as cheap as a fresh one (heuristic), and until rounding reads it (proved), log2")
RAW = [on_curve(r, lifted=False) for r in np.geomspace(1.0, 7.9, 2000)]


def estimate(w):
    r1, r2 = min(RAW, key=lambda p: abs(log(p[0] / p[1] * w[1] / w[0])))
    return log2(4 / 3 * w[0] * w[1] / (TAU * r1 * r2))


reference = [(124000 * OFF, 24500 * OFF) if f is F0 else (f.width(0.97, 1), widths(f, 0.9)[4][1] if f.omega else f.width(0.97, 2)) for f in LADDER]
rounded = lambda w: min(leak["half"](1280, w[0] ** 2, 4, 2 ** 21), leak["half"](1536, w[1] ** 2, 4, 2 ** 18 if w[1] < 40000 else 2 ** 21))
check("current 2^23.1 and 2^29.7", [estimate(reference[0]), rounded(reference[0])], (23.1, 29.7), 0.003)
line("widths / 1,000", [f"{w[0] / 1e3:.0f}; {w[1] / 1e3:.1f}" for w in reference])
line("as cheap as a fresh key", [f"{estimate(w):.1f}" for w in reference])
line("the same, 16 insiders of 17", [f"{estimate(w) - log2(17):.1f}" for w in reference])
line("read by rounding", [f"{rounded(w):.1f}" for w in reference])
print(f"  a key for 2^64 signatures would need widths 2^{(64 - estimate(reference[-1])) / 2:.1f} times those of step 5")

print("\n6. The noise of two-round rules over the room for z at a pass rate of 0.99 (Zhu and Tessaro, 727,266; Ringtail, 2^20.33)")
check("current 6.2 and 11.2", [727266 / (F0.width(0.99, 1) * OFF), 2 ** 20.33 / (F0.width(0.99, 1) * OFF)], (6.2, 11.2), 0.01)
line("over the room for z", [f"{727266 / f.width(0.99, 1):.1f}; {2 ** 20.33 / f.width(0.99, 1):.1f}" for f in LADDER])
line("Zhu and Tessaro's, over the second room", [f"{727266 / f.width(0.99, 2):.1f}" for f in LADDER])

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
