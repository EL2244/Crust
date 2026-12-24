"""Rows, costs and levels of proofs/pingo-87.md.

Run: python3 nearer_costs.py              (about two minutes; --rows also writes _nearer_rows.json)
     python3 nearer_costs.py --controls   lengthens every shift by a tenth and prices sessions by a flat factor; each check of section 1 must then fail
"""
import json

from _few import long_points, points
from _ramp_rows import ATTEMPTS
from _shared_keys import COVERS as LISTED, permutation
from _nearer import *

STRETCH, failed, found = (1.21 if "--controls" in sys.argv else 1.0), [], {}
U = {44: (sqrt(2),) * 2, 65: STOCK, 87: (sqrt(2),) * 2}
LOW3, LOW5, FULL, EVEN, NARROW = (2.7, 2.03), (3.0, 2.55), (3.6, 3.1), (3.5, 0.9), (1.0, 0.663)


def seeds(name, t, n, f, a, key, var=None, rests=None, load=None, checks=1.0, windows=None, **more):
    sched = lambda top, passes, m, b: seeds_schedules(name, t, f, a, top, passes, m, b, load, checks, windows)
    return fit_any(name, a, f, rests or n * comb(n - 1, a - 1), (var or ramp_var(a, n, f)) * STRETCH, key, sched, **more)


def dealt(name, t, f, a, load, checks, group, var, rests, key):
    d = Wd.Design(t, f, a, load, checks, a=group, kappas=1, gates=a < t)
    return fit_any(name, a, f, rests, var * STRETCH, key, dealt_schedules(name, d), over=Wd.dealt_margin, slack=1.004, precise=False, cells=(10, 11, 12))


def five_rounds(p, c, per, call, fixed):
    """kB sent at five rounds in the sessions of _few.py, at any pass rate."""
    return at_rounds(Wd.hull(long_points(p, c, per, call, fixed)), 5) if STRETCH == 1 else 1.15 * per / (p * c)


def local(name, n, f, var, rests, key):
    """(attempts, kB sent at five rounds) of n local tests on matched tables, in the model of _wider_check.py."""
    ps, slope, best = SETS[name], 1.04 * np.interp(n - f, *Wd.SLOPE), None
    for b in (10, 11, 12):
        for second in GRIDS[name][1]:
            for first in GRIDS[name][0]:
                got = pad_in(name, n, rests, var * STRETCH, key, first, second, b, 1.0)
                if got and got[1] > 0.3 and (best is None or b * exp(n * slope * got[0]) / got[1] < best[0]):
                    best = (b * exp(n * slope * got[0]) / got[1], exp(-n * slope * got[0]), got[1], ps.n2 * b / 8000)
    _, p, c, size = best
    return 1 / (p * c), five_rounds(p, c, size, ps.n1 * 23 / 8000, 0.18)


print("1. The model beside printed figures")
for what, got, printed, within in (
        ("Pingo, 17 of 25, kB", at_rounds(seeds(65, 17, 25, 8, 17, GAUSS, at=(117500, 21750, 10))["points"], 5), 35.7, 0.01),
        ("Pingo, affine plane, kB", at_rounds(seeds(65, 5, 9, 2, 3, STOCK, 7 / 3, 9 * 28, 0.6, at=(110000, 21750, 10))["points"], 5), 17.9, 0.01),
        ("nine stock pairs, kB", at_rounds(seeds(65, 17, 18, 8, 9, STOCK, 1.0, 9, 0.5, 17 / 18, 1)["points"], 5), 73.6, 0.04),
        ("dealt Pingo, 13 of 25, kB", at_rounds(dealt(65, 25, 12, 25, 1, 1, 4, 1.01 / 13, 25, GAUSS)["points"], 5), 56.7, 0.03),
        ("Rime on a ramp, 17 of 25, attempts", local(65, 17, 8, ramp_var(17, 25, 8) / 1.01, 25 * comb(24, 16), Wd.NARROW)[0], ATTEMPTS[17], 0.15),
        ("the same on 87, narrow key (ideas/walls/more-room.md)", local(87, 17, 8, ramp_var(17, 25, 8) / 1.01, 25 * comb(24, 16), NARROW)[0], 8.4, 0.10),
        ("Glaze on 87, 17 of 25: the format passes at 120,000 and 22,750", pad_in(87, 17, 10, 1, NARROW, 120000 / STRETCH, 22750 / STRETCH, 11)[1], 0.783, 0.02),
        ("the lift on 65 at 4 (proofs/sums.md, Table 2), bits", lift([(13, 1280), (4 / STRETCH**0.5, 1536)], 9, 192)[0], 25.2, 0.01)):
    ok = abs(got / printed - 1) <= within
    print("ok  " if ok else "FAIL", what, round(float(got), 3), "printed", printed, flush=True)
    failed += [] if ok else [what]
# If each passing attempt signs, five rounds need sessions that fail half the time: ln 2 / p attempts, twice.
for what, got, known in (("sessions of local tests at 250 attempts, kB beside points()", five_rounds(0.005, 0.8, 2.816, 5.152, 0.18), at_rounds(Wd.hull(points(0.005, 0.8, 2.816, 5.152, 0.18)), 5)),
                         ("the same at 100,000 attempts, times their mean count beside 2 ln 2", five_rounds(1e-5, 1, 1e-5, 0, 0), 2 * log(2))):
    ok = abs(got / known - 1) <= 0.002
    print("ok  " if ok else "FAIL", what, round(got, 3), "expected", round(known, 3), flush=True)
    failed += [] if ok else [what]
if STRETCH > 1:
    print(len(failed), "of 10 checks fail")
    sys.exit(len(failed) != 10)


def own_cover(name, n, a):
    """The variance of the longest rest on a covering, in either part, under the permutations of proofs/pingo-keys.md in this format."""
    n1, places = SETS[name].n1, SETS[name].n1 + SETS[name].n2
    lack = np.array([[sum(1 << p[x] for x in range(n) if u >> x & 1) for u in LISTED[n]] for p in (permutation(n, a, k) for k in range(places))])
    rests = (((lack >> i & 1 == 0) / np.bitwise_count(sum(1 << j for j in x) & ~lack)**2).sum(axis=1) for x in combinations(range(n), a) for i in x)
    return max(max(w[:n1].mean(), w[n1:].mean()) for w in rests)


def row(label, r, t=None, f=None):
    show(label, r)
    if t:  # the conditions that the proof asks of a row
        a, b, top, n = r["active"], r["b"], r["top"], r["n"]
        far = max(max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in totals(a, r["cheats"], b, margin(b))), 2.0**-900)
        v0, v1 = ceil(top / STEP), ceil((top + WINDOW) / STEP)
        word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
        wide = variances(a, r["first"], r["second"], r["bits"])
        assert r["z"] + a * 2.0**72 * CUT <= 0.28 and far < 2.0**-215 and min(word - v1 + 1, v0 + 8192 - word - 255) * STEP > 7.3 and word < 8192 and n <= 21
        assert n * log(2) + 7.3 < (8192 + v0) * STEP and 0.02 < b < 0.17 and wide[0] < 6.2**2 * wide[1] and min(wide[0] / 64, wide[1] / 2) > 941**2
        r["far"] = log2(far)
        found[label] = [t, f, a, b, top, n, r["first"], r["second"], r["bits"], round(r["z"], 3), round(log2(far))]
    return r


print("\nRow | deviations | bits of a cell | B | level | chain | format passes | attempts || kB sent at 4.5; 5; 6; 8 rounds | at 5: received, with f readers, after the message, attempts used | centred row")
print("2. ML-DSA-87, stock pieces")
cover = lambda n, a, f: max((w[1280:]**2).sum() / 1536 for w in on_cover(n, a, f))  # the value in the model for ML-DSA-65, tested below
for label, t, n, f, a, var, rests, load, checks, sets in (
        ("four sets, 5 of 5", 5, 5, 2, 3, 5 / 4, 30, 2 / 3, 1, 6), ("Fano plane, 5 of 7", 5, 7, 2, 3, 29 / 18, 105, 0.6, 1, 6), ("affine plane, 5 of 9", 5, 9, 2, 3, 7 / 3, 252, 0.6, 1, 6),
        ("covering, 7 of 10", 7, 10, 3, 7, cover(10, 7, 3), None, None, 1, None), ("covering, 9 of 13", 9, 13, 4, 9, cover(13, 9, 4), None, None, 1, None),
        ("pairs and a triangle, 9", 9, 9, 4, 5, 1.25, 9, 2 / 3, 1, 6), ("pairs and a triangle, 13", 13, 13, 6, 7, 1.25, 11, 2 / 3, 1, 6), ("pairs and a triangle, 17", 17, 17, 8, 9, 1.25, 13, 2 / 3, 1, 6),
        ("nine pairs", 17, 18, 8, 9, 1.0, 9, 1 / 2, 17 / 18, 1), ("nine teams of 25", 17, 25, 8, 9, 1.0, 9, 1 / 2, 3 / 4, 1), ("nine triples", 17, 27, 8, 9, 1.0, 9, 1 / 3, 17 / 27, 1)):
    row(label, seeds(87, t, n, f, a, U[87], var, rests, load, checks, sets), t, f)
    if n > 9 and rests:
        show("   on ML-DSA-65", seeds(65, t, n, f, a, STOCK, var, rests, load, checks, sets))
meet = sum((-1)**(i + j) * comb(7, i) * comb(2, j) * comb(25 - 3 * i - 2 * j, 17) for i in range(3) for j in range(3) if 25 - 3 * i - 2 * j >= 17) / comb(25, 17)
show("   nine teams, a signer that is active in each block", seeds(87, 17, 25, 8, 9, U[87], 1.0, 9, 1, 1, 1, at=tuple(found["nine teams of 25"][6:9])))
show("   the same on ML-DSA-65", seeds(65, 17, 25, 8, 9, STOCK, 1.0, 9, 1, 1, 1))
print(f"   a share {meet:.2f} of all sets of 17 meets each of seven triples and two pairs")
priced, own, own44 = (cover(10, 7, 3), cover(13, 9, 4)), (own_cover(87, 10, 7), own_cover(87, 13, 9)), own_cover(44, 13, 9)
print("   variance of the longest rest on the two coverings, as priced: %.4f, %.4f; on their own permutations: %.4f, %.4f; control, the second on ML-DSA-44: %.4f" % (*priced, *own, own44))
assert all(x <= y < 1.01 * x for x, y in zip(own, priced)) and not own44 <= priced[1]
print("3. ML-DSA-87, a ramp")
for what, key in (("lift 61", LOW3), ("lift 10", LOW5), ("lift 1", FULL), ("rebalanced", EVEN), ("narrow", NARROW)):
    for t, n, f, a in ((7, 10, 3, 4), (7, 10, 3, 7), (9, 13, 4, 7), (9, 13, 4, 9), (13, 19, 6, 13), (17, 25, 8, 17)):
        if t > 9 or (a < t if key[1] < 1 else a == t == 9):
            row(f"{what}, {t} of {n}, {a} active", seeds(87, t, n, f, a, key), t, f)
    print(f"   local tests, attempts and kB at 13 of 19 and 17 of 25:", "; ".join("%.0f, %.0f" % local(87, t, f, ramp_var(t, n, f) / 1.01, n * comb(n - 1, t - 1), key) for t, n, f in ((13, 19, 6), (17, 25, 8))))
print("   the narrow key at w times its variance, 17 of 25 (proofs/pingo-key-moves.md): w, level, kB sent:", "; ".join(
    f"{w}, {r['top']:.2f}, {at_rounds(r['points'], 5):.0f}" for w in (2, 4, 8, 12) for r in [seeds(87, 17, 25, 8, 17, (w**0.5, 0.663 * w**0.5), precise=False)]))
show("   widths (2.0, 0.5), 17 of 25", seeds(87, 17, 25, 8, 17, (2.0, 0.5)))
print("4. The lift on ML-DSA-65 and ML-DSA-44, and stock pieces on ML-DSA-44 (estimated)")
for name, key in ((65, (6.5, 5.6)), (65, (5.4, 4.5)), (44, (3.1, 3.1)), (44, (2.9, 2.8)), (44, (2.0, 1.1))):
    lost = lift([(key[0], SETS[name].n1), (key[1], SETS[name].n2)], 2 * SETS[name].eta + 1, {65: 185.8, 44: 130}[name])[0]
    for t, n, f in ((13, 19, 6), (17, 25, 8)):
        show(f"{name}, widths {key}, {lost:.1f} bits, {t} of {n}", seeds(name, t, n, f, t, key))
show("44, covering, 9 of 13", seeds(44, 9, 13, 4, 9, U[44], own44))
show("44, nine teams of 25", seeds(44, 17, 25, 8, 9, U[44], 1.0, 9, 1 / 2, 3 / 4, 1))
print("   data of the figure, 17 of 25: second width, bits lost, kB sent at five and eight rounds:", "; ".join(
    f"{a}, {lift([(a + 0.55, 1792), (a, 2048)], 5, 249)[0]:.1f}, " + ", ".join(f"{at_rounds(r, k):.0f}" for k in (5, 8)) for a in (2.03, 2.15, 2.3, 2.55, 2.8, 3.1) for r in [seeds(87, 17, 25, 8, 17, (a + 0.55, a), precise=False)["points"]]))
print("5. Dealt masks on ML-DSA-87 (the model of wider_check_costs.py)")
for what, key in (("narrow", NARROW), ("rebalanced", EVEN), ("lift 61", LOW3)):
    for label, *x in (("any 17 of 25", 17, 8, 17, 1, 1, 4, ramp_var(17, 25, 8), 25 * comb(24, 16)), ("all 25, f = 12", 25, 12, 25, 1, 1, 4, 1.01 / 13, 25), ("all 33, f = 16", 33, 16, 33, 1, 1, 4, 1.01 / 17, 33),
                      ("25 pairs, f = 16", 33, 16, 25, 0.5, 0.66, 3, 1.01 / 9, 25), ("all 67, f = 33", 67, 33, 67, 1, 1, 3, 1.01 / 34, 67), ("50 pairs, f = 33", 67, 33, 50, 0.5, 0.67, 3, 1.01 / 17, 50)):
        if key[1] < 1 or x[0] < 40:
            show(f"{what}, {label}", dealt(87, *x, key))
for what, key in (("narrow", NARROW), ("rebalanced", EVEN)):
    print(f"   local tests, {what} key, kB sent: all 25, all 33, 25 pairs, all 67, 50 pairs:", "; ".join(
        f"{load * local(87, n, f, 1 / (n - f), n, key)[1]:.0f}" for n, f, load in ((25, 12, 1), (33, 16, 1), (25, 16, 0.5), (67, 33, 1), (50, 33, 0.5))))
show("stock, 11 pairs, f = 10", dealt(87, 21, 10, 11, 0.5, 21 / 22, 4, 1.0, 11, U[87]))
show("stock, 13 pairs, f = 12", dealt(87, 25, 12, 13, 0.5, 25 / 26, 4, 1.0, 13, U[87]))
show("stock, pairs and a triangle, 25", dealt(87, 25, 12, 13, 2 / 3, 1, 4, 1.25, 17, U[87]))
show("on 65, 50 pairs, f = 33", dealt(65, 67, 33, 50, 0.5, 0.67, 3, 1.01 / 17, 50, GAUSS))
stored = Path(__file__).absolute().parent / "_nearer_rows.json"
if "--rows" in sys.argv:
    stored.write_text(json.dumps(found))
assert json.loads(json.dumps(found)) == json.loads(stored.read_text())  # nearer_terms.py reads these rows
sys.exit(bool(failed))
