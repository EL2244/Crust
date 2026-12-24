"""Rows and costs of a small key on a ramp, beside the rivals. Part 2 gives the bound in each class that the sum over all rests in proofs/glaze-small-keys.md reads, and parts 2 and 4 give the costs that the Cost section of ideas/test-hidden/glaze-small-keys.md compares with Moulin on lines.

Run: python3 small_keys_costs.py              (about five minutes)
     python3 small_keys_costs.py --controls   lengthens every shift by a tenth; each check of section 1 must then fail
"""
import json

import _nearer as near
from _few import long_points, points
from _nearer import *
from _few import _fit
from _ramp_rows import CRATE
from _small_keys import KEYS, ROWS, bins, classes, fails
from _wider_check import Design, dealt_margin, far_tail

HERE, STRETCH, failed = Path(__file__).absolute().parent, (1.21 if "--controls" in sys.argv else 1.0), []
TAILS, GRID, LOADS, plain = json.loads((HERE / "_small_keys_tails.json").read_text()), np.arange(1.3, 3.01, 0.1), (0.04, 0.1, 0.2, 0.3, 0.4, 0.5), near.cap_of
curves, z_plain = dict(CURVE), z_rate


def product(name, load, var, many, bits):
    """The variance times the cap at which all rests fail with chance 2^-bits in all, by the table."""
    t = [np.interp(load, LOADS, [TAILS[f"{name} {x}"][j] for x in LOADS]) for j in range(len(GRID))]
    return brentq(lambda e: np.logaddexp2.reduce(np.interp(e / var, GRID, t) + many) + bits, 0.05, 0.6)


def check(name, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", name, round(float(found), 1), "printed", printed)
    failed.extend([] if ok else [name])


def form(name, row, dealt):
    T, f = row[0], row[2]
    if dealt:
        return dealt_schedules(name, Design(T, f, T, a=row[8], kappas=1, gates=False)), dealt_margin
    return (lambda top, passes, n, cell: seeds_schedules(name, T, f, T, top, passes, n, cell)), margin


print("1. The model beside printed rows (proofs/pingo.md, Table 6; rime-wider.md, section 7)")
for dealt, printed, cells in ((False, 35.7, (10,)), (True, 44.3, (11,))):
    sched, over = form(65, ROWS[0], dealt)
    check("all sets, 17 of 25, kB", at_rounds(fit_any(65, 17, 8, 25 * comb(24, 16), STRETCH * ramp_var(17, 25, 8), GAUSS, sched, cells, over, precise=False)["points"], 5), printed, 0.03)
local = lambda stretch, K: session(K, 0.8092**(17 * stretch), 1 / (CRATE[17][0] * 0.8092**17), 2.112, RESPONSE, 0.18)[1]
check("Rime on its family of 30,000 sets with pairs, kB in sessions of 103", local(0.0490 / 0.0427 * sqrt(34.5 / 33.2 * STRETCH), 103), CRATE["family"][1], 0.08)
if STRETCH > 1:
    sys.exit(len(failed) != 3)


def fit(row, key, dealt, bits=93):
    """One row. With bits = 6 the check runs on all sets at key generation, and otherwise each class holds all rests to 2^-bits."""
    (name, *rho), (T, N, f, g, m, v) = KEYS[key], row[:6]
    (var, many), (sched, over), ps, ends = bins(row)[:2], form(name, row, dealt), SETS[name], classes(row)
    if bits > 6:
        var, many = np.array(ends[:1]), many[:1]
    near.cap_of = lambda n, load, tail: 1.03 * product(name, load, var, many, bits)
    wide = lambda d, x: sqrt(d * d + ps.tau * m * v * x * x)  # with the challenge times the whole key
    near.CURVE[name], near.z_rate = (lambda d: curves[name](wide(d, rho[1]))), (lambda p, d: z_plain(p, wide(d, rho[0])))
    r = fit_any(name, T, f, 1, 1.0, rho, sched, (10, 11, 12), over, 1.0, precise=False)
    near.cap_of, near.CURVE[name], near.z_rate, passes = plain, curves[name], z_plain, r["passes"]
    scale, text = 14 if not dealt else 12 + (r["b"] * sqrt(ends[1] / ends[0]) < 0.0595), []
    for at in (ends if bits > 6 else (None,)):
        b = ceil(r["b"] * 0.99 * sqrt((at or ends[0]) / ends[0]) * 1e4) / 1e4
        while (bound := fails(row, key, r["first"], r["second"], r["bits"], b, scale, at)) > -bits:
            b += 1e-4
        if dealt:
            top = ceil(level(T, f, b, MASS, over=over(b)) * 100) / 100
            n = near.Wd.fast_chain(T, f, b, top, over(b))
        else:
            top, n, _ = exact(T, f, b)
        v0, v1, pts = ceil(top / STEP), ceil((top + WINDOW) / STEP), sched(top, passes, n, r["bits"])
        word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
        fits = min(word - v1 + 1, v0 + 8192 - word - 255) * STEP > 7.3 and n * log(2) + 7.3 < (8192 + v0) * STEP and n <= 21 and word < 32 * 256
        assert b * 2**scale <= 0.12 * 2**12 * (1 if dealt else 4) and f * (over(b) + 24.02 * b * 1.001) < 33
        text.append(f"{b:.4f}; {top:.2f}; {n} | {bound:.1f} | {far_tail(T, f, b, over(b), 7.3):.0f}{'' if fits else ', outside'} | {exp(top) / -expm1(-WINDOW) / passes:.1f} | "
                    + "; ".join(f"{at_rounds(pts, x):.1f}" for x in (4.5, 5, 6, 8)) + " | " + ", ".join(f"{other(pts, 5, k):.0f}" for k in (3, 4, 5, 6))
                    + f", {at_rounds(sched(0.88 * top, passes, n, r['bits']), 5):.1f}")
    print(f"{T} of {N}, {key}, {'dealt' if dealt else 'seeds'}{'' if bits == 93 else ', 2^-%d' % bits} | {r['first']}; {r['second']}; {r['bits']} | {scale} | {passes:.3f} || " + " || ".join(text), flush=True)


print("2. Row | deviations; bits of a cell | scale | format passes || for the usual class, then the long one: B; level; chain | log2 of the chance that a rest fails"
      " | log2 of a total beyond 7.3 nats | attempts | kB sent at 4.5; 5; 6; 8 rounds | at 5: received, with f readers, sent after the message, attempts used, centred row")
for row in ROWS:
    for key in ("65", "87 narrow", "87 level") + ("87 lifted",) * (row[1] == 25):
        fit(row, key, True)
        if row[1] == 25:
            fit(row, key, False)
print("   with the check on all sets at key generation (under 2% of keys fail), and with a looser tail")
for key in ("65", "87 narrow", "87 lifted"):
    for dealt in (True, False):
        fit(ROWS[0], key, dealt, 6)
fit(ROWS[0], "65", True, 65)

print("3. Rime on a ramp at 17 of 25, kB in sessions near the mean number of attempts, and at five rounds: all sets; the family with pairs; this family, checked; with the tail bound")
var, many = bins(ROWS[0])[:2]
base = product("rime", 0.3, np.array([0.1394]), np.array([many[0]]), 13)
out = []
for stretch in (1, 0.0490 / 0.0427 * sqrt(34.5 / 33.2), sqrt(product("rime", 0.3, var, many, 13) / base), sqrt(1.01 * product("rime", 0.3, np.array(classes(ROWS[0])[:1]), many[:1], 93) / base)):
    p = 0.8092**(17 * stretch)
    out.append(f"{stretch:.3f}: {local(stretch, round(CRATE[17][0] * 0.8092**17 / p)):.0f}, {at_rounds(points(p, 1 / (CRATE[17][0] * 0.8092**17), 2.112, RESPONSE, 0.18), 5):.0f}")
print("   stretch of the shift: " + "; ".join(out))

print("   local tests on this key with the tail bound, in the model of nearer_costs.py: T of N | attempts, kB sent at five rounds on 65; narrow; rebalanced")
for row in ROWS:
    out = []
    for key in ("65", "87 narrow", "87 level"):
        (name, *rho), var, many = KEYS[key], np.array(classes(row)[:1]), bins(row)[1][:1]
        ps, slope, caps = SETS[name], 1.04 * np.interp(row[0] - row[2], *near.Wd.SLOPE), {}
        near.cap_of = lambda n, load, tail: caps.setdefault(round(load, 2), product(name, round(load, 2), var, many, 93))
        got = [(b, pad_in(name, row[0], 1, 1.0, near.Wd.NARROW if name == 65 else rho, x, y, b, 1.0)) for b in (10, 11, 12) for x in GRIDS[name][0] for y in GRIDS[name][1]]
        b, (shift, c) = min(((b, g) for b, g in got if g and g[1] > 0.3), key=lambda z: z[0] * exp(row[0] * slope * z[1][0]) / z[1][1])
        p, size, near.cap_of = exp(-row[0] * slope * shift), ps.n2 * b / 8000, plain
        kb = at_rounds(near.Wd.hull(long_points(p, c, size, ps.n1 * 23 / 8000, 0.18)), 5)
        out.append(f"{1 / (p * c):.0f}, {kb:.0f}")
    print(f"   {row[0]} of {row[1]} | " + "; ".join(out))

print("4. Moulin on lines, kB: T of N | T prepare, keys of 2, 3, 5 | all N prepare, packed: values in a sharing; keys of 2, 3, 5 with masks of full degree on pair keys; keys of 5 that also deal the zero masks. Keys of groups are counted as in helped_lines.py")
source = Path(near.Wd.__file__).resolve().parent / "helped_lines.py"
moulin = {"__file__": str(source)}
exec(source.read_text().split("def controls")[0], moulin)
for T, N, f, *_ in ROWS:
    k = -(-256 // -(-256 // ((N - 2 * f + 1) // 2)))
    print(f"   {T} of {N} | " + ", ".join(f"{moulin['majority'](T, f, 35, g)[0] / 1e3:.0f}" for g in (2, 3, 5)) + f" | {k}; "
          + ", ".join(f"{moulin['packed'](35, g, f=f, kappa=k, m=2 * (f + k) - 1, holders=T) / 1e3:.0f}" for g in (2, 3, 5))
          + f"; {moulin['packed'](35, 5, 5, f=f, kappa=k, m=2 * (f + k) - 1, holders=T) / 1e3:.0f}")
print("5. Seeds for one set of 17 signers, set up apart: keys held and MB sent:", comb(16, 8), round(comb(16, 8) * 7 / 9 * 32 / 1e6, 2))
sys.exit(bool(failed))
