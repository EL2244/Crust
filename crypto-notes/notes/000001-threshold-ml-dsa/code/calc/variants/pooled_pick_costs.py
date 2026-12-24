"""Bytes, nonces and rounds of Glaze with a pooled pick (proofs/glaze-pooled-pick.md, Table 1).

Run: python3 pooled_pick_costs.py   (about four minutes)
Form E is the design. Sections 1 to 6 cap a pool at 176 ciphertexts and 192 products of ciphertexts, the caps of Glaze's engine at 44 bits, and section 7 gives form E at the caps of Premise E. The columns for form V take a key that lasts over pools, which has no proof; pooled_vole_costs.py prices the form with one key per pool. Widths, cells and the key check follow Glaze's cost model, and the kits the counts of the proof's Table 1. The rate of the hint check is that of pooled_pick_hints.py, lowered by 0.03
deviations, a little over the mean gap of that simulation to the measured rates. Controls: Glaze's formula must return its printed 251 and 703 kB; with one challenge, exact weights
and a fixed variance the length of the line must lie up to 13% under Glaze's level on those rows, which also pays for 63 shells and a tolerance on scores; and the bound on passing the line must be far larger at three quarters of it than at its end.
"""
from _block_keys_model import *
from _block_keys_model import price as glaze
import _centred
from math import comb
from scipy.stats import beta
import _pooled_pick as pp

HINTS = {"65": ([23, 25, 27, 29, 31, 33], [.998, .990, .956, .870, .716, .514]), "87": ([21, 23, 25, 27, 29], [.999, .990, .948, .830, .623])}
UP, PR, OP = 17.8, 9.5, 9.0          # bytes of an upload, a product and an opening at a prime of 72 bits, scaled from the engine's 14.25, 6 and 5.5 at 44 bits
KITS = dict(latent=(0, 0, 0, 0, 257, 0, 0), score2=(0, 1, 1, 0, 2, 1, 1), score4=(0, 2, 2, 0, 4, 2, 2), point=(15, 0, 0, 0, 2, 0, 0), guard=(7, 6, 11, 2, 9, 1, 2),
            step=(21, 6, 20, 4, 22, 3, 3), exp=(13, 23, 25, 23, 3, 0, 1), fraction=(37, 0, 0, 0, 2, 0, 0), exact=(60, 22, 69, 15, 64, 8, 9), tree=(68, 46, 135, 31, 122, 16, 17),
            coverV=(0, 6, 3, 0, 0, 0, 3), coverE=(0, 8, 4, 0, 0, 0, 4), release=(0, 84, 60, 20, 0, 0, 55), squares=(0, 16383, 8128, 16383, 8255, 127, 0))
# signs; other uploads; products; openings in the pool; values with a MAC, and the fresh ones among them; openings after the message

ALL = 17 * comb(25, 17)      # rests of all sets of 17 among 25
LOWER = 0.03                 # deviations by which the simulated rate of the format is lowered
TWINS = dict(score2=4.5, score4=9, step=54, guard=27, exact=189, tree=400)      # form E: more copies of keys and multipliers, since a ciphertext meets few others


def kit(name, c):
    """Bytes sent. c: bytes of one correlation of the vector OLE toward all partners, or None for MACs from the engine."""
    signs, ups, prods, opens, macs, fresh, online = KITS[name]
    mac = macs * (OP + c) if c is not None else fresh * 2 * PR + (macs - fresh) * (UP + 2 * PR + OP) + macs * (UP + OP) / 6
    mac += TWINS.get(name, 0) * (c is None) + (UP + PR) * {"step": 1, "exact": 6, "tree": 10}.get(name, 0) * (c is not None)
    return signs * (UP + PR) + ups * UP + prods * PR + (opens + online) * OP + mac + (UP + PR if name == "guard" and c is None else 0)   # a fourth key


def variance(fmt, widths, var, rests, first, second, t=17):
    """The total variance v of a score: the mean of the rests' spectra at the cap that 99% of keys meet, with the reserve for smoothing."""
    w = [x / 1000 for x in widths]
    a, b = (130, 27) if fmt.name == "65" else (110, 24.5)
    l = np.array([fmt.l * w[0] ** 2 / a ** 2, (fmt.k - 1) * w[1] ** 2 / b ** 2, w[1] ** 2 / 45 ** 2])
    cap = np.interp(-np.log10(0.01 / rests), range(1, 11), caps((fmt.l, fmt.k - 1, 1), tuple(l / l.sum()), 0.0))
    line = Line(gr.Row(fmt, widths, t, 25, t, first, second, 0, 0, 0, 11), 45000)
    vv, shape = variances(line)
    mean = fmt.tau * var * sum(256 * n * (widths[min(j, 1)] / 1000) ** 2 / float(x) for j, (x, n) in enumerate(zip(vv, shape)))
    return t * mean * cap * 1.005 / (1 - float(line.row.omega2))


def passes(fmt, first, second):
    x, y = HINTS[fmt.name]
    bound = 524092 if fmt.name == "65" else 524168
    return float(ndtr(np.interp(second / 1e3, x, ndtri(y)) - LOWER) * inside(first, bound) ** (256 * (fmt.l - 1)) * inside(hypot(first, _centred.OFFSET), bound) ** 256)


def counts(name, c):
    """Uploads and products that a kit takes in the engine's session."""
    signs, ups, prods, _, macs, fresh, _ = KITS[name]
    key = name == "guard" and c is None
    if c is not None:
        more = {"step": 1, "exact": 6, "tree": 10}.get(name, 0)
        return np.array([signs + ups + more, signs + prods + more])
    return np.array([signs + ups + key + macs - fresh + macs / 6 + TWINS.get(name, 0) / (UP + OP), signs + prods + key + 2 * macs])


def price(fmt, r, a0, p, K, D, c, short, t=17, block=1, levels=None, quick=False, proof=400, pool=1000, nonces=None, session=None):
    """kB sent and received, nonces, rounds after the message and kB sent after it, with each nonce committed before its message, so that Commit counts as sent ahead. block: nonces tested side by side; levels: the radices of the search;
    quick: a second check value at each boundary and the exact test as a tree; pool: signatures over which the engine's fixed part is spread, or nonces: the nonces of a pool;
    session: other caps on ciphertexts and on products of ciphertexts."""
    levels, m, ex = levels or [2] * int(np.log2(K)), 4 if c is None else 3, "tree" if quick else "exact"
    blocks = 1 / (1 - (1 - K * p / r) ** block)
    n, searches, cells, z = block * blocks, a0 / p, 32 * fmt.k * 11 + 96, 32 * fmt.l * (20 if short else 23)
    inner, spare = sum(x - 1 for x in levels), levels[-1] / K if quick else (1 + (t / 2 + 2) * r / 2 ** 15 / a0) / K      # the chance that a search tests boundary 0
    use = {"latent": n, "score%d" % D: n * K, "point": n, "step": n + searches * (inner + spare), **{k: searches for k in ("guard", "exp", "fraction", ex, "release")}}
    masks = n + searches * ((len(levels) if quick else inner + spare) + 1)      # values phi, one for each check but that of the release
    keys = n + searches * (inner + (1 if quick else spare) + 1)                 # sets of keys, one for each covered value but the guard's
    travel, sent_travel = quick * (keys - searches), quick * use["step"]        # kits of the travelling check, and those that open
    tu, tp, to, tm = (4, 4, 2, 0) if c is None else (6, 3, 3, 3 * (OP + c))
    seeds = OP * (3 * t / p - 51 * searches)                                    # the seeds open on a pass only
    engine = sum(x * kit(k, c) for k, x in use.items()) + masks * m * (UP + OP) + keys * m * (UP + PR) + travel * (tu * UP + tp * PR + tm) + sent_travel * to * OP + seeds
    each = sum(x * counts(k, c) for k, x in use.items()) + np.array([(masks + keys) * m + travel * tu, keys * m + travel * tp])
    room = (np.array([176, 192]) if session is None else np.array(session)) * 16384 - (D == 4) * counts("squares", c)       # the caps of Glaze's engine at 44 bits; Premise E has 128 and 240
    pool = min(nonces / n if nonces else pool, *(room / each))
    fixed = (2.14e6 * 1.3 + (kit("squares", c) if D == 4 else 0)) / pool
    sent = n * (cells + proof) + engine + z / p + fixed
    got = sent + n * (t - 2) * (proof + 96) - z / p + 1.3e6 / pool
    s = 3 if quick else 4
    rounds = blocks * (D // 2 + 1 + s) + searches * ((len(levels) + (0 if quick else spare)) * s + (7 if quick else 11)) + 1 / p
    online = OP * (sum(x * KITS[k][6] for k, x in use.items()) + masks * m + sent_travel * to) + seeds + 32 * n + z / p
    price.each = (*each, sum(x * KITS[k][4] for k, x in use.items()))
    return sent / 1e3, got / 1e3, n, rounds, online / 1e3, pool


ok = True
for line, printed in ((Line(gr.Row(gr.F87, gr.NARROW, 17, 25, 17, 110000, 24500, 806, 3175, 15, 11), 45000, True), 251), (ROWS[5], 703)):
    keep = pp.DELTA, pp.LMASS, pp.MU, pp.ROOM
    pp.DELTA, pp.LMASS, pp.MU, pp.ROOM = np.zeros(1), np.zeros(1), 0, 1
    one = pp.spread(17 * (line.row.b / 1e4) ** 2, 1, 0, d=256)[0]
    pp.DELTA, pp.LMASS, pp.MU, pp.ROOM = keep
    ok = ok and abs(glaze(line)[0] / printed - 1) < 0.01 and 0.87 < one / exp(line.row.level / 1e3) < 1
    print("control: Glaze %.0f kB, printed %d; one challenge %.1f, Glaze's level %.1f" % (glaze(line)[0], printed, one, exp(line.row.level / 1e3)))
print("kits, B sent in form E; V:", ", ".join("%s %.0f; %.0f" % (k, kit(k, None), kit(k, 4.6)) for k in KITS))
F65, F87, WIDE, NARROW = gr.F65, gr.F87, gr.WIDE, gr.NARROW
LINES = (("65, 7 of 10", F65, WIDE, 1.86, 840, True, 7, 115000, 25000, 16), ("65, 13 of 19", F65, WIDE, 2.25, 352716, True, 13, 125000, 27000, 64),
         ("65, 17 of 17", F65, WIDE, 1, 17, True, 17, 122500, 26500, 32), ("65, 17 of 25", F65, WIDE, 2.4024, ALL, True, 17, 132500, 28500, 128),
         ("87, 17 of 25", F87, NARROW, 2.4024, ALL, True, 17, 105000, 24000, 32), ("87, 17 of 25, two blocks", F87, NARROW, 5.22, 73133, False, 17, 110000, 25000, 64),
         ("87, 17 of 25, full recursion, at the mean factor (a lower bound)", F87, NARROW, 8.22, 3475, False, 17, 115000, 26500, 64), ("65, 17 of 25, two blocks", F65, WIDE, 5.22, 73133, False, 17, 140000, 30500, 128),
         ("87, 17 of 25, pairs", F87, NARROW, 4.87, ALL, False, 17, 110000, 25000, 64), ("87, 17 of 25, triples", F87, NARROW, 3.60, ALL, False, 17, 110000, 25000, 32),
         ("65, 17 of 25, fives", F65, WIDE, 2.74, ALL, False, 17, 135000, 29000, 128), ("87, 17 of 25, fours", F87, NARROW, 3.03, ALL, False, 17, 107500, 24500, 32))
# The factor 8.22 and the 139 vectors at each of 25 parties are those of ../bounds/recursive-sharing.out.
FAST = {16: [4, 4], 32: [4, 4, 2], 64: [4, 4, 4], 128: [5, 5, 6]}
show = "%.0f; %.0f kB, %.1f nonces, %.0f rounds, %.1f kB after the message, pool of %.0f"
print("1. Rows at degree 4: v, K, R, a0, cap on one weight, format | form V | form E | log2 Pr[S_K > 2R], Pr[S_K > 4R]")
for name, fmt, widths, var, rests, short, t, first, second, K in LINES:
    v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
    r, a0, top, a = pp.room(v, K, 4)
    c = 4.6 * (t - 1) / 16
    print("  %s (%d, %d): %.3f, %d, %.0f, %.2f, %.0f, %.2f | %s | %s | %.0f, %.0f" % (name, first, second, v, K, r, a0, top, p, show % price(fmt, r, a0, p, K, 4, c, short, t), show % price(fmt, r, a0, p, K, 4, None, short, t), pp.far(v, K, 4, 2), pp.far(v, K, 4)))
    print("      envelope %s; R in the first model %.0f; degree 2: R %.0f, a0 %.2f, form E %.0f kB" % (", ".join("%.3f" % x for x in a), pp.spread(v, K, 4)[0], *pp.room(v, K, 2)[:2], price(fmt, *pp.room(v, K, 2)[:2], p, K, 2, None, short, t)[0]))
FORMS = ((5, ((1, [4, 4, 4]), (1, [8, 8]), (2, [8, 8]), (3, [8, 8]))), (4, ((1, [4, 4, 2]), (2, [6, 6]))), (3, ((1, [5, 5, 6]), (3, [5, 5, 6]), (4, [8, 16]))), (1, ((1, [4, 4, 4]), (2, [8, 8]))), (0, ((1, [4, 4]), (2, [16]))), (9, ((1, [4, 4, 2]), (2, [6, 6]))), (11, ((1, [4, 4, 2]), (2, [6, 6]))))
print("2. Fewer rounds: nonces side by side, radices | form V | form E")
for i, forms in FORMS:
    name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
    v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
    for block, levels in forms:
        print("  %s, %d, %s | %s | %s" % (name, block, levels, *(show % price(fmt, *pp.room(v, K, 4)[:2], p, K, 4, c, short, t, block, levels, True) for c in (4.6 * (t - 1) / 16, None))))
print("3. Other prices, kB sent and received on the rows 65, 17 of 25 and 87 on fours: form E | form V")
for what, kw in (("as above", {}), ("batches of 122,848 correlations", dict(c=16)), ("batches of 2^20", dict(c=2.5)), ("proofs of 800 kB", dict(proof=800)), ("pools of 250 signatures", dict(pool=250))):
    out = []
    for c in (None, kw.get("c", 4.6)):
        for i in (3, 11):
            name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
            v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
            out.append("%.0f; %.0f" % price(fmt, *pp.room(v, K, 4)[:2], p, K, 4, c, short, t, **{k: x for k, x in kw.items() if k != "c"})[:2])
    print("  %s: %s and %s | %s and %s" % (what, *out))
print("4. Counts per signature in form E, with MACs and copies: uploads, products, values with a MAC, hashed strings")
for i in (3, 11):
    name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
    v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
    r, a0 = pp.room(v, K, 4)[:2]
    price(fmt, r, a0, p, K, 4, None, short, t)
    print("  %s: %.0f, %.0f, %.0f, %.0f" % (name, *price.each, 12 * r / p))
print("5. Keys whose t0 passes three times its own mean energy at some root, off the centred row: %.3f on ML-DSA-65, %.3f on ML-DSA-87" % tuple(1 - (1 - beta.sf(3 / 128, k, 127 * k)) ** 128 for k in (5, 7)))
print("6. Form E on pools of 1,012 nonces with proofs of 365 B a nonce, at whole lengths of the line: kB sent; received; rounds")
for i, r in ((0, 33), (4, 68), (3, 560)):
    name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
    v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
    x = price(fmt, r, pp.room(v, K, 4)[1], p, K, 4, None, short, t, proof=365, nonces=1012)
    print("  %s, R %d: %.0f; %.0f; %.1f" % (name, r, x[0], x[1], x[3]))
print("7. Form E at the caps of Premise E, 128 ciphertexts and 240 pairs, beside the caps above: kB sent; received, signatures of a pool, MB sent ahead")
moved = []
for i, block, levels in [(i, 1, None) for i in range(len(LINES))] + [(i, b, x) for i, forms in FORMS for b, x in forms]:
    name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
    v, p = round(variance(fmt, widths, var, rests, first, second, t), 3), passes(fmt, first, second)
    both = [price(fmt, *pp.room(v, K, 4)[:2], p, K, 4, None, short, t, block, levels, levels is not None, session=x) for x in ((128, 240), None)]
    moved += [both[0][k] / both[1][k] - 1 for k in (0, 1)]
    print("  %s%s | %s | %s" % (name, ", %d, %s" % (block, levels) if levels else "", *("%.0f; %.0f, %.0f, %.0f" % (x[0], x[1], x[5], x[5] * (x[0] - x[4]) / 1e3) for x in both)))
print("  these prices move by %.2f%% to %.2f%%" % (100 * min(moved), 100 * max(moved)))
lack, full = pp.far(0.166, 64, 4, times=0.75), pp.far(0.166, 64, 4, times=1)
ok = ok and lack > full + 10
print("control: the bound on passing the line is 2^%.0f at three quarters of it, against 2^%.0f at its end" % (lack, full))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
