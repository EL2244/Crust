"""Rows and costs of proofs/pingo.md, beside the rivals in the session model of _few.py.

Run: python3 pingo_costs.py              (under a minute)
     python3 pingo_costs.py --rows       also writes _pingo_rows.json
     python3 pingo_costs.py --controls   lengthens Glaze's shifts by a tenth and raises Rime's exponent by 21%; each check of section 1 must then fail
Rounds count from the message on. Rounds and the bytes sent after the message hold with spare commitments ready for the repeats of failed sessions and blocks.
"""
import json

import _centred
import _ramp
from _few import points
from _pingo import *
from _ramp_rows import ATTEMPTS, SENT

even, row = rime("_sharing").even, rime("_table").row

STRETCH, ROUNDS, failed = (1.1 if "--controls" in sys.argv else 1.0), (4.5, 5, 6, 8), []


def check(name, found, printed, within):
    ok = all(abs(a / b - 1) <= within for a, b in zip(found, printed))
    print("ok  " if ok else "FAIL", name, [round(float(x), 4) for x in found], "printed", printed)
    failed.extend([] if ok else [name])


def ramp(active, parties, f):
    sizes = range(1, parties - f) if active == f + 1 else [s for s in (2, 3) if s < parties - active + 1]
    return 1.01 * rest(active, active, parties, f, sizes)


show = lambda pts: "; ".join("-" if x is None else f"{x:.1f}" for x in (at_rounds(pts, r) for r in ROUNDS))
print("1. The model beside printed rows (glaze_ramp_rows.py; proofs/rime-wider.md, Tables 2 and 4)")
OLD = cheater(glaze=True)
for t, n, f, first, printed in ((7, 10, 3, 105000, (0.0497, 1.25, 3.7)), (13, 19, 6, 112500, (0.0538, 1.84, 6.6)), (17, 25, 8, 112500, (0.0569, 2.23, 9.8))):
    b, passes = pad(t, n, ramp(t, n, f) * STRETCH**2, GAUSS, first, 20000, least=0.016)
    top = level(t, f, b, OLD, over=0.004, extra=0, budget=0.25)
    check(f"Glaze on a ramp, {t} of {n}: B, level, attempts", (b, top, exp(top) / -expm1(-3.5) / passes), printed, 0.03)
LOCAL = {t: (rate, ATTEMPTS[t], cells, round(ATTEMPTS[t]), SENT[t]) for t, rate, cells in ((7, 0.7794, 1.92), (9, 0.7911, 1.92), (13, 0.8039, 2.112), (17, 0.8092, 2.112))}
local = {}
for t, (rate, number, cells, K, printed) in LOCAL.items():
    p, c = rate**(t * STRETCH**2), 1 / (number * rate**t)
    local[t] = points(p, c, cells, RESPONSE, 0.18)
    check(f"Rime on a ramp, {t} signers: kB in sessions of {K}", [session(K, p, c, cells, RESPONSE, 0.18)[1]], [printed], 0.05)
# A call sends 59.2 kB and brings f proofs, and 0.982 of the plain row's calls sign. The printed rows take the widths with the least sum of both directions.
for t, n, f, plain, number, centred in ((13, 19, 6, (83.8, 365.7), 6.61, (78.3, 356.1)), (17, 25, 8, (96.2, 492.1), 9.76, (85.5, 479.3))):  # glaze_ramp_rows.out
    rows = _centred.pads(t, ramp(t, n, f) * STRETCH**2, GAUSS, lambda x: cap(x, 0.02 / (n * comb(n - 1, t - 1))), ROUNDING, 1.002, 0, least=0.016)
    call = np.array([59.2, 55.5 * f])
    each = (np.array(plain) - call / 0.982) / number
    b, passes, *_ = min(rows, key=lambda x: sum(each * exp(9.5 * sqrt(t) * x[0]) + call) / x[1])
    top = level(t, f, b, OLD, over=0.004, extra=0, budget=0.25)
    check(f"Glaze on a ramp with a centred row, {t} of {n}: kB sent, received", (each * exp(top) / -expm1(-3.5) + call) / passes, centred, 0.01)
if STRETCH > 1:
    print(len(failed), "of 9 checks fail")
    sys.exit(len(failed) != 9)

print(f"\nThe radius is cut at {shells()[1][-1]:.2f}.")
assert shells()[1][-1] < 24.1
print("2. Rows: T of N, f, active | variance | deviations | B | level | chain | format passes | attempts | 2^72 (Z - 1) | proof, B | coin, bits")
print("   then kB sent at 4.5; 5; 6; 8 rounds | at 5 rounds: all signers, received, received with f readers, sent after the message, centred row, attempts used")
ROWS = [("ramp", 5, 5, 2, 3, 115000, 20250), ("ramp", 5, 7, 2, 3, 115000, 20250), ("ramp", 5, 7, 2, 5, 115000, 20250), ("ramp", 5, 9, 2, 3, 115000, 20250),
        ("ramp", 7, 10, 3, 4, 117500, 20750), ("ramp", 7, 10, 3, 7, 115000, 20250), ("ramp", 9, 13, 4, 7, 117500, 20750), ("ramp", 9, 13, 4, 9, 117500, 20500),
        ("ramp", 13, 19, 6, 13, 117500, 21250), ("ramp", 17, 25, 8, 17, 117500, 21750), ("stock", 5, 5, 2, 3, 107500, 21750),
        ("planes", 5, 5, 2, 3, 100000, 21250), ("planes", 5, 7, 2, 3, 110000, 21500), ("planes", 5, 9, 2, 3, 110000, 21750),
        ("cover", 7, 10, 3, 7, 107500, 22250), ("cover", 9, 13, 4, 9, 112500, 23250)]
PLANES = {5: (5 / 4, 2 / 3), 7: (29 / 18, 3 / 5), 9: (7 / 3, 3 / 5)}  # squared length of a share and load, proofs/rime-in-turns.md, Table 1
MEASURED = {("planes", 5): 0.0822, ("planes", 7): 0.0932, ("cover", 10): 0.0850, ("cover", 13): 0.1015}  # B from fresh keys, proofs/pingo-keys.md
found = {}
for kind, t, n, f, a, first, second in ROWS:
    assert n - a + 1 >= t - f
    load = PLANES[n][1] if kind == "planes" else None
    if kind == "planes":
        v = PLANES[n][0]
    elif kind == "cover":
        v = max((w[1280:]**2).sum() / 1536 for w in on_cover(n, a, f))
    else:
        v = ramp(a, n, f) if kind == "ramp" else even(f + 1, n, a)
    r = found[kind, t, n, a] = fit(t, n, f, a, v, GAUSS if kind == "ramp" else STOCK, first, second, load, MEASURED.get((kind, n)))
    z = r["z"]
    centred = at_rounds(fit_centred(t, n, f, a, v, GAUSS if kind == "ramp" else STOCK, r, load), 5)
    total = t * at_rounds(schedules(t, f, a, r["top"], r["passes"], r["n"], load and a / t), 5)
    print(f"{kind} {t} of {n}, {f}, {a} | {v:.3f} | {r['first']}; {r['second']} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | {r['passes']:.3f} | {r['attempts']:.1f}"
          f" | {z:.3f} | {sum(proof_bytes(t, f, a))} | {coin_bits(a, r['n'])}")
    print(f"   {show(r['points'])} | {total:.0f}, " + ", ".join(f"{other(r['points'], 5, k):.1f}" for k in (3, 4, 5)) + f", {centred:.1f}, {other(r['points'], 5, 6):.1f}", flush=True)
    assert z + a * 2.0**72 * CUT <= 0.28

print("\n3. Rivals: kB sent at 4.5; 5; 6; 8 rounds | all signers and received at 5 rounds")
for t, pts in local.items():
    rate, number, cells, *_ = LOCAL[t]
    down = points(rate**t, 1 / (number * rate**t), cells, 0.07, 0.13 + 0.112 * t)
    both = [(x[0], x[1], y[1]) for x, y in zip(pts, down)]
    n, energy = {7: (10, 0.2895), 9: (13, 0.2376), 13: (19, 0.1746), 17: (25, 0.1394)}[t]  # the model of _ramp.py, at the slope that returns the printed attempts
    slope = brentq(lambda s: _ramp.price(n, t, energy, s, one_piece=False)[0] - number, 3, 9, xtol=1e-3)
    x, y = (at_rounds(points(1 / (r[0] * r[3]), r[3], 0.192 * r[2], RESPONSE, 0.18), 5) for r in (_ramp.price(n, t, energy, slope, c, one_piece=False) for c in (False, True)))
    print(f"Rime on a ramp, {t} signers: {show(pts)} | {t * at_rounds(pts, 5):.0f}, {other(both, 5, 2):.1f}; centred row {at_rounds(pts, 5) * y / x:.1f}")
for name, m, c in (("3 of 5, estimates", row("ESTIMATES_65", 3, 5).M, 0.936), ("3 of 5, stock", row("STOCK_65", 3, 5).M, 0.835)):
    pts = points(m**-3, c, 0.6 * CELLS, 0.6 * RESPONSE, 0.6 * 0.178 + 0.4 * 0.096)
    both = [(x[0], x[1], y[1]) for x, y in zip(pts, points(m**-3, c, 0.6 * CELLS, 0.07, 0.13 + 0.6 * 0.112 * 3))]
    print(f"three of five signers run Rime in turns, key for {name}: {show(pts)} | {5 * at_rounds(pts, 5):.0f}, {other(both, 5, 2):.1f}")

print("\n4. Set-up and work: T, f, active | seeds held in a set | pool of 1,000 attempts: kB sent, received, rounds | MB expanded for a call, a block, an attempt, the kappa of a pool")
entry = lambda m, w0: 4 + 2 * (m + w0) / 8
for t, f, a, n in ((5, 2, 3, 12), (7, 3, 4, 14), (7, 3, 7, 12), (9, 4, 7, 13), (9, 4, 9, 13), (13, 6, 13, 14), (17, 8, 17, 15)):
    w0, (up, down, rounds), coin = width(t, f, a), pool_bytes(t, f, a, n), coin_bits(a, n) / 8
    one = sum(k * entry(m, w0) for m, k in ENTRIES.values()) + 19 * 32
    call = ((a - a / t) * comb(t - 2, f) + a / t * comb(t - 1, f)) * one + 2 * (f + 1) * 32 * comb(t - 1, f)
    attempt = ((94 + n + 8 * coin + 256 * (engine_check(a, n, POOL)[0] + t) / POOL) * comb(t - 1, f) + 13 * (a - 1) * comb(t - 2, f)) / 8
    print(f"{t}, {f}, {a} | {comb(t - 1, f)} | {(up + POOL * coin) / 1000:.0f}, {(down + POOL * coin) / 1000:.0f}, {rounds} | {call / 1e6:.3g}, "
          f"{(257 * entry(9, w0) + entry(31, w0)) * comb(t - 1, f) / 1e6:.3g}, {attempt / 1e6:.2g}, "
          f"{(1 if a == t else a) * 128 * entry(14, w0) * ((t - 1) * comb(t - 2, f) + comb(t - 1, f)) / 1e6:.3g}")
print("small families, six active sets: kB sent and received for a pool", [round((x + POOL * coin_bits(3, 13) / 8) / 1000) for x in pool_bytes(5, 2, 3, 13, 0.6)[:2]])
print("streams to form share and rest, GB:", {f"{t} of {n}, {a} active": round(comb(n - 1, a - 1) * 43520 / 1e9, 2) for t, n, a in ((9, 13, 7), (9, 13, 9), (13, 19, 13), (17, 25, 17))})
print("\n5. A first signature, on a pool of three times the attempts used: kB sent")
for name, f in ((("ramp", 5, 5, 3), 2), (("ramp", 17, 25, 17), 8)):
    r, (t, a) = found[name], (name[1], name[3])
    used = other(r["points"], 5, 6)
    small, big = pool_bytes(t, f, a, r["n"], attempts=ceil(3 * used))[0], pool_bytes(t, f, a, r["n"])[0]
    print(f"{t} signers: {at_rounds(r['points'], 5) + (small + 2 * used * coin_bits(a, r['n']) / 8 - used * big / POOL) / 1000:.0f}")
stored, rows = Path(__file__).absolute().parent / "_pingo_rows.json", {" ".join(map(str, k)): [r["b"], r["top"], r["n"], r["first"], r["second"]] for k, r in found.items()}
if "--rows" in sys.argv:
    stored.write_text(json.dumps(rows))
assert rows == json.loads(stored.read_text())  # pingo_terms.py reads these rows
sys.exit(bool(failed))
