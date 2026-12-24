"""Rows and costs of proofs/pingo-two-rounds.md, beside local tests in two rounds.

Run: python3 two_round_pingo_costs.py              (a few minutes)
     python3 two_round_pingo_costs.py --search     searches widths, primes and scale afresh for each row (ten minutes)
     python3 two_round_pingo_costs.py --controls   lengthens shifts; each check of section 1 must then fail
"""
from _ramp_rows import ATTEMPTS
from _two_round_pingo import *

STRETCH, ROUNDS, failed = (1.15 if "--controls" in sys.argv else 1.0), (2.15, 2.25, 2.5, 3), []
show = lambda pts: "; ".join("-" if x is None else f"{x:.0f}" for x in (at_rounds(pts, r) for r in ROUNDS))


def check(name, found, printed, within, source="printed"):
    ok = all(abs(a / b - 1) <= within for a, b in zip(found, printed))
    print("ok  " if ok else "FAIL", name, [round(float(x), 3) for x in found], source, printed)
    failed.extend([] if ok else [name])


def ramp(active, parties, f):
    sizes = range(1, parties - f) if active == f + 1 else [s for s in (2, 3) if s < parties - active + 1]
    return 1.01 * rest(active, active, parties, f, sizes)


print("1. The model beside printed figures (proofs/pingo.md, Tables 5 and 6; rime_turns_costs.out)")
for t, n, f, first, second, printed in ((7, 10, 3, 115000, 20250, (0.0460, 1.15, 16.6)), (17, 25, 8, 117500, 21750, (0.0516, 2.02, 35.7))):
    b, c = pad(t, n, ramp(t, n, f) * STRETCH**2, GAUSS, first, second)
    top = level(t, f, b, MASS)
    check(f"Pingo, {t} of {n}: B, level, kB at five rounds", (b, top, at_rounds(schedules(t, f, t, top, c, 15), 5)), printed, 0.02)
check("Rime in turns in two rounds, 3 of 5, stock: kB at 2.25 rounds", [at_rounds(local_two(1.864**(-2 * STRETCH), 1.864**2 / 3.8, 1 / 1.864, CELLS, 2 / 3), 2.25)], [21.0], 0.05)
if STRETCH > 1:
    print(len(failed), "of 3 checks fail")
    sys.exit(len(failed) != 3)

print("\n2. Rows: deviations | B | s | primes | L | level | chain | t | 2^64 (Z - 1) | log2 of a low total | format passes | pass | attempts | bits lost, log2 c0 | G over B^2/16 at a root")
print("   then kB sent at 2.15; 2.25; 2.5; 3 rounds | at 2.15: list, received, received with f readers, sent after the message, sent by a speaker of the pool | attempts used | on a centred row: sent, received | control: 2^64 (Z - 1) at a level 0.01 lower")
print("   then kB of an attempt: entries, table, rows, all sent; of a listing: labels, response | packed | ANDs | MB sent for a pool of 240 | GB of streams per signature")
found = {}


def row(name, t, n, f, a, v, key, chosen, load=None):
    form = Form(t, f, a, load)
    r = found[name] = fit_two(form, n, v, key, None if "--search" in sys.argv else chosen) | dict(form=form, setting=(n, v, key))
    d, pts, args = r["detail"], r["points"], (r["ps"], r["s"], r["b"], r["packed"])
    again = lambda g: at_rounds(lists(r["p"], r["passes"], *g.parts(*args), BLOCK), 2.15)
    fixed, (attempt, listing, list_) = again(Form(t, f, a, 1, speak=1)), form.parts(*args)  # a speaker is active in every attempt of its pool
    centred, lower = lists(r["p"] * exp(0.12 * r["top"]), r["passes"], attempt, listing, list_, BLOCK), tilt(a, min(f, a - 1), r["b"], r["w"], (r["ps"][-1] - r["L"]) * r["w"])(r["top"] - 0.01)[0]
    at = lambda k: other(pts, 2.15, k)
    bits_, c0 = loss(r, a, t, f, 1 + 2.0**-14 if key == GAUSS else 1, 1)
    print(f"{name} | {r['first']}; {r['second']} | {r['b']:.4f} | {r['s']} | {r['ps']} | {r['L']} | {r['top']:.2f} | {r['chain']} | {r['t']} | {r['z']:.3f} | {r['low']:.1f} | {r['passes']:.3f}"
          f" | {r['p']:.3f} | {1 / r['p'] / r['passes']:.1f} | {bits_:.2f}, {c0:.1f} | {root_cap(a, n, v, key, r['first'], r['second'], r['b']):.1g}")
    print(f"   {show(pts)} | {at(2):.0f}, {at(4):.0f}, {at(3):.0f}, {(at(5) * listing[0] + 1.075 * list_[0]) / 1000:.0f}, {fixed:.0f} | {at(6):.1f} | {at_rounds(centred, 2.15):.0f}, {other(centred, 2.15, 4):.0f} | {lower:.3f}")
    print("   " + ", ".join(f"{x / 1000:.2f}" for x in (d["vec"], d["table"], d["rows"], attempt[0])) + f"; {d['labels'] / 1000:.2f}, {d['z'] / 1000:.2f} | {r['packed']} | {d['ands']}"
          f" | {BLOCK * attempt[0] / 1e6:.1f} | {form.streams(d['mu'], d['ell'], d['ands'], r['packed']) * at(6) / 1000:.2g}", flush=True)
    assert r["z"] <= 0.27 < lower and r["low"] <= -154 and r["b"] <= 0.12 and ceil(r["top"] / STEP) * STEP < (r["ps"][-1] - r["L"]) * r["w"]


for t, n, f, a, *chosen in ((5, 7, 2, 3, 112500, 20250, 0, (3, 5, 7, 11, 17, 43, 23)), (5, 7, 2, 5, 115000, 20000, 0, (3, 5, 7, 11, 17, 41, 19)),
                            (7, 10, 3, 4, 117500, 20500, 0, (3, 7, 11, 13, 17, 29, 19)), (7, 10, 3, 7, 115000, 20750, 1, (5, 7, 11, 13, 17, 23, 19)),
                            (9, 13, 4, 7, 115000, 20750, 0, (3, 5, 11, 13, 17, 37, 19)), (9, 13, 4, 9, 115000, 20750, 0, (3, 7, 11, 13, 17, 23, 19)),
                            (13, 19, 6, 13, 115000, 20750, 0, (7, 11, 17, 29, 41, 19)), (17, 25, 8, 17, 115000, 21000, 0, (7, 13, 17, 29, 41, 19))):
    row(f"ramp, {t} of {n}, {a} active", t, n, f, a, ramp(a, n, f), GAUSS, chosen)
row("four sets, 5 of 5", 5, 5, 2, 3, 5 / 4, STOCK, (100000, 21250, 0, (3, 5, 7, 13, 17, 43, 23)), 2 / 3)
row("Fano plane, 5 of 7", 5, 7, 2, 3, 29 / 18, STOCK, (100000, 21250, 0, (3, 5, 11, 13, 17, 37, 19)), 3 / 5)
row("covering, 7 of 10", 7, 10, 3, 7, max((w[1280:]**2).sum() / 1536 for w in on_cover(10, 7, 3)), STOCK, (100000, 21250, 0, (5, 7, 11, 13, 17, 23, 19)))
print("   On the covering for 9 of 13, lists of 64 do not reach 2.15 rounds. Helped: f + 1 approve, all 2f + 1 take part")
for f, a, *chosen in ((2, 3, 115000, 20000, 0, (3, 5, 7, 13, 17, 41, 19)), (2, 5, 115000, 20000, 0, (3, 5, 7, 11, 19, 29, 23)), (4, 9, 115000, 20750, 0, (3, 5, 11, 13, 17, 29, 19)),
                      (6, 13, 115000, 20750, 1, (5, 7, 11, 13, 17, 31, 19)), (8, 17, 115000, 21000, 0, (7, 11, 19, 31, 41, 17))):
    row(f"helped, {f + 1} of {2 * f + 1}, {a} active", 2 * f + 1, 2 * f + 1, f, a, ramp(a, 2 * f + 1, f), GAUSS, chosen)

print("\n3. Local tests in two rounds: kB sent at the same rounds | with responses of 20 bits | with this form's packed response (unwritten) | received at 2.15 | on a centred row, 20 bits: sent, received")
print("   Bytes received include the lists of digests and seeds. Rime in turns runs a size above the K of its row as sessions side by side")
short = 3.2  # kB of a response of 20 bits. A centred row is rough: 0.87 of the exponent, at the share that fits of the plain row
LOCAL = {"Rime on a ramp, 7 of 10": (7, 3, 0.7794, ATTEMPTS[7], 1.92, 1), "9 of 13": (9, 4, 0.7911, ATTEMPTS[9], 1.92, 1),
         "13 of 19": (13, 6, 0.8039, ATTEMPTS[13], 2.112, 1), "17 of 25": (17, 8, 0.8092, ATTEMPTS[17], 2.112, 1),
         "Rime in turns, Gaussian, 5 of 7": (3, 2, 1 / 1.736, 5.6, 1.92, 0.6, 13), "stock, 5 of 5": (3, 2, 1 / 1.885, 7.4, 1.92, 2 / 3, 18), "stock, 5 of 7": (3, 2, 1 / 2.066, 10.0, 1.92, 0.6, 23),
         "stock, 7 of 10, five teams present": (4, 3, 0.42, 38.8, 1.92, 2 / 3, 213), "the same, shaped nonces": (4, 3, 1 / 2.149, 27.5, 1.92, 2 / 3, 150, 0.42),
         "shaped, a team missing": (4, 3, 1 / 2.149, 27.5, 1.92, 1, 150, 0.42), "estimates, 3 of 5": (3, 2, 4.455**(-1 / 3), 4.76, 1.92, 0.6, 10)}  # last: the K of a row in turns, and kB of a session (eager_proofs_costs.out)
for name, (t, f, rate, number, cells, load, *rule) in LOCAL.items():
    p, c, rule = rate**t, 1 / (number * rate**t), dict(zip(("cap", "each"), rule), tests=t)
    pack = local_two(p, c, rate, cells + 1.44, load, 0.032 * 2 * f, ceil(1280 / (f + 1)) * 21 / 8000, **rule)
    plain, centred = local_two(p, c, rate, cells, load, short, **rule), local_two(p**0.87, c, rate**0.87, cells, load, short, **rule)
    print(f"{name}: {show(local_two(p, c, rate, cells, load, **rule))} | {show(plain)} | {show(pack)} | {other(plain, 2.15, 2):.0f} | {at_rounds(centred, 2.15):.0f}, {other(centred, 2.15, 2):.0f}")
wide = rime("_wider_check")
for n, f in ((5, 2), (9, 4), (13, 6), (17, 8)):
    _, _, (p, c, size) = wide.all_live(n, f)
    plain = local_two(p, c, p**(1 / n), size, 1, short, tests=n)
    print(f"all-live signer, {f + 1} of {n}: {show(local_two(p, c, p**(1 / n), size))} | {show(plain)} | | {other(plain, 2.15, 2):.0f}")

print("\n4. A neighbour in three rounds (estimate): the same entries, v opened as a packed polynomial, then keys under a test for the first pass; no tables, rows, labels or small primes;")
print("   each listing takes a new mask, coin and bits. Digits, nats of a digit | kB sent at 3.1; 3.2; 3.5 rounds | received with f readers")
for name in ("ramp, 7 of 10, 7 active", "ramp, 9 of 13, 9 active", "ramp, 13 of 19, 13 active", "ramp, 17 of 25, 17 active"):
    r = found[name]
    form, (n, v, key), out = r["form"], r["setting"], []
    for first, second in ((r["first"], r["second"]), (110000, 20000)):
        b0, c = pad(form.A, n, v, key, first, second)
        for G in (40,):
            b = widen(b0, 0)
            w = int(24.6 * b * sqrt(form.A) / (G - 2) * scale(0))
            g = geometry(form.A, min(form.f, form.A - 1), b0, (w, G), 0)
            if g:
                attempt, _, list_ = form.parts((w, G), 0, g["b"], True)
                d, sp, f = form.detail, form.speak, form.f
                fresh = (sp * d["halves"] + d["ands"] / 8, d["ands"] / 8 + 16 + f * sp * d["halves"])
                attempt = (attempt[0] - sp * (d["table"] + 32) - d["rows"] - fresh[0], attempt[1] - fresh[1], attempt[2])
                pts = lists(g["p"], c, attempt, (fresh[0] + 32 / (f + 1) + 32 * (f + 1) + d["z"], fresh[1] + 32 + 48 * (1 - form.load)), list_, BLOCK)
                out.append((G, g["w"], [(1.5 * x[0], *x[1:]) for x in pts]))
    each = [min(((at_rounds(x[2], y) or np.inf, x) for x in out), key=lambda x: x[0]) for y in (3.1, 3.2, 3.5)]
    print(f"{name}: {each[1][1][0]}, {each[1][1][1]:.3f} | " + "; ".join(f"{x[0]:.0f}" for x in each) + " | " + "; ".join(f"{other(x[1][2], y, 3):.0f}" if x[0] < np.inf else "-" for x, y in zip(each, (3.1, 3.2, 3.5))), flush=True)
sys.exit(bool(failed))
