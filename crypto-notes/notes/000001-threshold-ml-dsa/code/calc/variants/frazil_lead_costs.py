"""Where Frazil leads beside signers on local nonces (section 6 of proofs/frazil.md: the two paragraphs on where it leads and where it does not).

Run:  python3 frazil_lead_costs.py              (about five minutes)
      python3 frazil_lead_costs.py --controls   doubles Frazil's gates and lengthens the other shifts by a tenth; each check of section 1 must then fail

All prices come from the models of other scripts: Frazil from moulin_tables_costs.py, Pingo in three rounds and local tests from eager_proofs_costs.py and
two_round_pingo_costs.py, and their forms with packed responses, grids, second listings and a centred row from packed_responses_costs.py. This script adds them up.
That last model also runs here among 19 and 25 holders, on the tables of proofs/rime-wider.md (Table 2) and the rows of _pingo_rows.json, where its script prints no row.
'Local tests' are Rime in turns at 5 of 7 and a model of the ramp from 7 of 10 on: one session of free size, calls that repeat until one signs, and fewer attempts than at the crate's widths.
This model is not the price of Rime on a ramp. Table 3 of proofs/frazil.md takes that from small_groups_ramp_pingo.py.
An entry gives kB per later signature at a mean number of rounds after the message. For the other signers rounds hold with spare commitments ready.
All M preparers of Frazil send and receive ahead of the message. The sum over all parties charges each of them the downloads of a signer, under 0.7 kB too many.
Frazil takes no lever and no centred row. Rows marked * have no theorem: Pingo's readers and helpers in three rounds, a centred row under local tests,
a mix of schedules in two and three rounds under one key, and Rime's own test on more than f + 1 teams (open step 6 of proofs/rime-wider.md).
"""
import contextlib
import io
import re
import sys
import types
from pathlib import Path

from _ramp_rows import few_rounds

HERE, bad = Path(__file__).resolve().parent, []


def part(name, *cuts, swap=("", "")):
    space, text = {"__file__": str(HERE / name), "__name__": name}, (HERE / name).read_text().replace(*swap)
    with contextlib.redirect_stdout(io.StringIO()):
        for start, end in cuts:
            exec(start + text.split(start, 1)[1].split(end)[0], space)
    return space


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


MT = part("moulin_tables_costs.py", ('"""Prices', '\nprint("1. Controls")'))
EG = part("eager_proofs_costs.py", ('"""Rows', '\nprint("1. The model'))
TW = part("two_round_pingo_costs.py", ('"""Rows', '\nprint("1. '), ("short = 3.2", "\nfor name, (t, f, rate"))
model, text = types.ModuleType("_packed"), (HERE / "_packed.py").read_text()
for old, new in (("found.append((sqrt(", "if v2 > 2 * 1200**2: found.append((sqrt("),                                    # no widths that leave many active signers without room
                 ('(1.728, 4 * ROUNDING, 0)][:1 + ("9" in levers)]', "(2.112, ROUNDING / 4, 0)][:1 + (n > 9)]"),         # from 13 signers on the ramp's rows have cells of 11 bits
                 ("x[3] * checks)", "x[3] * checks, x[4] * checks)")):                                                   # keep the bytes received with f readers
    assert old in text
    text = text.replace(old, new)
sys.modules["_packed"], model.__file__ = model, str(HERE / "_packed.py")
exec(text, model.__dict__)
PK = part("packed_responses_costs.py", ('"""Rows', '\nprint("1. The model'), ("RAMP10, RAMP13 = ", "\nkept, worst, stream"), swap=("{5: 8, 7: 16, 9: 16}", "{5: 8, 7: 16, 9: 16, 13: 16, 17: 24}"))      # the caps of eager_proofs_costs.py
STRETCH, at_rounds, hull, comb, exp = EG["STRETCH"], EG["at_rounds"], EG["hull"], EG["comb"], EG["exp"]
SIZES = ((5, 7, 2, 3), (7, 10, 3, 4), (9, 13, 4, 5), (13, 19, 6, 7), (17, 25, 8, 9))      # T, M, f, slots
ACTIVE = {5: 3, 7: 4, 9: 7, 13: 13, 17: 17}                                               # active signers on the rows of Pingo in Table 3
TABLE = {7: (0.0414, 6), 9: (0.0415, 30), 13: (0.0419, 210), 17: (0.0427, 210)}           # B of the ramp's table, and the product of the primes that a modulus avoids


def wider(points):
    """The models keep the schedules that send least. Here they also keep those that move least in both directions, with readers or without."""
    points = list(points)
    sums = [lambda x: x[1], lambda x: x[1] + x[3]] + [lambda x: x[1] + x[4]] * (len(points[0]) > 4 and isinstance(points[0][4], float))
    return [points[i] for i in sorted({y[2] for s in sums for y in hull((x[0], s(x), i) for i, x in enumerate(points))})]


for space in (EG, model.__dict__, model.E):
    space["hull"] = wider


def cell(points, r, column=3):
    """kB sent and received on the mix that sends least, and the least sum of both over all mixes."""
    few = hull(points)
    return at_rounds(few, r), EG["other"](few, r, column), at_rounds(hull((x[0], x[1] + x[column]) for x in points), r)


def frazil(T, M, f, slots, r):
    """kB sent, received, the least sum, MB over all parties, and kB sent if all M take turns as signers."""
    res = [dict(x, both=x["any"] + x["down"], turns=x["any"] - x["after"] * (M - T) / M) for x in MT["rows"](M, f, T, slots, r < 3)]
    x, y, z = (MT["pick"](res, r, key) for key in ("any", "both", "turns"))
    return x["any"], x["down"], y["both"], (M * x["both"] - (M - T) * x["after"]) / 1e3, z["turns"]


def pingo_three(T, M, f):
    b, top, n, first, second = EG["ROWS"][f"ramp {T} {M} {ACTIVE[T]}"]
    return EG["frontier"](T, f, ACTIVE[T], top * STRETCH, EG["passes"](first, second), n, most=EG["cap_of"]("ramp", T, M))


def local_three(T):
    if T > 5:
        rate, number, cells = EG["RAMP"][T]
        return EG["local"](rate ** (T * STRETCH), 1 / (number * rate ** T), cells, T)
    turns = EG["rime"]("_rime_turns")
    (K, v, big), d = turns.GAUSS_ROWS["Fano plane"][:3], turns.shares(turns.FAMILIES["Fano plane"])[1]
    return EG["local"](exp(-3 * STRETCH * big / (64 * d * d * v)), turns.combining(3, v)[1], EG["CELLS"], 3, 0.6, 0.145, K)


def local_two(T):
    t, f, rate, number, cells, load, *cap = TW["LOCAL"][{5: "Rime in turns, Gaussian, 5 of 7", 7: "Rime on a ramp, 7 of 10", 9: "9 of 13", 13: "13 of 19", 17: "17 of 25"}[T]]
    return TW["local_two"](rate ** (t * STRETCH), 1 / (number * rate ** t), rate, cells, load, TW["short"], tests=t, cap=cap[0] if cap else None)


def printed_local(setting, name, levers):
    """A row on rung 3: schedules in two rounds, and in three or more."""
    _, _, _, x, d, options, *_ = next(y for y in PK["LOCAL"] if y[:3] == (setting, 3, name))
    return PK["local"](*x, levers, d, stretch=STRETCH * PK["scale"](x, PK["PRINTED"].get(name, lambda y: None)(x)), **options)


def ramp(T, M, f, levers, turns=False, **more):
    """Local tests on a ramp among the T signers, or in turns among all M if all are willing to approve. A centred row takes a new table."""
    if T == 5:
        return printed_local("A 5 of 7", "turns, Fano plane", levers)
    return PK["local"](M if turns else T, f, T, T / M if turns else 1, PK["rr"](T, M, f), PK["HARD"], PK["SLOPE"][T - f], M * comb(M - 1, T - 1), levers, TABLE[T][1],
                       approve=0, stretch=STRETCH, table=None if "c" in levers else TABLE[T][0], **more)


pingo = lambda T, M, levers, **more: PK["printed_row"](f"ramp {T} {M} {ACTIVE[T]}", levers, stretch=STRETCH, **more)["all"]


def on_teams(N, f, n, levers="", response=3.68):
    T = 2 * f + 1
    y = PK["pingo"](T, f, n, .5, 1.01 / (n - f), PK["GAUSS"], n, levers, 210, 2, stretch=STRETCH, checks=T / N, most=EG["cap_of"]("ramp", T, N), calls=(1,), response=response)
    assert y["z"] + n * 2.0 ** 72 * PK["CUT"] <= 0.28
    return y


OURS = {(T, r): frazil(T, M, f, slots, r) for T, M, f, slots in SIZES for r in (3.2, 3.5, 2.15)}
THEIRS, CENTRED = {}, {}
for T, M, f, _ in SIZES:
    plain, packed, centred, both = pingo_three(T, M, f), pingo(T, M, "p"), pingo(T, M, "c", response=3.68, calls=(1,)), pingo(T, M, "cp")
    (short, long), (short_c, long_c), CENTRED[T] = ramp(T, M, f, "pgj"), ramp(T, M, f, "cpgj"), cell(centred, 5)[0]
    for r in (3.2, 3.5):
        THEIRS[T, r] = {"local tests": cell(local_three(T), r), "Pingo in three rounds": cell(plain, r), "packed local tests": cell(long, r), "packed Pingo": cell(packed, r),
                        "centred Pingo": cell(centred, r), "packed and centred Pingo": cell(both, r), "packed local tests mixed with two rounds*": cell(long + short, r),
                        "Pingo with readers*": cell(plain, r, 4), "packed and centred Pingo with readers*": cell(both, r, 4), "packed and centred local tests*": cell(long_c, r)}
    THEIRS[T, 2.15] = {"local tests": cell(local_two(T), 2.15, 2), "packed local tests": cell(short, 2.15), "packed and centred local tests*": cell(short_c, 2.15)}
TEAMS = {x: on_teams(*x) for x in ((10, 3, 5), (13, 4, 6), (19, 6, 9), (25, 8, 12))}

print("1. Controls: the cells of Frazil in Table 3 of proofs/frazil.md, and those of the other forms in the outputs of their own scripts")
same = lambda found, printed, within: all(abs(a - b) <= within for x, y in zip(found, printed) for a, b in zip(x, y))
close = lambda found, printed, share: all(abs(a / b - 1) < share for a, b in zip(found, printed))
show = lambda x: "%.1f; %.1f" % x[:2]
for name, r, printed in (("Frazil", 3.2, ((42, 99), (34, 100), (29, 100), (24, 100), (22, 100))), ("Frazil", 2.15, ((60, 108), (52, 107), (49, 107), (46, 123), (47, 124))),
                         ("Pingo in three rounds", 3.2, ((24, 19), (39, 30), (50, 45), (78, 79), (118, 114))), ("local tests", 3.2, ((20, 17), *(few_rounds(T)[:2] for T in TABLE))),
                         ("local tests", 2.15, ((33, 17), *(few_rounds(T)[2:] for T in TABLE))), ("packed local tests", 3.2, ((16.7, 15), (25.9, 24), (40.0, 38.5))),
                         ("packed local tests", 2.15, ((27.9, 15), (49.8, 30.5), (77.5, 48))), ("packed Pingo", 3.2, ((22.9,), (36.7,), (46.6,))),
                         ("packed and centred Pingo", 3.2, ((18.7,), (28.7,), (37.8,))), ("packed and centred local tests*", 2.15, ((21.3,), (36.3,), (56.1,)))):
    found = [OURS[T, r] if name == "Frazil" else THEIRS[T, r][name] for T, *_ in SIZES]
    check(f"{name} at {r} rounds: " + " | ".join(show(x) for x in found[:len(printed)]), same(found, printed, 0.56))
for T, M, f, _ in SIZES[3:]:
    found, printed = (cell(ramp(T, M, f, "")[0], 2.15)[0], cell(ramp(T, M, f, "", response=3.68)[1], 3.2)[0]), few_rounds(T)[2::-2]
    check(f"with no lever the model of packed responses sends %.0f and %.0f kB at {T} of {M}, within 4%% of the {printed[0]:.0f} and {printed[1]:.0f} of the model of local tests" % found, close(found, printed, 0.04))
check("centred Pingo at five rounds: %.1f, %.1f, %.1f, %.1f and %.1f, within 5%% of the 9.0, 11.4, 14.8, 20.9 and 26.4 in pingo_costs.out (this model also tries cells of nine bits, which serve few active signers)" % tuple(CENTRED.values()),
      close(CENTRED.values(), (9.0, 11.4, 14.8, 20.9, 26.4), 0.05))
found = cell(TEAMS[19, 6, 9]["all"], 5)[:2] + cell(TEAMS[25, 8, 12]["all"], 5)[:2]
check("Pingo on nine and twelve teams at five rounds: %.1f; %.1f and %.1f; %.1f, within 2%% of the 11.5; 29.0 and 14.3; 39.9 in Table 4 of proofs/glaze-helpers-whole.md" % found, close(found, (11.5, 29.0, 14.3, 39.9), 0.02))
if STRETCH > 1:
    sys.exit(len(bad) != 14)

print("\n2. Only the T signers of the other forms take part: kB sent; received | both | the least sum of both on any schedule | MB over all parties, on both schedules")
print("   Pingo in three rounds, centred or not, has responses of 23 bits and one call at a time. Packed Pingo makes up to three calls at once.")
for r in (3.2, 3.5, 2.15):
    for T, M, f, _ in SIZES:
        x = OURS[T, r]
        print(f"{T} of {M} at {r} rounds. Frazil: {show(x)} | {x[0] + x[1]:.0f} | {x[2]:.0f} | {x[3]:.2f}")
        for name, y in THEIRS[T, r].items():
            print(f"   {name}: {show(y)} | {y[0] + y[1]:.0f} | {y[2]:.0f} | {T * (y[0] + y[1]) / 1e3:.2f}, {T * y[2] / 1e3:.2f}")

print("\n3. The least size from which Frazil lies under all forms of section 2 down to the named one: in kB sent | both directions | the least sums | over all parties (against their least sum)")
first = lambda wins: next((f"{T} of {M}" for i, (T, M, *_) in enumerate(SIZES) if all(wins(t) for t, *_ in SIZES[i:])), "none")
for r in (3.2, 3.5, 2.15):
    names = list(THEIRS[5, r])
    for group in [names[:i] for i in ((1, 2, 4, 6, 10) if r > 3 else (1, 2, 3))]:
        tests = (lambda t: all(OURS[t, r][0] < THEIRS[t, r][g][0] for g in group), lambda t: all(sum(OURS[t, r][:2]) < sum(THEIRS[t, r][g][:2]) for g in group),
                 lambda t: all(OURS[t, r][2] < THEIRS[t, r][g][2] for g in group), lambda t: all(OURS[t, r][3] < t * THEIRS[t, r][g][2] / 1e3 for g in group))
        print(f"{r} rounds, {group[-1]}: " + " | ".join(first(w) for w in tests))

print("\n4. All N holders take turns after the message too: kB sent at 2.15; 3.2; 3.5 rounds. Local tests with no lever | with all levers | these mixed with two rounds at 3.2*")
three, TURNS = lambda two, more: "%.1f; %.1f; %.1f" % (cell(two, 2.15)[0], cell(more, 3.2)[0], cell(more, 3.5)[0]), {}      # TURNS keeps the last row of a size, the ramp
for (T, M, f, _), (x, y) in zip(SIZES[1:], TEAMS.items()):
    print(f"{T} of {M}. Frazil: " + "; ".join("%.1f" % OURS[T, r][0] for r in (2.15, 3.2, 3.5)) + ", and with turns among its signers " + "; ".join("%.1f" % OURS[T, r][4] for r in (2.15, 3.2, 3.5)))
    rows = [(f"local tests in turns with helpers, {name}", lambda lv, name=name: printed_local(f"B {T} of {M}", name.strip("*"), lv)) for name in {7: ("four teams", "five pairs*"), 9: ("five teams", "six teams*")}.get(T, ())]
    for name, make in rows + [("local tests on the model of the ramp, if all are willing to approve", lambda lv: ramp(T, M, f, lv, True))]:
        none, every = TURNS[T] = make(""), make("pgj")
        print(f"   {name}: {three(*none)} | {three(*every)} | {cell(every[0] + every[1], 3.2)[0]:.1f}")
    print(f"   Pingo with helpers on {x[2]} teams*, 2f + 1 check in turns, one call at a time, widths {y['first']}; {y['second']}, B {y['b']:.4f}, level {y['top']:.2f}: at 3.2; 3.5; 5 rounds "
          + " | ".join(name + " " + "; ".join("%.1f" % cell(z["all"], r)[0] for r in (3.2, 3.5, 5)) for name, z in (("23 bits", y), ("packed", on_teams(*x, "p")), ("centred", on_teams(*x, "c")), ("both", on_teams(*x, "cp"))))
          + f" | received at 3.2, 23 bits: {cell(y['all'], 3.2)[1]:.1f}", flush=True)

print("\n5. The model beside Rime on a ramp as specified (small_groups_ramp_pingo.out), at 3.2; 3.5 rounds among the T signers, then at 3.2; 3.5 in turns among all")
print("   kB sent as specified | in the model | how far the model lies under, in % | the model with all levers, raised by the same share | Frazil, in turns for the last two")
for T, M, *_ in SIZES[1:]:
    a, b = map(float, re.search(rf"^{T} of {M}, \d+ \|[^|]+\| ([\d.]+);[^|]+\| ([\d.]+);", (HERE / "small_groups_ramp_pingo.out").read_text(), re.M).groups())
    spec = a, b, a * T / M, b * T / M
    none, every = ([THEIRS[T, r][name][0] for r in (3.2, 3.5)] + [cell(x[1], r)[0] for r in (3.2, 3.5)] for name, x in zip(("local tests", "packed local tests"), TURNS[T]))
    ours = [OURS[T, r][i] for i in (0, 4) for r in (3.2, 3.5)]
    print(f"{T} of {M} | " + " | ".join("; ".join("%.1f" % v for v in x) for x in (spec, none, [100 - 100 * u / v for u, v in zip(none, spec)], [w * v / u for u, v, w in zip(none, spec, every)], ours)))
sys.exit(1 if bad else 0)
