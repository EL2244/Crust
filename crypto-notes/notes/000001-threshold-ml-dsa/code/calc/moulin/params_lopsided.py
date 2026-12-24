#!/usr/bin/env python3
"""The six conditions of specs/moulin-signing.md, section 2, on the two parameter sets for the lopsided key (Table 4 there).

Run: python3 params_lopsided.py
The tests that params.py makes on a set run here at the bound B of condition 2 before its rounding, in exact numbers or in intervals.
The ranges of the key follow from the weights of its signs. Condition 5 rests on the sum that params.py computes, and the widths are not compared with pairs from Lean.
Then constants are changed, and each change must fail a test.
"""
import math
from fractions import Fraction as Fr

import params as M
from _moulin import CHAIN, FILTER, P, Q, SETS, STEP, TOP, UNIT, VAR, chain_variance

WEIGHTS = (1, 2, 4, 8, 15), (1, 1, 2, 2)        # a coefficient is half of a signed sum of these
TAKEN = {"2 g q Lambda + 1 = P": 0, "the caps bound the shift": 1, "the window always admits a cell": 3, "p_0 <= 0.738": 3, "p_0 exp(theta_max) <= 0.989": 3,
         "the tail constant + 2^-41 <= 0.738": 3, "nothing wraps modulo P": 3, "relative error of acceptance <= 2^-41": 3,
         "dither 1 stays under 2^18 P": 6, "dither 2 stays under 2^18 P": 6}


def table(name):
    s = SETS[name]
    return dict(g=list(s["g"]), lift=list(s["lift"]), cap0=s["caps"][0], cap1=s["caps"][1], filter=FILTER, printed=s["bound"], lo=s["window"][0], hi=s["window"][1],
                dither=[list(d) for d in s["dither"]], top=[sum(w) // 2 for w in WEIGHTS], mask=20)


def conditions(r):
    (g1, g2), (r1, r2) = r["g"], r["top"]
    most, cap = Fr(r["lo"] - 4 * STEP, UNIT), Fr(TOP - r["hi"], UNIT)
    bound = min(most / 9, cap / Fr(84, 5))
    given = dict(eta=r1, cap0=r["cap0"], cap1=r["cap1"], filter=r["filter"], mask=r["mask"], wide=13, sets={"": dict(r, bound=bound, certified=(0, 0))})
    out = [(TAKEN[name[2:]], name[2:], ok, value) for name, ok, value in M.conditions(given) if name[2:] in TAKEN]
    assert len(out) == len(TAKEN)
    need = lambda number, name, ok, value: out.append((number, name, bool(ok), value))
    need(0, "g_1 divides g_2", g2 % g1 == 0, r["g"])
    room = 1 - M.up(M.iv.sqrt(4 * g1 * g1 * (49 * r["cap0"] + 2 * M.iv.sqrt(M.iv.mpf(r["filter"] * r["cap1"]))) / VAR)) / M.down(M.interval(M.SCALE * bound))
    need(1, "the room under B, as a share of it", room > 0, f"{float(room):.1e}")
    need(2, "B <= 0.06273", bound <= Fr(6273, 10**5), f"{float(bound):.10f}")
    need(2, "the table rounds B up in its last digit", r["printed"] == Fr(math.ceil(bound * 10**8), 10**8), f"{float(r['printed']):.8f}")
    need(3, "theta_cap + B^2 < 1.07 and B^2 < theta_max", cap + bound**2 < Fr(107, 100) and bound**2 < most, f"theta_max {float(most):.5f}, theta_cap {float(cap):.5f}")
    largest = 1280 * r1**2 + (g2 // g1) ** 2 * 1536 * r2**2
    need(4, "the first sum of the key test stays under P", largest < P, f"{largest:,} for coefficients up to {r1} and {r2}")
    need(4, "63.5 cap_0^2 < P", 127 * r["cap0"] ** 2 < 2 * P, f"{63.5 * r['cap0'] ** 2 / P:.3f} P; {63.5 * largest**2 / P:.2f} P with no first test")
    m = (1280 * r1 * (Q - 1) // 2 + r2) // Q + 1
    need(4, "P > (2^20 + m) q", P > (2 ** r["mask"] + m) * Q, f"|A s| < {m:,} q, P / q = {P // Q:,}")
    rests = [chain_variance(*d) / P**2 - M.SCALE**2 * Fr(VAR, 640 * g * g) for d, g in zip(r["dither"], r["g"])]
    need(5, "the dither splits", min(rests) > 0, "sigma_e {:.1f}, {:.1f}; sigma_r {:.1f}, {:.1f}".format(
        *[math.sqrt(chain_variance(*d)) / P for d in r["dither"]], *[math.sqrt(max(x, 0)) for x in rests]))
    dual = M.dual_sum(*[M.iv.sqrt(M.interval(x)).a for x in rests]) if min(rests) > 0 else 0
    need(5, "the mean dual sum <= 2^-442, for 2^-240 on all but 2^-202 of matrices", dual <= -442, f"2^{dual:.1f}")
    for part, (draws, last) in enumerate(r["dither"]):
        steps = [chain_variance(i) for i in range(1, draws + 1)] + [chain_variance(draws, last)]
        inner = min(Fr(66, 5) ** 2 * a / b for a, b in zip(steps, steps[1:]))
        need(6, f"dither {part + 1}: at most 21 draws, the last weight within the chain, each inner width over 1.9258",
             draws < 21 and last <= CHAIN[draws] and inner > Fr(19258, 10**4) ** 2, f"{draws + 1} draws, last weight {last / CHAIN[draws]:.3f} of the next, inner width {math.sqrt(inner):.5f}")
    out.sort(key=lambda x: x[0])
    return [(f"{x[0]}{'abcdefgh'[sum(y[0] == x[0] for y in out[:i])]}", *x[1:]) for i, x in enumerate(out)]


units = lambda x: int(x * UNIT)
last = lambda r, part, draws, weight: dict(dither=[[draws, weight] if i == part else d for i, d in enumerate(r["dither"])])
PLANTS = {
    "another lift": lambda r: dict(lift=[r["lift"][0], r["lift"][1] + 1]), "g_2 + 1": lambda r: dict(g=[r["g"][0], r["g"][1] + 1]),
    "cap_0 + 20": lambda r: dict(cap0=r["cap0"] + 20), "cap_1 + 10^6": lambda r: dict(cap1=r["cap1"] + 10**6), "filter 1251": lambda r: dict(filter=1251),
    "W_lo - 10^8": lambda r: dict(lo=r["lo"] - 10**8), "W_hi + 10^8": lambda r: dict(hi=r["hi"] + 10**8),
    "B one unit lower in the table": lambda r: dict(printed=r["printed"] - Fr(1, 10**8)),
    "window [0.6, 3.5) units": lambda r: dict(lo=units(0.6), hi=units(3.5)), "W_lo = 0.2 units": lambda r: dict(lo=units(0.2)),
    "W_hi = 2.5 units": lambda r: dict(hi=units(2.5)), "W_hi = Omega - 0.1 units": lambda r: dict(hi=TOP - units(0.1)),
    "a window of one cell": lambda r: dict(hi=r["lo"] + 2**37), "window [0.1, 0.25) units": lambda r: dict(lo=units(0.1), hi=units(0.25)),
    "cap_0 = 520,000": lambda r: dict(cap0=520000), "mask of 21 bits": lambda r: dict(mask=21),
    "s_1 up to 1,500": lambda r: dict(top=[1500, 3]), "s_2 up to 40,000": lambda r: dict(top=[15, 40000]),
    "dither 2, last weight 10% lower": lambda r: last(r, 1, 19, r["dither"][1][1] * 9 // 10), "dither 2, one draw less": lambda r: last(r, 1, 18, 1),
    "dither 1, last weight too large": lambda r: last(r, 0, 20, 2 * CHAIN[20]), "dither 2, last weight too large": lambda r: last(r, 1, 19, 2 * CHAIN[19]),
    "dither 1, 22 draws": lambda r: last(r, 0, 21, 1), "dither 2, 22 draws": lambda r: last(r, 1, 21, 1),
}

if __name__ == "__main__":
    for name in ("wide 32", "wide 128"):
        base = conditions(table(name))
        print(f"set {name}; a test is named by its condition and a letter, and 0 stands for scales and lifts")
        for label, what, ok, value in base:
            print(" ", "pass" if ok else "FAIL", "|", label, "|", what, "|", value)
        assert all(ok for _, _, ok, _ in base) and {label[0] for label, *_ in base} == set("0123456")
        thin, seen = {"W_lo - 1": lambda r: dict(lo=r["lo"] - 1)} if name == "wide 128" else {}, set()
        for plant, change in (PLANTS | thin).items():
            failed = [label for label, _, ok, _ in conditions(table(name) | change(table(name))) if not ok]
            assert failed, plant
            seen |= set(failed)
            print(f"  plant {plant}: refused by", ", ".join(failed))
        assert seen == {label for label, *_ in base}
        print("  each test refuses some plant")
    print("both sets meet all six conditions")
