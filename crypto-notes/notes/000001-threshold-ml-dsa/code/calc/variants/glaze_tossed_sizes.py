#!/usr/bin/env python3
"""The layouts, budget and prices of proofs/glaze-tossed-proof.md.
Run: python3 glaze_tossed_sizes.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

A tossed coin is drawn once, so its error eps enters Q_a (Z' - Z) as Q_a G eps, where G is the mass of the draw for a freed attempt.
Hashed coins keep their error per hash call. Controls: the count returns the joined proof (25,457 B) and its row 203 (151; 466), and
the joined layout with ten hashed positions misses the level.
"""
from math import comb

from _glaze_narrower import ADDED
from glaze_joined_prices import *

BUDGET, CUT_TAIL, HASHED = 0.03, -90, -192.6
EXTRA = 27 + 70 * 26 / 8 + 32
SS = np.linspace(1, 400, 800)


def depth(r, h):
    """x_0: the honest total lies under -x_0 with chance 2^CUT_TAIL at most (Chernoff, with room for the cut of the radius)."""
    s = SS[SS * r.wide < 0.95]
    return float(((h * honest_mgf(-s, r.big_b, r.wide) - (CUT_TAIL - 0.01) * LN2) / s).min())


def mass(r, h):
    """G: the mass of C (1 + 2^-40) exp(-v) on [-x_0, oo), with the copy at far."""
    c = np.exp(np.array(COMBS[r.comb]) * UNIT).mean() / (2 * LN2)
    return c * (1 + 1e-9) * exp(depth(r, h)) * (1 + 2.0 ** (1 - r.chain))


MASS = {r.no: {h: mass(r, h) for h in r.honest} for r in ROWS}
added = lambda r, test, call: QA * max(g * ((r.signers - h) * 2.0 ** test + 2.0 ** call) for h, g in MASS[r.no].items())
FORMS = {"I": (5, (5,), (8, 0)), "II": (5, (2, 3), (0, 0)), "III": (2, (2, 3), (0, 0))}


def layout_of(form, s, beta, q, eta, log_n, lp):
    rho, _, work = FORMS[form]
    size, e, _, shape = argument(817, 470, EXTRA, s, beta, q, eta, log_n, work, SHORT, rho, lp)
    tossed = {"I": [e[3]], "II": [e[3], e[2]], "III": [e[3], e[2], e[1]]}[form]
    hashed = {"I": [e[1], e[2]], "II": [e[1]], "III": []}[form] + [SHORT, -255, -s * log2(P)]
    total = lambda x: log2(sum(2.0 ** (min(y, 0) + 200) for y in x)) - 200
    size -= 4 if form == "I" else 8
    return dict(size=size, test=e[0], call=total(tossed), hashed=total(hashed), errors=e, shape=shape, form=form, set=(s, beta, q, eta, log_n, lp),
                hashes=2 ** log_n * shape["wide"] / (2 ** 14 * block()[3]["wide"]), masks=up(3 * s + lp - 2, s))


def best(form, log_n, budget=BUDGET):
    found = []
    for s in range(8, 34):
        for beta in range(1, 9):
            for lp in FORMS[form][1]:
                for q in range(6, 16):
                    x = layout_of(form, s, beta, q, 1, log_n, lp)
                    if max(added(r, -400, x["call"]) for r in ROWS) > budget or x["hashed"] > HASHED or x["masks"] < 2:
                        continue
                    for eta in range(4, 20):
                        x = layout_of(form, s, beta, q, eta, log_n, lp)
                        if x["test"] < 0 and max(added(r, x["test"], x["call"]) for r in ROWS) <= budget:
                            found.append(x)
                            break
    return min(found, key=lambda x: x["size"])


def tossed_price(r, x, k=None):
    """Each tossed stage at the call adds a digest (48 B), a secret (32 B), a half of the nested node (48 B) and two rounds, and a block
    lists its root. The size of a proof also holds a root, which the specification does not send: 48 B on the safe side."""
    stages = {"I": 1, "II": 2, "III": 3}[x["form"]]
    call = 128 * stages
    y = price(r, k=k or r.k, proof=x["size"], up_call=call, down_call=call * r.signers, up_block=48, more=2 * stages)
    y["got"] += y["attempts"] / y["k"] * 48 * r.signers / 1e3
    return y


if __name__ == "__main__":
    by = {r.no: r for r in ROWS}
    plain = price(by[203], k=by[203].k)
    ten = block(q=10, work=(8, 14))
    print("controls: joined proof %.0f B; row 203 %s (printed 151; 466); ten hashed positions give 2^%.1f per hash call: %s"
          % (block()[0], show(plain), ten[2], "as expected" if round(block()[0]) == 25457 and show(plain) == "151; 466" and ten[2] > -192 else "MISSED"))
    print("1. row | h at the worst G | x_0 | G")
    for r in ROWS:
        h = max(MASS[r.no], key=MASS[r.no].get)
        print("%d %s | %d | %.2f | %.1f" % (r.no, r.name, h, depth(r, h), MASS[r.no][h]))
    picks = {(f, n): best(f, n) for f in FORMS for n in (13, 14)}
    print("2. form; leaves | s, layers, positions, tests, points | rows; columns; d_0 | B | log2: test, positions, points, combinations | hashed, per call | values hashed | Q_a(Z' - Z) at the worst row")
    for (f, n), x in picks.items():
        s, beta, q, eta, _, lp = x["set"]
        e = x["errors"]
        print("%s; 2^%d | %d, %d, %d, %d, %d | %d; %d; %d | %.0f | %.1f, %.1f, %.1f, %.1f | %.1f | %.2f | %.4f"
              % (f, n, s, beta, q, eta, lp, x["shape"]["rows"], x["shape"]["nc"], x["shape"]["d0"], x["size"], e[0], e[3], e[2], e[1], x["hashed"], x["hashes"],
                 max(added(r, x["test"], x["call"]) for r in ROWS)))
    print("   parts of form I on 2^13 leaves:", {a: round(b - 4 * (a == "nodes")) for a, b in picks["I", 13]["shape"]["parts"].items()})
    print("3. row | joined | form I | form II | form III (2^13 leaves): kB sent; received, rounds | Q_a(Z' - Z) of form I | added term of form I, log2")
    for r in ROWS:
        cells = [price(r, k=r.k)] + [tossed_price(r, picks[f, 13]) for f in FORMS]
        x = picks["I", 13]
        cut = log2(QA * ((r.t - 1) * 2.0 ** x["test"] + 2.0 ** x["call"])) + CUT_TAIL
        print("%d %s | %s | %.4f | %.1f" % (r.no, r.name, " | ".join("%s, %.1f" % (show(y), y["rounds"]) for y in cells), added(r, x["test"], x["call"]), cut))
    print("4. other budgets, form I on 2^13 leaves: nats | B | positions, tests")
    for b in (0.003, 0.03, 0.3, 3.0):
        x = best("I", 13, b)
        print("%.3f | %.0f | %d, %d" % (b, x["size"], x["set"][2], x["set"][3]))
    every = [x for s in range(8, 34) for beta in range(1, 9) for q in range(8, 26) for eta in range(6, 22) for x in [layout_of("I", s, beta, q, eta, 13, 5)]
             if x["hashed"] <= HASHED and x["masks"] > 1 and x["test"] < 0]
    for goal in (-67, -89.6):
        term = lambda x: log2(QA / by[203].k * (16 * 2.0 ** x["test"] + 2.0 ** x["call"]))
        x = min((x for x in every if term(x) <= goal), key=lambda x: x["size"])
        print("5. the same tosses as an added term of 2^%s over all blocks of row 203, 2^13 leaves: %.0f B, %d positions (2^%.1f), %d tests; %s"
              % (goal, x["size"], x["set"][2], x["call"], x["set"][3], show(tossed_price(by[203], x))))
    small, two = block(17, 2, 24, 16, 13), several(2)
    print("   the joined form on 2^13 leaves: %.0f B, %s, %.2f times the values hashed; one hashed proof for two messages: %.0f B each"
          % (small[0], show(price(by[203], k=by[203].k, proof=small[0])), small[3]["wide"] / 2 / block()[3]["wide"], two))
    half = lambda r: max(r.k // 2, min(2, r.k - 1), 1)      # blocks of three go to two
    print("6. row | form I | the joined form on the block size with the nearest rounds | form I on blocks of half the size | one hashed proof for two messages")
    for r in ROWS + NARROWER:
        y = tossed_price(r, picks["I", 13])
        k = min(range(1, r.k + 1), key=lambda k: abs(price(r, k=k)["rounds"] - y["rounds"]))
        z, u, w = price(r, k=k), tossed_price(r, picks["I", 13], k=half(r)), price(r, k=r.k, proof=two)
        print("%d | %s, %.1f | K_b = %d: %s, %.1f | K_b = %d: %s, %.1f | %s, %.1f" % (r.no, show(y), y["rounds"], k, show(z), z["rounds"], half(r), show(u), u["rounds"], show(w), w["rounds"]))
    print("7. common positions, tossed, as the joined file prices them, row 203: %s" % show(joint(by[203], 16, (8, 0), 2)))
    print("8. on the key of widths (0.7; 0.45), the rows NARROWER of _glaze_joined.py: row | joined | form I | form I on blocks of half the size | G | Q_a(Z' - Z)")
    for r in NARROWER:
        MASS[r.no] = {h: mass(r, h) for h in r.honest}
        x = picks["I", 13]
        cells = price(r, k=r.k), tossed_price(r, x), tossed_price(r, x, k=half(r))
        print("%d %s | %s | %.1f | %.4f" % (r.no, r.name, " | ".join("%s, %.1f" % (show(y), y["rounds"]) for y in cells), max(MASS[r.no].values()), added(r, x["test"], x["call"])))
    for r in ADDED:
        MASS[r.no] = {h: mass(r, h) for h in r.honest}
        print("%d %s | G %.1f | %.4f" % (r.no, r.name, max(MASS[r.no].values()), added(r, x["test"], x["call"])))
    first, second = 44 * (267 + 70 + 133 + 5 * 52 + 5 * 71 + 200) + 256 + 70 * 26 + 215 + 32, 44 * (9 * 29 + 10 * 60)
    free = lambda m: comb(2 ** 13 - m, 10) / comb(2 ** 13, 10)
    nodes = sum(2 ** (13 - d) * (free(2 ** d) - free(2 ** (d + 1))) for d in range(13))
    most = sum(min(10, 2 ** (12 - d)) * 2 - min(10, 2 ** (13 - d)) for d in range(13))
    print("9. the wire of specs/glaze-tossed.md: first part %d B, second part %d B and %.2f nodes (at most %d): %.0f B, at most %d; G = 180 gives %.4f"
          % (up(first, 8), up(second, 8), nodes, most, up(first, 8) + up(second, 8) + 48 * nodes, up(first, 8) + up(second, 8) + 48 * most,
             QA * 180 * (24 * 2.0 ** x["test"] + 2.0 ** x["call"])))
