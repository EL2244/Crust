"""Numbers for proofs/atlas-estimates.md and for local pieces in section 8 of proofs/lower-bounds/plain-nonce.md: what it costs if each piece of a nonce wraps alone under a public window.

Run:  python3 wrapped-pieces.py              prints the tables and checks each printed figure
      python3 wrapped-pieces.py --controls   takes 36 signs in a challenge and halves the prices taken from other notes; each check
                                             must then fail

Model. K makers hold short parts of s1, and f of them are corrupt. Each draws its piece of the nonce uniformly on a tile,
opens piece plus c times its part modulo the tile, and passes if the value keeps a margin from the edge. The sum of the
accepted values must pass the verifier's bound on z. The commitment w is rounded in secret, s2 lies in shares of that engine,
and the low bits are tested in public as in the wrapped response, so this test pays once for the margin of c s2. A margin is
the size that one coefficient of the shift reaches with chance 4e-17. For a stock key it is 141, the shift of the bound on boxes
at an error of 2^-64 in bounds/reject.py. The hidden parts of s1 add up, and their deviation forms with that of s2 a pair on the
broken line of proofs/lower-bounds/reject-gauss.md. Boxes are counted exactly. A Leech cell keeps at least its copy scaled by
1 - depth / inradius, at a depth of 8.8 deviations (an eighth more than a box, a high input: part 8 of bounds/plain-nonce.py
gives 8.15 to 8.48 for faces across polynomials at the error of a box), and the sum of such pieces is taken as Gaussian. Whole balls, which do not tile, give the
limit for any tile. The prices and steps of a rounding are those of _roundings.py. An opened piece is priced at a flat 18 bits a
coefficient, up to a bit under the best boxes for two and three makers. Tags and proofs are left out, and masks up to section 6.
These margins come from a lower bound, and a design needs more. On the low bits no party knows the
shift, and a shift past the margin can carry a value across a cut and into the window. This false lift adds a term to the bound
for each attempt (section 9 of plain-nonce.md). Sections 5 to 7 take margins on the low bits that keep this term small or zero.
Section 7 prices a form under a cap with no window on z: the low bits are tested in public, and z is flooded as in Flurry.
"""
import importlib
import re
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, erfc, exp, factorial, log, log2, sqrt
from pathlib import Path

import numpy as np

from _roundings import ENGINES, kilobytes, leaders, nunatak_with_leaders, maker_saves

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short-keys"))
flurry = importlib.import_module("_rows").flurry              # Flurry's widths and budgets

CONTROLS = "--controls" in sys.argv
FIRST, SECOND, BOUND, GAMMA2 = 1280, 1536, 524091, 261888
TAU, PRICE = (36, 0.5) if CONTROLS else (49, 1.0)
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
SECOND_WIDTHS = [2, 2.3, 2.58, 3, 3.5, 4, 5, 6, 7, 8, 10, 12, 14, 16]
STOCK, LEVEL = sqrt(20 / 3), 4e-17
LEECH = 1 / sqrt(0.06577)   # inradius over the deviation of a coordinate, from the cell's second moment (Agrell and Allen, 2023, Table I)
BALL24 = sqrt(26)   # the same for a ball of 24 dimensions, which no tile in blocks of 24 passes; a ball of d dimensions has sqrt(d + 2)
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(x, printed):
    """x, rounded to two significant digits, is the printed figure."""
    return float(f"{x:.1e}") == float(f"{printed:.1e}")


def hard_first(second):
    """The deviation on s1 that forms a hard pair with the given deviation on s2."""
    for (a, b), (c, d) in zip(HARD, HARD[1:]):
        if second <= c:
            return b * (d / b) ** (log(second / a) / log(c / a))


def coefficient(deviation):
    """A symmetric distribution on the integers: sparse ternary, or a mixture of two neighbouring uniform ranges."""
    variance = deviation ** 2
    if variance <= 2 / 3:
        return np.array([variance / 2, 1 - variance, variance / 2])
    size = 1
    while (size + 1) * (size + 2) / 3 < variance - 1e-9:
        size += 1
    low, high = size * (size + 1) / 3, (size + 1) * (size + 2) / 3
    weight = min(1.0, (variance - low) / (high - low))
    masses = np.full(2 * size + 3, weight / (2 * size + 3))
    masses[1:-1] += (1 - weight) / (2 * size + 1)
    return masses


def tails(deviation, terms):
    """Entry b is the chance that a sum of the given number of coefficients has size b or more."""
    masses = np.array([1.0])
    for _ in range(terms):
        masses = np.convolve(masses, coefficient(deviation))
    return 2 * np.cumsum(masses[::-1])[::-1][len(masses) // 2:]


@lru_cache(None)
def margin(deviation, terms=TAU, level=LEVEL):
    return int(np.nonzero(tails(deviation, terms) > level)[0][-1])


def false_lift(deviation, shift):
    """The chance that an attempt which passes the window on the low bits holds a value that crossed a cut, by a union bound."""
    return SECOND * tails(deviation, TAU)[shift + 1:].sum() / (2 * (GAMMA2 - shift))


@lru_cache(None)
def safe_margin(deviation, bits):
    """The least margin on the low bits at which a false lift has chance 2^-bits or less."""
    return next(b for b in range(1, GAMMA2) if false_lift(deviation, b) <= 2.0 ** -bits)


def exact_margin(size):
    """The margin that no shift passes, for coefficients of s2 in [-size, size]."""
    return TAU * size


@lru_cache(None)
def box_loss(makers, shift):
    """ln of the attempts on z for equal boxes of the best width, by inclusion and exclusion as in bounds/reject.py."""
    def at_most(s, m):
        return sum((-1) ** k * comb(makers, k) * comb(s - k * m + makers, makers) for k in range(makers + 1) if s >= k * m)

    def kept(x):
        offset = makers * (x - 1)
        return log(at_most(BOUND + offset, 2 * x) - at_most(-BOUND + offset - 1, 2 * x)) - makers * log(2 * (x + shift))

    low, high = 1, 2 * BOUND
    while high - low > 40:
        a, b = low + (high - low) // 3, high - (high - low) // 3
        low, high = (a, high) if kept(a) < kept(b) else (low, b)
    return -FIRST * max(kept(x) for x in range(low, high + 1, 8))


def refusals(ratio):
    """ln of the attempts that the verifier's bound costs a Gaussian sum of deviation BOUND / ratio."""
    return -FIRST * log(1 - erfc(ratio / sqrt(2)))


def cell_loss(makers, depth, inradius):
    return min(refusals(k / 100) - FIRST * makers * log(1 - depth / (inradius * BOUND / (k / 100) / sqrt(makers) + depth))
               for k in range(250, 650, 2))


def first_loss(tile, makers, part, level=LEVEL, parties=None):
    """With parties given, the makers differ by polynomial, and a whole ball spans only the polynomials of one party."""
    if tile == "box":
        return box_loss(makers, margin(part, TAU, level))
    slanted = 8.8 * margin(STOCK, TAU, level) / margin(STOCK)
    if tile == "whole ball":
        return cell_loss(makers, slanted * sqrt(TAU) * part, sqrt(FIRST * (makers / parties if parties else 1) + 2))
    depth = max(slanted * sqrt(TAU) * part, margin(part, 2 * TAU, level) / sqrt(2))  # the second term is the face on two coordinates
    return cell_loss(makers, depth, LEECH if tile == "Leech" else BALL24)


def low_loss(shift):
    return -SECOND * log(1 - shift / GAMMA2)


def hidden(makers, corrupt, parties):
    """Hidden parts of a polynomial, in the geometric mean over the five polynomials. With parties given, the makers differ by
    polynomial. The coalition takes one polynomial's makers, and at best their other parts spread evenly over the other four."""
    if parties is None:
        return makers - corrupt
    others = makers - corrupt * (5 * makers / parties - 1) / 4
    return ((makers - corrupt) * others ** 4) ** 0.2


def best_split(tile, corrupt, counts, parties=None, second_in_parts=False, level=LEVEL, bits=None):
    """The least attempts over makers and hard pairs, with no step: (attempts, openings of z, makers, width of s2, margin on c s2).
    With bits given, the margin on c s2 is the one at which a false lift has chance 2^-bits."""
    rows = []
    for makers in counts:
        h = hidden(makers, corrupt, parties)
        for second in ([1.41, 1.7] if bits else []) + SECOND_WIDTHS:
            first = first_loss(tile, makers, round(hard_first(second) / sqrt(h), 4), level, parties)
            total = second * sqrt(makers / h) if second_in_parts else second
            shift = safe_margin(round(total, 4), bits) if bits else margin(round(total, 4), TAU, level)
            rows.append((exp(first + low_loss(shift)), exp(first), makers, second, shift))
    return min(rows)


print("1. Margins and controls against bounds/reject.py")
stock = margin(STOCK)
print(f"   stock margin {stock}; boxes on z at 2, 3 and 5 makers: " + ", ".join(f"{exp(box_loss(k, stock)):.3g}" for k in (2, 3, 5)))
check("a stock key has margin 141", stock == 141)
check("boxes at that margin lie within 7% above the bounds 3.8, 20 and 1,600",
      all(b <= exp(box_loss(k, stock)) < 1.07 * b for k, b in ((2, 3.8), (3, 20), (5, 1600))))
check("the test on low bits costs 3.2 attempts at the exact margin and 2.3 at 141",
      near(exp(low_loss(4 * TAU)), 3.2) and near(exp(low_loss(stock)), 2.3))
lifts = {b: log2(false_lift(STOCK, b)) if b < 4 * TAU else None for b in (88, 141, 165, 172, 173, 186)}
print("   log2 of the chance of a false lift, by margin: " + ", ".join(f"{b}: {v:.1f}" if v else f"{b}: none" for b, v in lifts.items()))
check("a margin of 173 gives the 2^-102 of mixed-keys.out, and 2^-128 needs the 186 of plain-nonce.md",
      lifts[173] is not None and round(lifts[173]) == -102 and safe_margin(STOCK, 128) == 186)
check("the margins 141 and 88 give 2^-63 and 2^-27, and 10 million passes at 88 give 2^-4",
      lifts[141] is not None and [round(x) for x in (lifts[141], lifts[88], lifts[88] + log2(1e7))] == [-63, -27, -4])

print("\n2. The price of one rounding of w, kB for one party, at a step near 16 (_roundings.py)")
high_bits, low_full, low_coarse, response = SECOND * 4 / 8e3, SECOND * 23 / 8e3, SECOND * 16 / 8e3, FIRST * 23 / 8e3
for name, choices in ENGINES.items():
    price, step = min(choices, key=lambda choice: abs(choice[1] - 16))
    print(f"   {name}: {price:.3g} at a step of {step:.0f}")
returned = [nunatak_with_leaders(*row) for row in ((2, 19, 15, 6.0), (4, 19, 14, 7.7), (6, 20, 14, 10.8), (8, 17, 14, 15.2))]
print("   the count for leaders, on the whole signer at 3 of 5, 5 of 9, 7 of 13 and 9 of 17: " + ", ".join(f"{x:.0f}" for x in returned))
table = (Path(__file__).resolve().parents[1] / "variants" / "nunatak_leaders_costs.out").read_text()
rows = [float(re.search(name + r" \(.*?\| ([\d.]+),", table)[1]) for name in ("3 of 5", "5 of 9", "7 of 13", "9 of 17")]
check("it returns " + ", ".join(f"{x:.0f}" for x in rows) + " kB of variants/nunatak_leaders_costs.out within 7%",
      all(abs(x / y - 1) < 0.07 for x, y in zip(returned, rows)))
check("roundings cost 2.5, 9.9 and 32 MB on transfers, and 0.34 and 0.87 MB on silent squares",
      all(near(ENGINES[name][0][0], y) for name, y in zip(list(ENGINES)[-5:], (2500, 9900, 32000, 340, 870))))

print("\n3. Attempts for a signature, with no step: tile | stock parts | best split (makers, s2) | makers that differ | s2 in short parts too")
SETTINGS = [("one corrupt", 1, range(2, 6), 5), ("two corrupt, five take part", 2, range(3, 6), 5), ("two corrupt, three sign", 2, [3], None),
            ("8 corrupt of 25", 8, range(9, 26), 25), ("12 corrupt of 25", 12, range(13, 26), 25), ("16 corrupt of 17", 16, [17], None)]
table = {}
for name, corrupt, counts, parties in SETTINGS:
    for tile in ("box", "Leech", "ball of 24", "whole ball"):
        first = first_loss(tile, corrupt + 1, STOCK)
        rows = {"stock": (exp(first + low_loss(stock)), exp(first), corrupt + 1, STOCK, stock), "best": best_split(tile, corrupt, counts),
                "differ": best_split(tile, corrupt, counts, parties), "parts": best_split(tile, corrupt, counts, None, True)}
        table[name, tile] = rows
        print(f"   {name}, {tile} | {rows['stock'][0]:.3g} | {rows['best'][0]:.3g} ({rows['best'][2]}, {rows['best'][3]}) | "
              f"{rows['differ'][0]:.3g} ({rows['differ'][2]}, {rows['differ'][3]}) | {rows['parts'][0]:.3g}")
PRINTED = {"one corrupt": ((9.1, 7.6), (8.4, 7.4), (6.7, 6.0)), "two corrupt, five take part": ((48, 19), (24, 14), (16, 10)),
           "two corrupt, three sign": ((48, 19), (24, 14), (24, 14)), "8 corrupt of 25": ((1.7e8, 5.0e4), (2900, 200), (430, 57)),
           "12 corrupt of 25": ((4.4e13, 3.8e7), (49000, 760), (4400, 190)), "16 corrupt of 17": ((4.5e19, 6.5e10), (3.7e6, 19000), (3.7e6, 19000))}
for name, columns in PRINTED.items():
    shown = [f"{box:.2g} and {leech:.2g}" for box, leech in columns]
    check(f"{name}: boxes and Leech cells take {shown[0]} on stock parts, {shown[1]} at the best split, {shown[2]} if makers differ",
          all(near(table[name, tile][kind][0], printed[i])
              for kind, printed in zip(("stock", "best", "differ"), columns) for i, tile in enumerate(("box", "Leech"))))
shares = {k: first_loss("Leech", k, STOCK) / first_loss("box", k, STOCK) for k in (2, 3, 5, 9, 13, 17)}
print("   ln of the attempts on z, Leech cells over boxes, on stock parts: " + ", ".join(f"{k} makers {x:.3f}" for k, x in shares.items()))
check("Leech cells keep 0.88, 0.70 and 0.59 of the boxes' exponent at 2, 3 and 5 makers, and 0.54 to 0.55 at 9 to 17",
      [round(x, 2) for x in shares.values()] == [0.88, 0.70, 0.59, 0.55, 0.54, 0.54])
ends = {k: [cell_loss(k, stock * x / 9.6, LEECH) / first_loss("box", k, STOCK) for x in (10.6, 11.4)] for k in (3, 9, 17)}  # deviations in bounds/plain-nonce.out, part 7
print("   the same if slanted faces take 10.6 or 11.4 deviations where axis faces take 9.6: " + ", ".join(f"{k} makers {a:.3f} to {b:.3f}" for k, (a, b) in ends.items()))
check("then 0.69 to 0.74 at 3 makers and 0.53 to 0.58 at 9 to 17", [round(x, 2) for x in ends[3] + [ends[17][0], ends[9][1]]] == [0.69, 0.74, 0.53, 0.58])
print("   Leech cells over boxes at 8.48 deviations, the normal limit in part 8 of bounds/plain-nonce.out: "
      + ", ".join(f"{k} makers {cell_loss(k, 8.48 * sqrt(TAU) * STOCK, LEECH) / first_loss('box', k, STOCK):.3f}" for k in (3, 9, 17)))
ball = {second: exp(low_loss(margin(second)) + min(refusals(k / 100) + 17 * 7.75 * hard_first(second) * sqrt(TAU * FIRST * 17) / (BOUND / (k / 100))
                                                   for k in range(250, 650))) for second in SECOND_WIDTHS}
print(f"   17 Gaussian or ball pieces at slope 7.75: {ball[2.58]:.3g} at a stock key, {min(ball.values()):.3g} at the best split")
check("17 whole balls would take 21 attempts at the best split and slope 7.75, and 25 to 50 at the depth of Leech cells",
      near(min(ball.values()), 21) and near(table["16 corrupt of 17", "whole ball"]["best"][0], 25) and abs(table["16 corrupt of 17", "whole ball"]["stock"][0] - 50) < 1)
check("no tile in blocks of 24 takes under 35, 99 and 5,400 attempts beside 8, 12 and 16 corrupt",
      all(near(table[name, "ball of 24"]["differ"][0], printed)
          for name, printed in (("8 corrupt of 25", 35), ("12 corrupt of 25", 99), ("16 corrupt of 17", 5400))))
check("with s2 in short parts too, boxes take 13, 65, 22,000, 650,000 and 2.3e11",
      all(near(table[name, "box"]["parts"][0], printed) for name, printed in (("one corrupt", 13), ("two corrupt, three sign", 65),
          ("8 corrupt of 25", 22000), ("12 corrupt of 25", 650000), ("16 corrupt of 17", 2.3e11))))

print("\n4. Bytes for a signature, kB: roundings, high bits, 16 bits of each low coefficient, and on a pass the rest and the pieces")
piece = FIRST * 18 / 8e3


def sent(row, engine, opened=piece, masks=0):
    """(kB, attempts, rounding) at the best number of places. Among three parties the messages are those of ideas/test-opened/nunatak.md,
    spread evenly. That adder takes one summand from the dealer and one that both others know, so it serves two fixed makers.
    Elsewhere each signer sends a share of each value. Where helpers lead they send only their part of the roundings, and the
    busier role counts. The window gives up the larger of the step and the masks."""
    if engine == "three parties":
        each, on_pass = (2 * high_bits + low_coarse) / 3, (2 * low_full - low_coarse + 2 * opened) / 3
    else:
        each, on_pass = high_bits + low_coarse, low_full - low_coarse + opened
    return cheapest(row, ENGINES[engine], each, on_pass, masks, maker_saves(engine))


def cheapest(row, choices, each, on_pass, masks=0, less=None):
    rows = []
    for price, step in choices:
        attempts = row[1] * exp(low_loss(row[4] + max(step, masks)))
        signer = attempts * (price - (less or 0) + PRICE * each) + row[1] * PRICE * on_pass
        rows.append((signer if less is None else max(signer, attempts * price), attempts, price))
    return min(rows)


def in_turns(row, corrupt, parties):
    """The same on a kinder count for makers that differ. Since A is linear, a party enters only its own polynomials of the nonce
    under a seeded mask, and it opens only these. A leader adds its own to its summand, and f + 1 parties open shares, the leaders
    among them. All take each role in turn. Beside one corrupt these are the three roles of the adder, and the dealer leads."""
    own = row[2] / parties
    entry = 23 * own * FIRST / SECOND * (1 - corrupt / parties)
    if corrupt == 1:
        choices = [(price * 3 / parties + PRICE * kilobytes(entry), step) for price, step in ENGINES["three parties"]]
        return cheapest(row, choices, (2 * high_bits + low_coarse) / parties, (2 * low_full - low_coarse) / parties + own * piece)
    opens = (corrupt + 1) / parties
    return cheapest(row, leaders(corrupt, entry + 28 * corrupt / parties, (2 * corrupt + 1) / parties),
                    opens * (high_bits + low_coarse), opens * (low_full - low_coarse) + own * piece)


def by_roles(row, dealers, others):
    """kB of the busiest party in the first row. The holders of one key part deal, and those of the other take the two further roles,
    each in turns, and s2 lies in one uniform share for each group. The dealer sends 2b + 2 of the adder's 4b + 6 bits (proofs/nunatak.md, section 2.3, with a first digit of two
    places). It tests the low bits, and on a pass it sends its low part and its piece."""
    rows = []
    for more, choice in enumerate(ENGINES["three parties"]):
        mean, attempts, _ = cheapest(row, [choice], (2 * high_bits + low_coarse) / 3, (2 * low_full - low_coarse + 2 * piece) / 3)
        dealer = PRICE * (attempts * kilobytes(30 + 2 * more) + row[1] * (low_full + piece))
        rows.append(max(dealer / dealers, (3 * mean - dealer) / others))
    return min(rows)


ONE, TWO, ALONE, EIGHT, TWELVE, SIXTEEN = (name for name, *_ in SETTINGS)
TURNS, THIRTEEN = "leaders, 8 corrupt, 25 in turns", "leaders, 13 of 25"
FIVE, ALL = "leaders, all five make pieces", "leaders, all 25 sign"                 # where makers differ, all parties make pieces
for name, tile, kind, engine, printed in [
        (ONE, "box", "stock", "three parties", 72), (ONE, "Leech", "stock", "three parties", 61), (ONE, "Leech", "best", "three parties", 57),
        (TWO, "box", "stock", "leaders, 3 of 5", 860), (TWO, "Leech", "stock", "leaders, 3 of 5", 350), (TWO, "Leech", "differ", FIVE, 200),
        (ALONE, "Leech", "stock", "transfers, 3 signers", 49000), (ALONE, "Leech", "best", "silent squares, 3 signers", 5100),
        (EIGHT, "Leech", "differ", TURNS, 1900), (EIGHT, "ball of 24", "differ", TURNS, 1200),
        (TWELVE, "Leech", "differ", ALL, 12000), (TWELVE, "ball of 24", "differ", ALL, 6300),
        (SIXTEEN, "Leech", "best", "transfers, 17 signers", 6.1e8), (SIXTEEN, "Leech", "best", "silent squares, 17 signers", 1.7e7),
        (ONE, "whole ball", "stock", "three parties", 21), (TWO, "whole ball", "stock", "leaders, 3 of 5", 53),
        (ALONE, "whole ball", "best", "silent squares, 3 signers", 960), (EIGHT, "whole ball", "differ", TURNS, 210), (TWELVE, "whole ball", "differ", ALL, 510),
        (SIXTEEN, "whole ball", "best", "silent squares, 17 signers", 22000), (SIXTEEN, "whole ball", "best", "transfers, 17 signers", 800000)]:
    value, attempts, price = sent(table[name, tile][kind], engine)
    print(f"   {name}, {tile}, {kind}, {engine}: {value:.3g} in {attempts:.3g} attempts, rounding {price:.3g}")
    check(f"{name}, {tile}, {kind}, {engine}: {printed:g} kB", near(value, printed))
DIFFER = [(name, corrupt, parties) for name, corrupt, _, parties in SETTINGS if parties]
kinder = {tile: [in_turns(table[name, tile]["differ"], corrupt, parties)[0] for name, corrupt, parties in DIFFER] for tile in ("Leech", "whole ball")}
print("   the kinder count beside 1, 2, 8 and 12 corrupt: " + "; ".join(f"{tile} " + ", ".join(f"{x:.3g}" for x in row) for tile, row in kinder.items()))
check("on the kinder count Leech cells send 36 kB, 0.15, 1.6 and 11 MB", all(near(x, y) for x, y in zip(kinder["Leech"], (36, 150, 1600, 11000))))
check("and whole balls 15 and 40 kB, 0.16 and 0.46 MB", all(near(x, y) for x, y in zip(kinder["whole ball"], (15, 40, 160, 460))))
on_stock = in_turns(table[TWO, "Leech"]["stock"], 2, 5)[0]
print(f"   the same on stock parts that differ by polynomial, Leech cells beside two corrupt: {on_stock:.3g}")
check("on stock parts 0.28 MB beside two", near(on_stock, 280))
roles = {holders: [by_roles(table[ONE, tile][kind], *holders) for tile, kind in (("Leech", "stock"), ("Leech", "best"), ("whole ball", "stock"))]
         for holders in ((1, 2), (2, 3))}
print("   the busiest in the first row, Leech cells on stock parts and on rung 3, then whole balls: "
      + "; ".join(f"{a + b} parties " + ", ".join(f"{x:.3g}" for x in row) for (a, b), row in roles.items()))
check("a lone dealer sends 76 and 70 kB, about a quarter over the means of 61 and 57", near(roles[1, 2][0], 76) and near(roles[1, 2][1], 70))
check("two holders of its part and three of the other send 38 and 35 kB in turns, and 13 on whole balls",
      all(near(x, y) for x, y in zip(roles[2, 3], (38, 35, 13))))

print("\n5. A lasting key: the margin on the low bits at which a false lift has chance 2^-128 in each attempt")
lasting = safe_margin(STOCK, 128)
factor = exp(low_loss(lasting) - low_loss(stock))
safe = {(name, tile): best_split(tile, corrupt, counts, parties, bits=128)
        for name, corrupt, counts, parties in SETTINGS for tile in ("box", "Leech", "whole ball")}
ratios = {tile: [safe[name, tile][0] / table[name, tile]["differ"][0] for name, *_ in SETTINGS] for tile in ("box", "Leech")}
print(f"   stock margin {lasting}, attempts times {factor:.2f} on stock parts; on rung 3, by setting: "
      + "; ".join(f"{tile} " + ", ".join(f"{x:.2f}" for x in row) for tile, row in ratios.items()))
check("attempts grow 1.3 times on stock parts, and on rung 3 from 1.3 times to 4 on Leech cells and 6 on boxes",
      near(factor, 1.3) and near(min(map(min, ratios.values())), 1.3) and (round(max(ratios["Leech"])), round(max(ratios["box"]))) == (4, 6))
balls = [sent(safe[name, "whole ball"], engine)[0] for name, engine in ((EIGHT, TURNS), (TWELVE, ALL))]
print("   whole balls beside 8 and 12 corrupt: " + ", ".join(f"{x:.3g} kB" for x in balls))
check("whole balls would send 0.27 and 0.69 MB beside 8 and 12 corrupt", near(balls[0], 270) and near(balls[1], 690))


CORES = ((8, range(9, 14), 17 / 25, 20, TURNS), (12, range(13, 19), 1, 29, ALL))   # makers, share of the work, full adders for f + 1 dithers


def on_cores(corrupt, counts, share, dithers, engine, level=LEVEL, bits=None, kinder=False):
    """(kB, attempts) for Leech cells on cores that serve until the windows on z pass (mixed-tests.py, part 8). An attempt opens w
    less the core to ten bits, adds, and opens w1. Refused windows and the hints that the coarse opening takes cost nothing.
    All 25 make pieces and lead in turns, and a core holds no maker's term, so it costs a rounding less the maker's 23 bits.
    On the kinder count f + 1 parties open all values in turns, the others enter their own polynomials of the nonce, and each
    party opens only its own polynomials of a piece."""
    opens = (corrupt + 1) / 25 if kinder else 1
    rows = []
    for makers in counts:
        h = hidden(makers, corrupt, 25)
        use = PRICE * SECOND * (23 * makers / 25 * FIRST / SECOND * (1 - opens) + (10 + 4) * opens + share * (5 + dithers)) / 8e3
        for second in SECOND_WIDTHS:
            first = exp(first_loss("Leech", makers, round(hard_first(second) / sqrt(h), 4), level))
            kept = safe_margin(second, bits) if bits else margin(second, TAU, level)
            for price, step in ENGINES[engine]:
                low = exp(low_loss(kept + step))
                rows.append((low * (first * use + price - PRICE * SECOND * 23 / 8e3 + PRICE * low_coarse * opens)
                             + PRICE * piece * (makers / 25 if kinder else 1), low * first))
    return min(rows)


def at_line(setting, safe, kinder=False):
    """The same for Q signatures, where Q times the attempts is 2^44. If safe, false lifts add 2^-64 over these signatures."""
    signatures = 38.0
    for _ in range(3):
        found = on_cores(*setting, LEVEL * 2.0 ** round(64 - signatures), round(66 + signatures) if safe else None, kinder)
        signatures = 44 - log2(found[1])
    return found[0]


again = [on_cores(*setting)[0] for setting in CORES]
line = [at_line(setting, safe) for safe in (False, True) for setting in CORES]
print("   Leech cells on reused cores beside 8 and 12 corrupt: " + ", ".join(f"{x:.3g} kB" for x in again))
print("   the same at 2^44 attempts, on the bound's margins and then on a margin for false lifts: " + ", ".join(f"{x:.3g} kB" for x in line))
check("on reused cores Leech cells would still send 0.52 and 2.4 MB", near(again[0], 520) and near(again[1], 2400))
check("at 2^44 attempts they would send 0.24 and 0.76 MB, or 0.45 and 1.8 MB on a margin for false lifts",
      all(near(x, y) for x, y in zip(line, (240, 760, 450, 1800))))
less = [on_cores(*setting, kinder=True)[0] for setting in CORES] + [at_line(setting, safe, True) for safe in (False, True) for setting in CORES]
print("   the six on the kinder count: " + ", ".join(f"{x:.3g} kB" for x in less))
check("the kinder count takes up to an eighth off these, which leaves 0.45 and 2.3 MB for the first two",
      0.12 < max(1 - x / y for x, y in zip(less, again + line)) < 0.13 and near(less[0], 450) and near(less[1], 2300))

print("\n6. A cap of 2^30: boxes at statistical distance 2^-30 for each response, stock parts, with the verifier's check")
stock_tail = tails(STOCK, TAU) / 2


def box_error(makers, shift, error):
    """The lower bound of bounds/reject.py, section 6 (d): equal real widths at the bound plus the number of makers."""
    def kept(x):
        cdf = lambda s: sum((-1) ** k * comb(makers, k) * (s - k) ** makers for k in range(makers + 1) if s > k) / factorial(makers)
        r = Fraction(BOUND + makers) / (2 * Fraction(x))
        return makers * log(x / (x + shift)) + log(cdf(Fraction(makers, 2) + r) - cdf(Fraction(makers, 2) - r))
    low, high = 1.0, 2.0 * BOUND
    for _ in range(60):
        a, b = low + (high - low) / 3, high - (high - low) / 3
        low, high = (a, high) if kept(a) < kept(b) else (low, b)
    return exp(-FIRST * kept(low)) * (1 - 4 * error * makers * (1 + 1 / stock_tail[shift]))


capped = {k: max((box_error(k, b, 2.0 ** -30), b) for b in range(60, 110)) for k in (2, 3, 5)}
print("   " + ", ".join(f"{k} makers: {v:.3g} at shift {b}" for k, (v, b) in capped.items()))
check("at least 2.3, 6.6 and 110 attempts on z at 2, 3 and 5 makers", all(p <= capped[k][0] < 1.06 * p for k, p in ((2, 2.3), (3, 6.6), (5, 110))))
check("the same code gives the bounds 3.8, 20 and 1,600 at 2^-64",
      all(p <= box_error(k, 141, 2.0 ** -64) < 1.03 * p for k, p in ((2, 3.8), (3, 20), (5, 1600))))
loose = LEVEL * 2.0 ** 34
shift, low = margin(STOCK, TAU, loose), safe_margin(STOCK, 100)
print(f"   stock margin {shift} on a piece and {low} on the low bits, which then take {exp(low_loss(low)):.3g} attempts")
check("a margin of 88 on a piece, and of 172 on the low bits at 2^-100 for each attempt", (shift, low) == (88, 172))
wrapped, kind_cap = {}, {}
for (name, corrupt, counts, parties), engine, printed in zip(
        SETTINGS[:2] + SETTINGS[3:], ("three parties", "leaders, 3 of 5", TURNS, ALL, "silent squares, 17 signers"),
        ((46, 46, 49), (160, 190, 320), (1200,), (6200,), (4.3e6,))):
    rows = [best_split("Leech", corrupt, *(([2], None) if engine == "three parties" else (counts, parties)), level=loose, bits=100)]
    if parties:
        kind_cap[name] = in_turns(best_split("Leech", corrupt, counts, parties, level=loose, bits=100), corrupt, parties)[0]
    if corrupt < 3:
        rows += [(0, exp(first_loss("Leech", corrupt + 1, STOCK, loose)), 0, 0, low), (0, capped[corrupt + 1][0], 0, 0, low)]
    found = wrapped[name] = [sent(row, FIVE if (name, place) == (TWO, 0) else engine) for place, row in enumerate(rows)]
    print(f"   {name}: Leech cells on rung 3, then on stock parts, then boxes: " + ", ".join(f"{x[0]:.3g} kB in {x[1]:.3g}" for x in found))
    check(f"{name}, wrapped pieces under a cap: " + ", ".join(f"{x:g}" for x in printed) + " kB", all(near(x[0], y) for x, y in zip(found, printed)))
TRIES, RAMP, FITS = map(float, re.search(r"17 of 25 \| 0.0427; 4.9375 \| ([\d.]+); (\d+) \| \d+, ([\d.]+)", (Path(__file__).resolve().parents[1] / "variants" / "rime_wider_costs.out").read_text()).groups())
LASTING = {ONE: 15, TWO: 35, EIGHT: RAMP, TWELVE: 1370, SIXTEEN: 3440}
lose = [min(wrapped[name])[0] / price for name, price in LASTING.items()]
print("   the least of these over the lasting design: " + ", ".join(f"{x:.3g}" for x in lose))
check("wrapped pieces lose by a factor of three or more in each row", 3 <= min(lose) < 3.2)
kind_cap[ONE] = min(kind_cap[ONE], by_roles((0, exp(first_loss("Leech", 2, STOCK, loose)), 2, STOCK, low), 2, 3))
print("   on the kinder count: " + ", ".join(f"{x:.3g} kB, {x / LASTING[name]:.3g} times" for name, x in kind_cap.items()))
check("on the kinder count they send 28 kB in the first row, and lose by about two or more",
      near(kind_cap[ONE], 28) and near(min(x / LASTING[name] for name, x in kind_cap.items()), 1.9))
capped_cores = [on_cores(*setting, loose, 100)[0] for setting in CORES]
print("   on reused cores beside 8 and 12 corrupt: " + ", ".join(f"{x:.3g} kB" for x in capped_cores))
check("on reused cores they would send 0.35 and 1.4 MB, about level with packed and helped Moulin", near(capped_cores[0], 350) and near(capped_cores[1], 1400))

print("\n7. A cap: public low bits, and z flooded under masks. Each signer, or each of f + 1 leaders, adds a ternary mask to w.")
MASKS = {"leaders, 3 of 5": 3 * 3 / 2, TURNS: 9 * 3 / 2, THIRTEEN: 13 * 3 / 2}         # masks and dithers at each end, by test T1
exact, short, narrow = exact_margin(4), safe_margin(STOCK, 89), exact_margin(3)
print(f"   margins: exact {exact}; {short} at 2^-89 for each attempt, which is 2^-64 over 2^25 attempts; exact {narrow} for s2 in [-3, 3]")
check("the margins are 196, 165 and 147", (exact, short, narrow) == (196, 165, 147))
flooded = {}
for name, signers, engine, printed in [(ONE, 0, "three parties", (25, 22)), (TWO, 0, "leaders, 3 of 5", (58, 49)), (EIGHT, 0, TURNS, (120, 97)),
                                       (TWELVE, 0, THIRTEEN, (210, 170)), (SIXTEEN, 17, "silent squares, 17 signers", (3100, 2600)),
                                       (SIXTEEN, 17, "transfers, 17 signers", (110000, 95000))]:
    found = flooded[engine] = [sent((0, 1 / (1 - erfc(BOUND / 124000 / sqrt(2))) ** FIRST, 0, 0, m + signers), engine, response, MASKS.get(engine, 0))
                               for m in (exact, short, narrow)]
    print(f"   {name}, {engine}: " + ", ".join(f"{value:.3g} kB in {attempts:.3g} attempts" for value, attempts, _ in found))
    check(f"{name}, {engine}: {printed[0]:g} kB at the exact margin and {printed[1]:g} at the shorter one", all(near(x[0], y) for x, y in zip(found, printed)))
spread = lambda values: (min(values), max(values))
counts = spread([row[0][1] for row in flooded.values()])
saved = [spread([1 - row[i][0] / row[0][0] for row in flooded.values()]) for i in (1, 2)]
print(f"   attempts at the exact margin {counts[0]:.2f} to {counts[1]:.2f}; bytes saved {saved[0][0]:.2f} to {saved[0][1]:.2f} at the shorter margin, "
      f"{saved[1][0]:.2f} to {saved[1][1]:.2f} on the narrower s2")
fewer = spread([row[1][1] for row in flooded.values()])
check("3.4 to 3.8 attempts, or 2.8 to 3.1 at the shorter margin", all(abs(x - y) < 0.06 for x, y in zip(counts + fewer, (3.4, 3.8, 2.8, 3.1))))
check("115 kB beside 8 corrupt", round(flooded[TURNS][0][0]) == 115)
check("the narrower s2 saves a fifth to a quarter", (round(saved[1][0], 2), round(saved[1][1], 2)) == (0.20, 0.25))
def first_on_cores(share, dithers, engine, kept):
    """The first form on cores whose low part opens in three blocks, of which only the opened ones are spent. A core holds no maker's
    term. Where helpers lead, a helper sends its gates and its whole price for a core, and the busier role counts."""
    verify, gates, less, rows = 1 / (1 - erfc(BOUND / 124000 / sqrt(2))) ** FIRST, PRICE * SECOND * share * (6 + dithers) / 8e3, maker_saves(engine), []
    for price, step in ENGINES[engine]:
        passes = exp(-low_loss(kept + max(step, MASKS[engine])))
        spent = (1 + passes ** (1 / 3) + passes ** (2 / 3)) / 3
        core = price - (less or 0) - PRICE * SECOND * 23 / 8e3
        signer = verify / passes * (gates + PRICE * SECOND * (11 + 4) / 8e3 + spent * (core + PRICE * low_coarse)) + verify * PRICE * (low_full - low_coarse + response)
        rows.append(signer if less is None else max(signer, verify / passes * (gates + spent * price)))
    return min(rows)


blocks = [first_on_cores(*setting[2:4], engine, kept) for setting, engine in zip(CORES, (TURNS, THIRTEEN)) for kept in (exact, short)]   # beside twelve, 13 sign and 12 lead
print("   on cores in three blocks beside 8 and 12 corrupt, at both margins: " + ", ".join(f"{x:.3g} kB" for x in blocks))
check("on cores the first form would send 92 (80) kB beside eight and 0.17 (0.15) MB beside twelve",
      all(abs(x / y - 1) < 0.02 for x, y in zip(blocks, (92, 80, 168, 146))))
wider = 2 if CONTROLS else 1                                                        # masks of f + 1 leaders, at each end of the window
factors = [exp(low_loss(base + wider * ends) - low_loss(base + step)) for base, ends, step in ((141, 9 * 36 / 2, 0), (exact, 9 * 9 / 2, MASKS[TURNS]), (exact, 13 * 9 / 2, MASKS[THIRTEEN]))]
print("   masks multiply the attempts by " + ", ".join(f"{x:.2f}" for x in factors) + ": nine of range 36, then nine and 13 drawn like the key")
check("2.6 for masks of range 36, and up to a fifth and a quarter more for masks drawn like the key",
      near(factors[0], 2.6) and 1.15 < factors[1] < 1.2 and 1.24 < factors[2] < 1.28)
row, left = flurry(25), 7.5 if CONTROLS else 6
wide = sqrt(sum(x * x for x in row["y1"])) * 12.8
longer = wide ** 2 * (1 / left ** 2 - 1 / (12.8 ** 2 * 50)) / row["B"][6]           # s1 is spent down to the width at which Flurry stops on s2
ratios = [(124000 / hard_first(second)) ** 2 / min((124000 / 7.2) ** 2, (24500 / 1.4) ** 2) for second in ((3.5, 3) if CONTROLS else (2.58, 2))]
budget = lambda first, second: min((first / 7.2) ** 2, (second / 1.4) ** 2)
sets = budget(124000, 24500) / budget(117000, 22000)                                # Whiteout's wide set over its narrow one
print(f"   budget over Flurry's on rung 2: {longer:.3g}; over Whiteout's on rung 3: {ratios[0]:.2g}, or {ratios[1]:.2g} for s2 in [-3, 3]")
check("the budget is about 80 times Flurry's", near(longer, 81))
check("eight times that of Whiteout's wide set, nine times that of its narrow one, and about half of that on the narrower s2",
      near(ratios[0], 7.8) and near(ratios[0] * sets, 9.4) and 0.45 < ratios[1] / ratios[0] < 0.5)
check("the rule for budgets returns the 5.9 and 4.9 million equations of the two sets (specs/whiteout.md), as a ratio within 1%",
      abs(sets * (1.1 if CONTROLS else 1) / (5.9 / 4.9) - 1) < 0.01)

print("\n8. What a cap may save the designs of the last column")
moulin = PRICE * 3440 * 1.32 / 1.60                                                 # capped-joint-nonce.py, a cap of 2^20
ramp = [(TRIES * FITS) ** keep / FITS for keep in ((1, 1) if CONTROLS else (1 / 2, 2 / 3))]   # FITS: the share of the sums that verify
print(f"   unaided Moulin {moulin:.0f} kB; Rime on a ramp {ramp[0]:.1f} to {ramp[1]:.1f} attempts, {RAMP * ramp[0] / TRIES:.0f} to {RAMP * ramp[1] / TRIES:.0f} kB by scaling")
check("unaided Moulin falls to 2.8 MB", near(moulin, 2800))
check("the ramp takes 8 to 15 attempts, for under half of the bytes of the first form",
      (round(ramp[0]), round(ramp[1])) == (8, 15) and RAMP * ramp[1] / TRIES < flooded[TURNS][0][0] / 2)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
