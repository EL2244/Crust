"""How large a block a generator of degree two needs, at second order in the shift.

Run: python3 squares-quadratic.py              prints each figure and asserts it
     python3 squares-quadratic.py --controls   changes one input at a time; each change must break an assertion

A block of H coordinates from m hidden signs keeps Hermite mass at least min(x^6/24, x^4/72), x = alpha H / m. At second
order a block leaks at least (chi / 2) * 4 * mass nats (a heuristic step). One nat over 2^59 passes then sets the least H.
The generator must also send less than the bound in bytes for engines on squares, which caps its signs.
"""
import math
import sys

K = 2816
DECRYPT = {3: 46, 17: 48, 67: 50, 128: 51}       # bits of a party's share of one decryption
IN = dict(cell=114, opened=44, factor=0.93, window=9.0, passes=59, degree=4, room=1.2)
N1, N2 = 1280, 1536
BARE = {"standard key": (0.0080, 0.0424), "lopsided key": (0.0244, 0.0258)}   # bare shift bounds of the parts (squares.py)
RATIOS = [10 ** (i / 20 - 1) for i in range(121)]                           # from 0.1 to 10^5


def shift(t, b, g):
    """The squared length of the rescaled shift at ratios g for the two parts."""
    return sum(x * x * (1 + t / y) * (1 + 1 / y) for x, y in zip(b, g))


def chance(t, b, g):
    return IN["factor"] * math.exp(-IN["window"] * math.sqrt(shift(t, b, g)))


def bound_bits(t, b):
    sign, attempt = IN["cell"] + DECRYPT[t], IN["cell"] + IN["opened"]
    return min(sign * (N1 * math.log2(1 + g1) + N2 * math.log2(1 + g2)) / (2 * K) + attempt / chance(t, b, (g1, g2))
               for g1 in RATIOS for g2 in RATIOS)


def least_block(t, b):
    """The nonce's share alpha is that of the noisier part, which can only lower the mass."""
    sign, attempt, cap = IN["cell"] + DECRYPT[t], IN["cell"] + IN["opened"], bound_bits(t, b)
    best = None
    for g in ((g1, g2) for g1 in RATIOS for g2 in RATIOS):
        signs = (cap - attempt / chance(t, b, g)) / sign
        if signs > 0:
            x = min(g) / (1 + min(g)) / signs
            chi = shift(t, b, g) / (IN["room"] * K)          # shifts that stay inside the bound
            h = IN["passes"] + math.log2(K * chi / 2 * IN["degree"] * min(x ** 6 / 24, x ** 4 / 72))
            if best is None or h < best[0]:
                best = (h, signs)
    return best


WANT = {"standard key": {3: (36.6, 0.89), 17: (37.4, 1.43), 67: (37.4, 2.28), 128: (36.7, 2.96)},
        "lopsided key": {3: (42.3, 1.21), 17: (39.4, 2.02), 67: (36.6, 2.81), 128: (35.4, 3.23)}}


def rows():
    for key, b0 in BARE.items():
        for t in DECRYPT:
            h, s = least_block(t, b0)
            yield f"{key}, {t} signers: log2 of the least block, signs there", (round(h, 1), round(s, 2)), WANT[key][t]


if __name__ == "__main__":
    if "--controls" in sys.argv:
        for name, value in (("passes", 58), ("degree", 6), ("cell", 100), ("factor", 1.0)):
            old, IN[name] = IN[name], value
            broken = sum(got != want for _, got, want in rows())
            IN[name] = old
            print(f"control {name} = {value}: {broken} figures change")
            assert broken > 0
    else:
        for name, got, want in rows():
            print(f"{name}: {got[0]}, {got[1]}")
            assert got == want, (got, want)
