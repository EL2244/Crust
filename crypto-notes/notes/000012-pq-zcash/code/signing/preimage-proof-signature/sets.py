"""Parameter sets of the preimage-proof signature: round errors, positions, sizes and hash calls,
the generic attacks of Section 5, and the inverter's costs.

A word has 64 bits. A hash call takes `room` bytes besides its tweak. Messages are cut at whole words.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Fr
from math import ceil, comb, log2, pi, sqrt


@dataclass(frozen=True)
class Set:
    name: str
    t: int                      # opened columns, each among 64
    g: dict                     # grinding bits by kind of round
    n: int = 256                # digest bits
    room: int = 96              # input bytes of a call
    e: int = 2                  # degree of E over K
    tests: tuple = (3, 3, 1)    # degrees over K of the fields of the rows D
    mu: int = 192               # bits of mu
    rows: int = 16
    data: int = 8
    zone: int = 10
    rounds: tuple = (6, 7, 7, 6, 4)  # rounds in steps 2, 3, 5, 6 and 7
    linear: int = 4             # linear constraints, packed in E
    squeezes: int = 2

    k = property(lambda s: s.t + 1 + s.data + s.zone)
    N = property(lambda s: 64 * s.t)
    column = property(lambda s: s.rows + s.e + sum(s.tests))   # words
    block = property(lambda s: (s.room - s.n // 8) // 8)       # words beside a digest
    leaf = property(lambda s: 1 + ceil((s.column - s.room // 8) / s.block))
    two = property(lambda s: sum(s.rounds) - s.rounds[3] + 1)  # rounds with two roots, lambda included
    cap = property(lambda s: ceil(s.t / ((s.room - s.n // 8) // (s.n // 8))))
    first = property(lambda s: sum(s.tests) * s.k + 1)         # words, with the nonce
    last = property(lambda s: s.e * (s.k + s.data) + 1)
    middle = property(lambda s: s.two + s.rounds[3] + 1)
    chain = property(lambda s: 1 + s.cap + ceil(s.first / s.block) + s.middle + ceil(s.last / s.block))
    verify = property(lambda s: (s.leaf + 4) * s.t + s.chain + s.squeezes)
    positions = property(lambda s: (64 * s.leaf + 36) * s.t + s.chain)
    classes = property(lambda s: s.leaf + 4 + s.chain)

    def errors(s):
        """Density of the bad set of each kind of round, with its grinding."""
        E = 2**(64 * s.e)
        degree = Fr(comb(s.N, s.k + 1))
        for d in s.tests:
            degree *= Fr(ceil((s.rows + s.e) / d), 2**(64 * d))
        q, r = divmod(s.k - 1, s.t)
        columns = Fr(q**(s.t - r) * (q + 1)**r, 64**s.t) + Fr(len(s.tests), 2**s.mu)
        raw = {"gamma": degree, "tau": Fr(2**s.rounds[0] - 1, E), "two": Fr(2, E),
               "theta": Fr(2 + s.linear, E), "switch": Fr(1, E), "last": max(columns, Fr(s.data - 1, E))}
        return {key: x / 2**s.g.get(key, 0) for key, x in raw.items()}

    def tries(s):
        g = s.g
        return 2**g["tau"] + s.two * 2**g["two"] + 2**g["theta"] + s.rounds[3] * 2**g["switch"] + 2**g["last"]

    def reply(s):
        words = s.first + (s.two + 1) * (2 * s.e + 1) + s.rounds[3] * (s.e + 1) + s.last
        return 8 * words + s.t * (12 * s.n // 8 + 8 * s.rows)

    def mask_calls(s, cell):
        """Calls for one pass over the masks, column by column, at `cell` words a call."""
        return (s.k - s.data) * ceil(s.column / cell) + s.data * ceil((s.column - s.rows) / cell)

    def sign(s, cell):
        """Mean calls of one run that draws each mask once: commit, rebuild, chain, nonces, masks."""
        trees = (64 * s.leaf + 36 + 8 * s.leaf + 3) * s.t
        return trees + s.chain - (s.middle + 2) + s.squeezes + s.tries() + 1 + s.mask_calls(cell)


def grind(tau, two, theta, switch, last):
    return dict(tau=tau, two=two, theta=theta, switch=switch, last=last)


L = lambda x: log2(x.numerator) - log2(x.denominator)
P1 = Set("default", 23, grind(9, 3, 5, 3, 10))
PD = Set("PD", 35, grind(6, 1, 3, 0, 5), n=352, room=160, e=3, tests=(5, 5), mu=256, zone=15)
P2 = Set("P2", 47, grind(0, 0, 0, 0, 8), n=392, room=160, e=5, tests=(13,), mu=320, rows=32, data=16,
         zone=15, rounds=(7, 8, 9, 6, 5), linear=5, squeezes=4)
TIGHT = replace(P1, name="tighter", t=24, g=grind(10, 5, 7, 4, 8))
SETS = [P1, replace(P1, name="t = 24", t=24), replace(P1, name="t = 26", t=26), TIGHT,
        replace(P1, name="tighter, t = 23", g=grind(10, 5, 7, 4, 12)),
        PD, replace(PD, name="PD, tighter", g=grind(9, 4, 6, 3, 8)),
        P2, replace(P2, name="P2, tighter", t=48, g=grind(0, 0, 0, 0, 7))]


def attack(s):
    """Classical cost of forging at lambda with b collisions in earlier rounds, and the best b."""
    bits = 64 * s.e
    prices = sorted([s.g["switch"]] * s.rounds[3] + [s.g["two"]] * (s.two - 1))
    best = None
    for b in range(len(prices) + 1):
        split = min(2**b, bits - 1)       # quadratics that can be made to split
        roots = 2 * split + (2**b - split)
        cost = sum(sqrt(pi / 2) * 2**((s.n + g) / 2) for g in prices[:b]) + 2.0**(bits + s.g["two"]) / roots
        best = min(best or (cost, b), (cost, b))
    return best


def karatsuba(n):
    return n * n + (n - 1)**2 if n <= 4 else 3 * karatsuba(n // 2) + 4 * n - 4


if __name__ == "__main__":
    print("log2 of the round errors")
    print(f"{'':18}" + "".join(f"{x:>9}" for x in ("gamma", "tau", "two", "theta", "switch", "last", "eps")))
    for s in SETS:
        er = s.errors()
        print(f"{s.name:18}" + "".join(f"{L(x):9.2f}" for x in (*er.values(), max(er.values()))))
        # challenge bits available in steps 0 and 9, and one call for each middle message
        out = s.n * (1 + s.squeezes // 2)
        assert 64 * sum(s.tests) <= out and 64 * s.e + s.mu + 6 * s.t + s.g["last"] <= out
        assert 64 * s.e + max(s.g[x] for x in ("tau", "two", "theta", "switch")) <= s.n
        assert 2 * s.e + 1 <= s.block and log2(s.N * s.column * 64 + 8 * s.reply()) < 24

    print("eps at the default grinding:", *(f"t = {t} {L(max(replace(P1, t=t).errors().values())):.1f};" for t in (18, 22, 23, 27, 28, 30)))
    most = grind(12, 12, 12, 12, 12)
    print("eps with 12 bits in every round:", *(f"t = {t} {L(max(replace(P1, t=t, g=most).errors().values())):.1f};" for t in (18, 22, 23, 27, 28, 30)))
    print("challenge bits of steps 0 and 9, and of a state with its squeezes:",
          *(f"{s.name} {64 * sum(s.tests)}, {64 * s.e + s.mu + 6 * s.t + s.g['last']}, {s.n * (1 + s.squeezes // 2)};" for s in (P1, PD, P2)))

    print("\ncounts; signing draws each mask once, from cells of whole words of a digest")
    print(f"{'':18}" + "".join(f"{x:>9}" for x in
                               ("t", "k'", "N_pos", "h", "verify", "bytes", "tries", "masks", "sign")))
    for s in SETS:
        cell = s.n // 64
        print(f"{s.name:18}" + "".join(f"{x:9}" for x in (
            s.t, s.k, s.positions, s.classes, s.verify, s.reply(), s.tries(), s.mask_calls(cell), s.sign(cell))))
    parts = ceil(P1.first / P1.block), P1.middle, ceil(P1.last / P1.block)
    print("calls above the statement's at t = 23, for R, the rounds and Y:", *parts, "; in all", sum(parts))
    print("mask calls at t = 23 with cells of 64 and of 32 bytes:", P1.mask_calls(8), P1.mask_calls(4))
    print("more calls to sign than the default set:", *(f"{s.name} {s.sign(4) - P1.sign(4)};" for s in SETS[3:5]))

    print("\nforging with collisions: log2 of the cost at lambda alone, at the best number b of collisions, b,")
    print("and the cost at the last challenge")
    for s in (P1, TIGHT, PD, P2):
        cost, b = attack(s)
        print(f"{s.name:18}{64 * s.e + s.g['two'] - 1:9.1f}{log2(cost):9.1f}{b:9}{-L(s.errors()['last']):9.1f}")

    print("\nunits (one query, or 2^13 gates) to simulate a run and, at a corruption, to fill it in")
    mul = karatsuba(64) + 4 * 63 + 3 * (64 + 32)   # product in K, reduction, three memory accesses
    const = 8 * (64 + 32) + 7 * 64 + 2 * (64 + 32)  # product by a constant of K, from byte tables
    print("gates for a product in K, and for one by a tabulated constant:", mul, const)
    for s in (P1, SETS[2], PD, P2):
        trace = s.rows * s.data / 128               # size of the trace, against BLAKE3's
        emul = {2: 3, 3: 6, 5: 13}[s.e] * mul       # product in E, by Karatsuba's method
        econst = s.e**2 * const                     # product by a tabulated element of E
        queries = s.positions + 1.4 * s.tries() + s.mask_calls(s.n // 64)
        table = s.positions * (8 * s.room + 58 + s.n + 110)
        # The simulator does the verifier's field work (928 products and 1,088 sums of eight, in
        # tests.out of the signature's page), computes c_k and A, and solves the opened columns.
        verifier = trace * ((928 + 8 * 1088) * emul + 64 * 60 * s.e * const) + 64 * 3 * s.data * emul
        openings = s.t * (s.k * (s.column - s.rows) + s.rows * s.column) * mul
        # Filling in reruns steps 2 to 6 on the trace: 11,000 products, 40,000 products by a challenge
        # or an entry of eq(rho), 100 tables, and 64 x 64 products in step 6. It interpolates the rows
        # and evaluates them by additive FFTs on each stratum.
        rounds = trace * (11000 * emul + 40000 * econst + 100 * 2048 * s.e * 64 * s.e + 4096 * s.e * mul)
        rows = s.rows * (s.t + 1)**2 * mul + s.column * s.t * 32 * 7 * const
        simulate = queries + (verifier + openings + table) / 2**13
        fill = simulate + (rounds + rows + table) / 2**13
        print(f"{s.name:18} simulate 2^{log2(simulate):.1f}, with filling in 2^{log2(fill):.1f}")

    router = lambda a, n: (9 * a + n + 110) / 2**13
    print("\nmerged inverter: c_B =", round(1 + router(826, 256) + router(1088 + 58, 512), 2),
          "; core's calls 2^%.2f" % log2(2**83 + 2 * 2**77 + 2**40))
