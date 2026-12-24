#!/usr/bin/env python3
"""Random bits that the solvers of the engine's theorem draw in Lean, for unaided Moulin on the lattice engine.

Run: python3 solver_draws.py
It serves the heads of lean/MoulinUnaided/Statement/Joined.lean, JoinedDraw.lean and ReleasedJoined.lean, lean/GUIDE-moulin.md and
ideas/methods/formal-methods.md. Each line below follows one draw of the Lean definition that it names (lean/Moulin/Engine and
lean/MoulinUnaided/Statement/Prep.lean, Outputs.lean). A uniform value on N points counts log2 N bits and a draw from a table 128 bits.
Exact discrete Gaussians have no length in bits and are counted as values. Answers of oracles follow the adversary's calls and are left out.
This is a count of draws, and of the entries of lists that run over all memberships. It bounds neither arithmetic nor storage.
The table draws are compared with the count of the written proof. Tosses and final calls have no second count.
"""
from math import lgamma, log, log2

import engine_figures
from _moulin import P, Q as q, SETS

E = engine_figures.constants()
N, TABLE = E["n"], 128
p0, p1, p2, p3 = E["p"]
FP, FQ, BIG, KEY, LOW = log2(P), log2(q), log2(p0 * p1 * p2 * p3), log2(p0 * p1 * p2), log2(p1 * p2)
F = 3 * FP                                         # the cubic extension field
CTS, PAIRS = E["rows"], E["pairs"]                 # Fin 176, Fin 192
lg = lambda x: f"2^{log2(x):.2f}"


def weights(i, last):
    """Sampler.weights: the number of table draws in one wide value."""
    return i + (last != 0)


def secrets():
    """Coefficients that secrets draws. Part.rk and Relation.ua have six entries for each membership, and all but the party's own are pure 0."""
    listed = 6 * (N // 16)
    parts = 3 * N + listed + 42 * (N // 128)                   # sk, uk, ck; rk; cn
    relations = listed + 32 * (N // 16) + N + 42 * (N // 128)  # ua; ub; ca; cb
    return parts + relations


def party():
    """One run of drawn and Scene.party with no toss: Gaussian values with their table draws, and uniform bits."""
    s = secrets()
    gauss = [("secrets, small", s, 1), ("nz", CTS * N, weights(16, 9062201101803)), ("e0, e1", 2 * N, 1),
             ("ym", 256, weights(21, 182778553957199204)), ("ym", 256, weights(5, 5778)), ("ym", 256, weights(6, 0)),
             ("ga of drawn", 24, weights(51, 0)), ("wide masks of drawLoose", 1301, weights(13, 0)),
             ("ga of front", 2 * N, weights(13, 28143753123)), ("pm", PAIRS * N, weights(45, 0)),
             ("secrets, masks", s, weights(3, 0)), ("ga of back", 2 * N, weights(15, 881438214802))]
    uniform = (24 * log2(2 * E["hL"]) + 36 * (N // 128) * BIG + 127 * (5895 + 6) * FP + 127 * 1301 * FQ   # cu, u and drawLoose
               + PAIRS * N * FP + 2 * N * log2(2 * E["hK"]))                                              # u of front, cu of back
    return gauss, uniform


def toss():
    """One value of Coins. Each old party draws three whole values, in front, middle and back."""
    columns = CTS + 4 + 2 * 128 * 6 + 32
    return 256 * columns * N * 2, 12 * 256 * BIG + 3 * (PAIRS * N + 2**21) * FP, lgamma(129) / log(2) + 32


AUTH, FOURTH = (2 * 982 + 1) * F, 6 * 5895 * FP    # Auth; Coin, the toss that tests a dealing


def dither(name):
    (a, b) = SETS[name]["dither"]
    return (1280 * weights(*a) + 1536 * weights(*b)) * TABLE


def extra(name):
    """Extra.law, which each final call draws whole: dithers for 129 ranks and 32 attempts, and uniform values."""
    pads = 32 * 2816 * FP + 1280 * FQ
    return 129 * 32 * dither(name), 127 * AUTH + 127 * 1301 * FQ + 129 * pads


def final_batch(name, by_functionality):
    """redrawn (Batch.law and Extra.law) or handed (dithers and Extra.law)."""
    bits = sum(extra(name)) + 32 * dither(name)
    if by_functionality:
        block, coin = 11264 * (1 + 14 + 7), 12 * 46 + 124
        bits += 8 * (block + 4 * (coin + FP)) + AUTH + 982 * F + 32 * (768 * FP + (256 + 2 + 1 + 429) * F)
    return bits


def final_key():
    """redrawn in a session that deals: Keying.law on Stock.key and a MAC key, or on a uniform Auth in a resharing, and Extra.law."""
    return sum(extra("small")) + max(2816 * log2(9) + F, AUTH) + (21 + 12) * FP + 1536 * 20 + (982 + 7 + 4 + 1 + 512) * F


def once(members):
    """crs and trapdoor: bits of the string, and exact values of the trapdoors."""
    return (CTS + 2) * N * BIG + 2 * N * LOW + (36 + members * 32 * 6) * (N // 16) * LOW, members * 32 * 12 * (N // 16)


def target():
    """An upper bound for the one run that holds the challenge (samples, flat twice and Scene.formed): uniform bits and exact values."""
    fields = (6 + 32) * (N // 16) * LOW + N * LOW + 42 * 128 * LOW + N * KEY + 36 * 128 * BIG       # Field.line
    fields += CTS * N * BIG + 2 * N * KEY + 42 * 128 * BIG + PAIRS * N * BIG                        # ct, ka, kb, cm, x
    fields += ((6 + 32) * (N // 16) + 2 * N + (42 + 36) * 128) * BIG + (4 * N + 6 * (N // 16) + 42 * 128) * BIG   # tau, z
    groups = ((CTS * N, 3), (4 * N, 4), (44 * (N // 16), 2), (2 * N + 84 * 128, 1))                 # hidden: values, hints
    rows = 2 * N + 3 * 256 + PAIRS * N + 24 + 2 * N + 44 * (N // 16) + 2 * N + 84 * 128 + 2 * N      # Hidden.hint
    return 2 * fields + CTS * N * FP + 24 * log2(2 * E["hL"]), (CTS + 4) * N + sum(n * (2 + h) for n, h in groups) + 2 * rows


if __name__ == "__main__":
    gauss, uniform = party()
    draws, values = sum(n * d for _, n, d in gauss), sum(n for _, n, _ in gauss)
    small, chains = next(r[1:3] for r in engine_figures.figures(E) if r[0].startswith("small values"))
    assert draws - 1301 * 13 == small + chains, "control: the proof's count of table draws"
    print(f"control: {draws - 1301 * 13:,} table draws beside the wide masks of a dealing, as engine_figures.py counts them for the proof")
    own, one = draws * TABLE + uniform, sum(toss())
    print(f"a party's own draws: {draws:,} from tables and {lg(uniform)} uniform bits, {lg(own)} bits; "
          + ", ".join(f"{name} {lg(n * d * TABLE)}" for name, n, d in gauss if name in ("pm", "nz")))
    print(f"one toss: {lg(one)} bits ({', '.join(lg(x) for x in toss())}); three: {lg(3 * one)}; the toss of a dealing: {lg(FOURTH)}")
    final = max(final_batch(s, f) for s in ("small", "large") for f in (True, False))
    print(f"a final call: {lg(final)} bits in a batch and {lg(final_key())} in key generation or resharing, of which {lg(extra('small')[0])} for the dithers of 129 ranks")
    run = own + 3 * one + FOURTH
    print(f"a run on the table samplers: {lg(run)} bits, and {lg(run + final)} with the final call of its session")
    print(f"a run of the first honest party on exact samplers, with the final call: {lg(uniform + 3 * one + FOURTH + final)} bits and {lg(values)} exact values")
    runs, calls, members = 2**62 + 2**55, 1 + 2**22 + 2**55, 2**40
    string, trapdoors = once(members)
    bits, exact = target()
    print(f"once for a solver, at 2^40 memberships: the string {lg(string)} bits, trapdoors {lg(trapdoors)} exact values; "
          f"the run with the challenge adds at most {lg(bits)} bits and {lg(exact)} exact values")
    total = runs * run + calls * max(final, final_key()) + string + bits
    print(f"at 2^62 + 2^55 runs, 2^55 batches and 2^22 resharings: {lg(total)} bits, of which {lg(calls * final)} in final calls")
    print(f"at 2^62 runs with no cap on sessions, each with a final call: {lg(2**62 * (run + final))} bits")
    walked, tested = 2 * 2 * 6 * members, 3 * 6 * members      # two calls of secrets on two lists; Field.line, tau and z in Scene.exchange
    print(f"no draw of a run reads the number of memberships, but at 2^40 of them a run walks {lg(walked)} entries in secrets and tests {lg(tested)} ring elements "
          f"of replies ({lg(tested * N)} coefficients); over 2^62 + 2^55 runs these are {lg(runs * walked)} entries and {lg(runs * tested * N)} coefficients")
    print(f"the matrices W of 128 memberships: {lg(128 * 32 * 6 * (N // 16) * LOW)} bits")
