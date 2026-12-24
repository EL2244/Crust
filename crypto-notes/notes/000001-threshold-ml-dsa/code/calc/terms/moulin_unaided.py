#!/usr/bin/env python3
"""Further terms in the proofs of unaided Moulin (proofs/moulin-unaided-*.md) and of Nilas (proofs/nilas.md).

Run: python3 moulin_unaided.py   prints each figure beside the one on its page, and whether it is met
Logarithms are base 2. Inputs are read from the outputs named below or stated with their page. No price is computed here.
"""
import re
import sys
from math import ceil, comb, log2, pi
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
met = []


def read(name, pattern):
    """The numbers that a pattern catches in each matching line of a stored output."""
    found = [tuple(map(float, m.groups())) for m in re.finditer(pattern, (CALC / name).read_text(), re.M)]
    assert found, f"{name} has no line for {pattern}"
    return found


def lsum(*xs):
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def show(label, value, page, holds, places=1):
    met.append(bool(holds))
    print(f"{'pass' if holds else 'FAIL'}  {label}: {value:.{places}f}; page {page}")


def near(label, value, page, places=0):
    show(label, value, page, round(value, places) == page, places + 1)


def engine():
    print("moulin-unaided-engine.md, section 3: the covariances of Lemma 9 (moulin/engine_figures.out)")
    worst = max(a / b for a, b in read("moulin/engine_figures.out", r"^(?:pass|FAIL) group \d, \w+: c\^2 op\^2 .* ([\d.]+) against ([\d.]+)$"))
    show("largest left side over right side in Table 2", worst, "under 0.9989", worst < 0.9989, 5)
    show("log of the condition number", -log2(1 - 0.9989), "under 10", 1 / (1 - 0.9989) < 2**10, 2)
    print("moulin-unaided-engine.md, limits: the work of the reductions, in gates")
    product = log2(6 * 1024**2)  # 1,024^2 products of bits, each with a full adder of five gates
    near("log of the gates for a product of 1,024-bit numbers", product, 22.6, 1)
    rounds = ceil(1 / 0.01958)  # Lemma 10: a round accepts with chance over 0.01958, and the cap is 2^14 rounds
    near("mean rounds of a draw, rounded up", rounds, 52)
    roots = log2(8192 * 4 * 192**3 / 6) + product  # 8,192 pairs of roots, 192^3/6 complex products of four real ones
    print(f"note  log of the gates for the factors of the widest hint: {roots:.1f}")
    draws = read("moulin/engine_figures.out", r"^pass log2 finite draws of a target run [\d.]+ against (\d+)$")[0][0]
    mean, cap = (lsum(roots, draws + r + 7 + product) for r in (log2(rounds), 14))
    show("log of the work of a target run", mean, 61, round(mean) == 61, 2)
    near("the same with each draw at its cap", cap, 69)
    gates, sieve = read("margins/tables.out", r"^\| ML-DSA-65, MLWE \|.* ([\d.]+) \| ([\d.]+) \|$")[0]
    level = lambda row: read("margins/tables.out", r"^\| Unaided Moulin's %s\S* \|(?:[^|]*\|){4} ([\d.]+) \|" % row)[0][0]
    power, first = 0.998, 64 - 130.7  # moulin-unaided.md, Table 1 and Theorem 1; Theorem C at 2^64 runs
    plateaus = [("ML-DSA-65's MLWE, price %.1f, to the power 0.998" % gates, power * (64 + cap - gates), -71),
                ("MLWE_38, price %.1f, 256 Q_c Q_run terms" % level("escrow"), log2(256 * (2**22 + 1)) + 64 + 64 + cap - level("escrow"), -119),
                ("RLWE, price %.1f, 5 Q_run terms" % level("engine"), log2(5) + 64 + 64 + cap - level("engine"), -186)]
    for label, value, page in plateaus:
        near("plateau on " + label, value, page)
    show("first term of Theorem C", first, "above all three", all(v < first for _, v, _ in plateaus))
    near("first plateau at the price %.1f with a quantum sieve" % sieve, power * (64 + cap - sieve), -59)
    near("the same at 52 rounds for a draw", power * (64 + mean - sieve), -67)


def erasure():
    print("moulin-unaided-erasure.md, Lemma E and Table 2")
    near("second preimage, 2^22 committees of 128, 2^180 calls", 22 + log2(128) + 180 - 256, -47)
    base = read("security/adaptive-moulin-unaided-terms.out", r"^statistical part: .* adaptive (-[\d.]+);")[0][0]
    sets = lambda T, N: comb(N, min(N - T, T - 1))
    for (T, N), page in (((17, 25), -65.3), ((67, 100), -58.0), ((65, 128), -21.8)):
        n = 22 + log2(sets(T, N))
        total = lsum(base, n - 263.43, 180 - 505, n - 167.9, 180 - 526)  # the terms of section 2, at P^-6 = 2^-263.43
        show(f"epsilon_W' at {T} of {N}", total, page, round(total, 1) == page, 3)
    most = max(sets(T, N) for N in range(2, 129) for T in range(2, N + 1))
    show("log of the largest count of sets over 2 <= T <= N <= 128", log2(most), "that of 65 of 128", most == sets(65, 128))


def faults():
    print("moulin-unaided-faults.md, limits: streams of a batch in MB (security/randomness-moulin-unaided-pads.out)")
    name = "security/randomness-moulin-unaided-pads.out"
    each = read(name, r"stream for one peer: .* together ([\d.]+) MB")[0][0]
    more = dict(read(name, r"^ +(\d+) signers: \d+ MB of stream under prep, ([\d.]+) MB more"))
    for T, page in ((17, 74), (67, 304)):
        near(f"{T} signers", (T - 1) * each + more[T], page)


def origins():
    print("moulin-unaided-origins.md, below Table 2: the cap Q_ct = 2^38, by part 1 of security/moulin-unaided-origins.py")
    part = {}
    exec((CALC / "security/moulin-unaided-origins.py").read_text().split("# Part 2, key generation")[0], part)
    kw = dict(n=90, run=64, steps=72, nk=72, clones=True)
    show("control: rule N at D = 2^30 and Q_ct = 2^25.9 gives the row of Table 2", part["terms"]("N", 128, 30, ct=25.9, kem=25.9 + 2 + 30 - 128, **kw)["query"],
         -63.3, round(part["terms"]("N", 128, 30, ct=25.9, kem=25.9 + 2 + 30 - 128, **kw)["query"], 1) == -63.3 and part["row"]("N", 30, ct=25.9, **kw) in (CALC / "security/moulin-unaided-origins.out").read_text())
    for rule, alone in (("N", 215.8), ("L", 215.9)):
        for d, page, void, static in ((30, -51.2, 179.2, -58.0), (54, -25.6, 153.7, -34.0)):
            kem = 38 + 2 + d + 128 - 256
            near(f"rule {rule}, D = 2^{d}, KEM = 4u", part["terms"](rule, 128, d, ct=38, kem=kem, **kw)["query"], page, 1)
            got = float(part["void"](rule, d, True, ct=38, **kw))
            show(f"rule {rule}, D = 2^{d}, void from", got, void, got == void)
            near(f"rule {rule}, D = 2^{d}, static Kem", kem, static, 1)
        got = float(part["void"](rule, 30, False, ct=38, **kw))
        show(f"rule {rule}, D = 2^30, terms in queries alone void from", got, alone, got == alone)
        xct = 2 * ((lsum(got, 90) + 38 - 256) / 2 + 1)
        show(f"rule {rule}, log of 4 x_ct^2 there", xct, "the leading term", xct > -0.5, 2)


def secrecy():
    print("moulin-unaided-secrecy.md, outputs that name no share (moulin/secrecy.out)")
    q, p = read("moulin/secrecy.out", r"q\^-1280 = 2\^(-\d+), P\^-3 = 2\^(-[\d.]+)")[0]
    near("P^-3 over 2^64 records", p + 64, -67.7, 1)
    near("P^-3 over 2^72 records, under cloning", p + 72, -59.7, 1)
    one = read("security/resets-lift-moulin-unaided.out", r"one key, no advantage (-[\d.]+)$")[0][0]
    show("statistical part for one key", one, "-65.3, between the two", one == -65.3 and p + 64 < one < p + 72)
    show("q^-1280 over 2^72 records", q + 72, "under -29000", q + 72 < -29000, 0)


def nilas():
    print("nilas.md, the finer step to the published problem (ladder-lemmas.md, below Lemma 10)")
    call = (log2(comb(256, 49)) + 49 - 1) / 2 - 384
    near("one solver, 2^128 calls", lsum(128 + call, 128 - 400), -143.8, 1)
    near("2^40 solvers", 40 + lsum(128 + call, 128 - 400), -103.8, 1)
    print("nilas.md, section 7: the rest of Theorem A' at L = 2^13, U = 2^40, Q_c = 2^80, K = 1.004")
    L, U, Qc = 13, 40, 80
    ph = lsum(L, 0) + lsum(-384, -511)

    def rest(D, Q):
        s = lsum(Q, Qc)
        col = 2 * lsum(1 + (1 + D + Q) / 2, Qc) + s - 512
        hide, pad = 1 + (1 + U + D + Q + ph) / 2, log2(2 * pi) + (log2(3) + s) / 2 + lsum((D + Q) / 2, Qc) - 256
        inner = lsum(U + log2(1.004) + 1 + L + s / 2 - 1131, 1 + U + Qc + ph) / 2
        return lsum(col, 2 * lsum(inner, hide, pad)), hide, pad

    for D, page in ((40, -160), (64, -136), (96, -104), (128, -72)):
        total, hide, pad = rest(D, 128)
        show(f"Q = 2^128, D_Q = 2^{D}, set by x_hide", total, page, round(total) == page and total - 2 * hide < 0.01)
    for D, page in ((40, 232.5), (64, 220.5), (None, 164)):
        Q = next(t / 100 for t in range(12800, 26000) if rest(D or t / 100, t / 100)[0] >= 0)
        _, hide, pad = rest(D or Q, Q)
        show(f"void from, at {'depth 2^%d, by x_pad' % D if D else 'full depth, by x_hide'}", Q, page,
             round(Q, 1) == page and (pad if D else hide) > -0.1, 2)


for step in (engine, erasure, faults, origins, secrecy, nilas):
    step()
print("all figures are met" if all(met) else "a check failed")
sys.exit(0 if all(met) else 1)
