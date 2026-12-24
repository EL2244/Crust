#!/usr/bin/env python3
"""Figures for proofs/relay-delivery.md, relay-draws.md, relay-progress.md, resets-rime.md, rime.md and security/ladder-rime.md
that no other output prints.

    python3 relay_delivery.py

Each line gives a computed value and the figure of the page. Inputs come from chain/relay_draws.out, chain/relay_progress.out,
margins/tables.out, rime/constants.py and methods/_database_costs.py, or from the page that the line names.
"""
import importlib.util
import re
import sys
from fractions import Fraction as Q
from math import comb, e, log2
from pathlib import Path
from mpmath import log, mpf

CALC = Path(__file__).resolve().parent.parent
bad = []


def load(path):
    spec = importlib.util.spec_from_file_location(Path(path).stem, CALC / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def show(name, value, printed, kind, step, digits=2):
    """up: the page rounds up, to within step. near: the page rounds to the nearest step."""
    value = float(value)
    ok = printed - step < value <= printed if kind == "up" else abs(value - printed) <= step / 2
    print(f"  {name}: {value:,.{digits}f}, page {printed:,}: {'ok' if ok else 'FAIL'}")
    bad.extend([name] * (not ok))


def check(name, ok):
    print(f"  {name}: {'ok' if ok else 'FAIL'}")
    bad.extend([name] * (not ok))


print("relay-delivery.md, Lemma 6, case 6: prints of 8 bytes, salts of 16 bytes, digests of at most 64 bytes")
tail = -(2.0**-26)**2 * 2.0**64 / 3 * log2(e)
pairs = comb(sum(256**i for i in range(65)), 2)
show("log2 of Chernoff's bound for one pair", tail, -1969, "up", 1)
check("under 2^1024 pairs", pairs < 2**1024)
show("log2 of the sum over the pairs", tail + 1024, -945, "up", 1)
show("log2 of the factor of Hide, 2 sqrt(2^-256)", 1 - 256 / 2, -127, "near", 0.01)
print("relay-draws.md, section 1: Never shown at Q_H = q_H = 2^128, D_H = 2^40")
show("log2 of the move", 2 * log2(2 * 2.0**((40 + 128) / 2) + 2.0**64) - 256, -86, "near", 1)

LAT, GRACE, HOLD, TIMEOUT, JUDGE, KEEP = Q(50, 1000), Q(25, 1000), Q(100, 1000), Q(200, 1000), Q(5, 1000), Q(2)  # as in chain/relay_progress.py
TICK, PER_BLOCK, BULK, ITEMS, QUIET = Q(1, 2), Q(5, 1000), Q(10), 64, 16
print("relay-delivery.md, Theorem 7 at Q = 0: B' with f + 1 and with N - 1 in the minimum, and what f blocks add, in s")
for n, page in ((25, (2.3, 5.3, 1.6)), (100, (7.3, 20.3, 6.6))):
    f = (n - 1) // 3
    for name, turns, printed in (("f + 1", f + 1, page[0]), ("N - 1", n - 1, page[1])):
        show(f"N = {n}, {name}", LAT + (turns + 1) * TIMEOUT + HOLD + 2 * LAT + JUDGE, printed, "up", 0.1, 3)
    show(f"N = {n}, blocks", f * TIMEOUT, page[2], "near", 0.01)


def theorem6(n, wait):
    f, first = (n - 1) // 3, max(HOLD, 2 * LAT + GRACE) + LAT + wait + JUDGE
    sigma = first + Q(4, 10) + (n + 1) * PER_BLOCK
    advance = 2 * sigma + first
    return first, sigma + first, advance, (2 * f + 2) * (sigma + advance + first) + 6 * sigma


def theorem12(n, wait, timeout, keep, fetch, more):
    f = (n - 1) // 3
    turn, kappa = LAT + (n + f) * timeout + HOLD + 2 * LAT + wait + JUDGE, n + 2 * f + 3
    mu, runs = kappa + (more or kappa), (2 * n + 1) // ITEMS + 1
    psi = mu * fetch
    lead, advance = 3 * turn + 2 * psi + (n + 1) * fetch, 4 * turn + 2 * psi + (n + 2) * fetch
    view = 2 * turn + fetch + psi + advance + LAT
    spread = TICK + fetch + BULK + (n + 2) * TICK + 2 * LAT
    rounds = (spread + keep) // lead + 1
    old, slots = n * rounds + keep // LAT + 2, 6 * n * rounds
    lost = slots + (old + kappa * slots) // (mu - kappa)
    b = old + max((lost + 1) * kappa, (spread + TICK + LAT) // LAT + 1)
    return turn, lead, advance, (2 * f + 3) * view, max(spread // LAT + 3, QUIET + b + runs * (n + 3) + 1)


print("relay-progress.md, section 7: a full queue at half of 1 Gbit/s, Theorem 5 on draws at k = 3, a tick 2 ms late; times in s")
fills = [int(x.replace(",", "")) for x in re.findall(r" L_F ([\d,]+), L_f", (CALC / "chain/relay_draws.out").read_text())]
stored = (CALC / "chain/relay_progress.out").read_text()
ROWS = ((Q(1, 10), 1), (Q(1, 10), None), (Q(4, 10), None))
PAGE = {25: (0.11, Q(26, 100), 2, (0.29, 1.2, 2.0, 60), (9.0, 39, 48, 1330)),
        100: (1.76, Q(191, 100), 4, (1.94, 4.8, 7.7, 859), (256.1, 813, 1069, 110234))}
moved = 0
for (n, (wait_page, timeout, keep, one, two)), fill in zip(PAGE.items(), fills, strict=True):
    f, wait = (n - 1) // 3, Q(2, 1000) + Q((4 + 5 * (n - 2)) * fill * 8, 5 * 10**8)
    empty = [theorem12(n, 0, TIMEOUT, KEEP, *r) for r in ROWS]
    check(f"N = {n}, the formulas at an empty queue give the lines of relay_progress.out", f"Omega = {float(theorem6(n, 0)[3]):.2f} s" in stored
          and all(f"Omega = {float(r[3]):,.0f} s, least L = {r[4]:,}" in stored and f"theta_a > {float(r[2]):.2f} s" in stored for r in empty))
    show(f"N = {n}, Q", wait, wait_page, "up", 0.01, 4)
    show(f"N = {n}, a, which the timeout must exceed", max(HOLD, LAT) + LAT + wait, float(timeout), "up", 0.01, 4)
    least = 2 * timeout + f * JUDGE
    print(f"  N = {n}, least keep: {float(least):.3f}, page {keep}")
    check(f"N = {n}, premise T and keep at least B1", least <= keep and GRACE <= timeout and 2 * JUDGE <= timeout and theorem6(n, wait)[0] <= keep)
    for name, value, printed, kind, step in zip(("B", "theta_l", "theta_a", "Omega"), theorem6(n, wait), one, ("up", "up", "up", "near"), (0.01, 0.1, 0.1, 1)):
        show(f"N = {n}, first row, {name}", value, printed, kind, step, 3)
    full = [theorem12(n, wait, timeout, Q(keep), *r) for r in ROWS]
    for name, value, printed, kind, step in zip(("B", "theta_l", "theta_a", "Omega"), full[0], two, ("up", "up", "up", "near"), (0.1, 1, 1, 1)):
        show(f"N = {n}, second row, {name}", value, printed, kind, step)
    print(f"  N = {n}, least L in rows 2 to 4: " + "; ".join(f"{x[4]:,} to {y[4]:,}" for x, y in zip(empty, full)))
    moved = max(moved, *(abs(y[4] / x[4] - 1) for x, y in zip(empty, full)))
show("the largest move of the least L, in thousandths", 1000 * moved, 1, "near", 0.1, 3)

print("resets-rime.md, Theorem A' (a): Q_off = 2^92, m = 2^68; terms Q_off m 2^-257, Q_h^2 m^2 2^-510 and Q_off^2 2^-257; logarithms")
first, visible = 92 + 68 - 257, 2 * 92 - 257
reach = lambda level: (level + 510 - 2 * 68) / 2
show("first term", first, -97, "near", 0.01, 1)
show("second term at Q_h = 2^128", 2 * 128 + 2 * 68 - 510, -118, "near", 0.01, 1)
show("Q_h at which the second passes the first", reach(first), 138.5, "near", 0.01, 1)
show("Q_h at which the second reaches 1", reach(0), 187, "near", 0.01, 1)
show("term for visible salts", visible, -73, "near", 0.01, 1)
show("Q_h from which it is the smaller", reach(log2(2.0**visible - 2.0**first)), 150.5, "near", 0.01, 1)
print("resets-rime.md, the drawn bytes: Q_off m 2^-129")
show("at m = 2^20", 92 + 20 - 129, -17, "near", 0.01, 1)
show("m at which it reaches 1", 129 - 92, 37, "near", 0.01, 1)
print("resets-rime.md, Theorem E (c): inputs of 164 + 32 e bytes (rime-quantum.md, step G), e <= C(N - 2, T - 1), values of 512 bits")
costs = load("methods/_database_costs.py")
lengths = sorted({164 + 32 * comb(N - 2, T - 1) for N in range(2, 6) for T in range(2, N + 1)})
show("longest input, bytes", lengths[-1], 260, "near", 0.01, 0)
show("longest entry, bits", 8 * lengths[-1] + 512, 2592, "near", 0.01, 0)
for depth, cap, printed in ((40, 30, 31), (64, 54, 54)):
    for size in (lengths[0], lengths[-1]):
        show(f"C - 22.7 + log2 D* at depth 2^{depth}, {size} bytes", costs.rate(cap, 8 * size, 512) + 1.7 - 22.7 + cap, printed, "near", 1)

print("rime.md, section 4, and ladder-rime.md: the most over the ten rows of suite 1, in bits, at an advantage of 2^-192")
rime = load("rime/constants.py")
rows = [tuple(map(int, line.split())) for line in next(iter(rime.ROWS.values())).split("\n")[1:-1]]
made = {}


def losses(order, count):
    """The first row of Table 1 alone, and its first two rows, at the order a and Q_s = 2^count. Lambda is linear in Q_s (Lemma 10)."""
    if order not in made:
        rime.A = order
        made[order] = [rime.row(*r, 1) for r in rows]
        check(f"the conditions of each row hold at a = {order}", all(r["ok"] for r in made[order]))
    factor = []
    for (T, N, K, *_), r in zip(rows, made[order]):
        qa = mpf(2)**count * K
        lam_s = (qa * T + 1) * (2816 * mpf(2)**mpf("-92.43") + mpf(2)**mpf("-118.1")) + qa * comb(T, 2) * 1280 * mpf(2)**mpf("-105.1")
        factor.append((r["Lam"] * mpf(2)**(count - 64) / order + lam_s) / log(2))
    return max(factor), max(factor) + 192 * (1 - (1 - mpf(256) / (255 * order)) * (1 - mpf(2)**-14))


for count, printed in ((64, 0.6), (66, 2.4), (68, 9.4)):
    show(f"ladder-rime.md, the factor alone, a = 4096, Q_s = 2^{count}", losses(4096, count)[0], printed, "up", 0.1, 3)
for order, count, printed, step in ((4096, 66, 2.4, 0.1), (4096, 68, 9.4, 0.1), (4096, 70, 38, 1), (4096, 72, 149, 1),
                                    (96, 68, 7.1, 0.1), (28, 70, 17, 1), (14, 72, 37, 1)):
    show(f"rime.md, both rows, a = {order}, Q_s = 2^{count}", losses(order, count)[1], printed, "up", step, 3)
print("rime.md, sections 2 and 4: counts")
tables = (CALC / "margins/tables.out").read_text().split("### Reserves")[1].splitlines()
cells = lambda start: [c.strip() for c in next(line for line in tables if line.startswith(start)).split("|")]
reserve = float(cells("| ML-KEM-1024")[cells("| Primitive").index("Gates")])
show(f"log2 of the runs whose square uses up the reserve of {reserve} bits", reserve / 2, 29, "near", 1)
show("log2 (2 Q_run + Q_g) at 2^24 each", log2(3 * 2**24), 26, "up", 1)
most = max(r[2] for r in rows)
show(f"log2 of the calls of F for nonces, 64 x 5 calls (specs/rime.md, Sample), K = {most}, Q_c = 2^68", log2(64 * 5 * most) + 68, 85, "up", 1)
print("failed: " + ", ".join(bad) if bad else "all checks hold")
sys.exit(bool(bad))
