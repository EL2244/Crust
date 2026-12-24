#!/usr/bin/env python3
"""Figures for proofs/relay-progress.md: the settings at which the attacks hold, the timers of Theorems 6 and 12,
and the least length of an epoch under Theorem 13.

    python3 relay_progress.py

Times are exact fractions of a second. The names are those of the proof.
"""
from fractions import Fraction as Q

LAT, GRACE, HOLD, TIMEOUT, JUDGE = Q(50, 1000), Q(25, 1000), Q(100, 1000), Q(200, 1000), Q(5, 1000)
KEEP = Q(2)
TICK, PER_BLOCK, BULK = Q(1, 2), Q(5, 1000), Q(10)  # rho, the time for one more block in Phi_N, Phi*
ITEMS, QUIET, CHANGES = 64, 16, 1  # max-items, W, changes with a quorum of approvals in the term
DELTA = LAT  # Delta and delta; the queue of a holder is taken as empty


def s(x):
    return f"{float(x):.2f} s"


def least(fits):
    high = 4
    while not fits(high):
        high *= 2
        if high > 2**40:
            return "none below 2^40"
    low = high // 2
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (low, middle) if fits(middle) else (middle, high)
    return f"{high:,}"


for n in (25, 100):
    f = (n - 1) // 3
    print(f"N = {n}, links of 50 ms, settings of the relay at their defaults")
    for r in sorted({2, 3, f // 3}):
        runs = f // r
        text = f"{-(-(n - f) // runs)} turns must pass within W" if runs >= 3 else "too few runs"
        print(f"  unheard, runs of {r} corrupt leaders: {runs} runs, {text}")
    print(f"  kept out: up to theta_l = {s(4 * LAT + GRACE + JUDGE + f // 2 * TIMEOUT)}, "
          f"against turns {s(4 * LAT + GRACE + JUDGE + (f + 1) // 3 * TIMEOUT)}")
    print(f"  passed over: needs f >= {2 * -(-KEEP // TIMEOUT) + 1}, here f = {f}")

    first = max(HOLD, 2 * LAT + GRACE) + LAT + JUDGE
    fetch = Q(4, 10)
    blocks = fetch + (n + 1) * PER_BLOCK
    sigma = first + blocks
    advance = 2 * sigma + first
    view = sigma + advance + first
    print(f"  Theorem 6 at B = B1 + e = {s(first)}, Phi_N = {s(blocks)}: theta_l > {s(sigma + first)}, "
          f"theta_a > {s(advance)}, Omega = {s((2 * f + 2) * view + 6 * sigma)}")

    turn = LAT + (n + f) * TIMEOUT + HOLD + 2 * LAT + JUDGE
    kappa = n + 2 * f + 3
    runs = (n + CHANGES * (n + 1)) // ITEMS + 1
    print(f"  Theorem 12 at B = {s(turn)}, kappa = {kappa}")
    for fetch in (Q(4, 10), Q(1, 10)):
        for mu in (kappa + 1, 2 * kappa):
            psi = mu * fetch
            lead, advance = 3 * turn + 2 * psi + (n + 1) * fetch, 4 * turn + 2 * psi + (n + 2) * fetch
            view = 2 * turn + fetch + psi + advance + DELTA

            def fits(length):
                spread = TICK + fetch + BULK + (n + 2) * TICK + 2 * DELTA
                rounds = (spread + KEEP) // lead + 1
                old, slots = n * rounds + KEEP // DELTA + 2, 3 * n * 2 * rounds
                lost = slots + (old + kappa * slots) // (mu - kappa)
                b = old + max((lost + 1) * kappa, (spread + TICK + DELTA) // DELTA + 1)
                return (length - 2) * DELTA > spread and length - QUIET > b + runs * (n + 3)

            print(f"    Phi = {s(fetch)}, mu = {mu}: theta_l > {s(lead)}, theta_a > {s(advance)}, "
                  f"Lambda = {s(view)}, Omega = {float((2 * f + 3) * view):,.0f} s, least L = {least(fits)}")
