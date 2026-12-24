#!/usr/bin/env python3
"""Figures for proofs/simplex-progress.md: the bytes of a view, a delay that covers them, and the least
length of an epoch under the two bounds on L.

    python3 progress.py

Times are exact fractions of a second. The names are those of the proof.
"""
from fractions import Fraction as Q

SIG = 3309
BLOCK = 100_000  # bytes of a block
ITEMS, QUIET, CHANGES = 64, 16, 1  # max-items, W, changes with a quorum of approvals in the term


def up(x, step):
    """The least multiple of step at or above x."""
    return -(-x // step) * step


def setting(n, rate, delay, fetch, tick, per_block, fixed):
    f = (n - 1) // 3
    quorum = n - f
    listed = 2 + (n + 7) // 8 + SIG * quorum
    load = 2 * (n - 1) * (SIG + listed)
    busy = Q(8 * load, rate)
    print(f"N = {n}, uplink {rate / 1e9:g} Gbit/s, links and least delay {float(delay) * 1000:g} ms")
    print(f"  B = {load:,} bytes, B/r = {float(busy) * 1000:.0f} ms")
    if busy >= delay:
        print("  B/r is not below the least delay: the formula gives no Delta")
        return
    delta = up((delay + busy + Q(8 * (n - 1) * BLOCK, rate)) / (1 - busy / delay), Q(1, 100))
    assert delta < n * delay  # one block of a leader waits at a time
    sigma = delta + fetch
    advance = 2 * sigma + delta + Q(1, 100)
    view = sigma + advance + delta
    window = (2 * f + 2) * view + 6 * sigma
    wait = (n + 2) * tick + 2 * delta
    m = (n + CHANGES * (n + 1)) // ITEMS + 1
    print(f"  Delta = {float(delta):.2f} s, Phi = {float(fetch):.2f} s, rho = {float(tick):.2f} s, "
          f"theta_a = {float(advance):.2f} s, Lambda = {float(view):.2f} s, Omega = {float(window):.1f} s, "
          f"Y = {float(wait):.1f} s, m = {m}")

    def fits(length, bulk, held):
        spread = tick + fetch + bulk + wait
        slots = 3 * n * ((spread + advance + sigma) // delay)
        extra = 0 if held else slots * window
        b = (spread + 4 * view + extra + tick + delta) // delay + 1
        return (length - 2) * delay > spread and length - QUIET > b + m * (2 * f + 2)

    def least(bulk, held):
        high = 4
        while not fits(high, bulk(high), held):
            high *= 2
            if high > 2**40:
                return None
        low = high // 2
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (low, middle) if fits(middle, bulk(middle), held) else (middle, high)
        return high

    growing = lambda length: fetch + length * per_block
    for name, bulk in ((f"Phi + {float(per_block) * 1000:g} ms a block", growing), (f"{fixed} s", lambda _: Q(fixed))):
        for held in (True, False):
            length = least(bulk, held)
            text = "none below 2^40" if length is None else f"{length:,}"
            print(f"  Phi* = {name}, {'with' if held else 'without'} (H): least L = {text}")
            if held and length is not None:
                views = (tick + fetch + bulk(length) + wait) // delay + 1
                print(f"    held: {views} views, {views * 2 * listed / 1e6:.0f} MB of lists from each sender")


for n, rate in ((25, 10**9), (100, 10**9), (100, 10**10)):
    setting(n, rate, Q(50, 1000), Q(4, 10), Q(5, 10), Q(5, 1000), 10)


def serves(n, rate, delay):
    """Whether the formula gives a Delta below N times the least delay."""
    busy = Q(8 * 2 * (n - 1) * (SIG + 2 + (n + 7) // 8 + SIG * (n - (n - 1) // 3)), rate)
    return busy < delay and (delay + busy + Q(8 * (n - 1) * BLOCK, rate)) / (1 - busy / delay) < n * delay


fit = [n for n in range(4, 129) if serves(n, 10**9, Q(50, 1000))]
assert fit == list(range(4, fit[-1] + 1))
print(f"At 1 Gbit/s and 50 ms the formula gives a Delta below N times the least delay for N up to {fit[-1]}")
