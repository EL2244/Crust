#!/usr/bin/env python3
"""Figures for proofs/relay-draws.md: what cheaters draw from the relay, the wait in a holder's queue, what an
asker draws, and the bytes of a view.

    python3 relay_draws.py

All values are exact fractions until they are printed. The names are those of the proof.
"""
from fractions import Fraction as Q

SIG, SUBJECT, SHARE, PLACES = 3309, 55, 2, 4  # a part, a subject with a digest of 48 bytes, s, waiting asks
UPLINK = 10**9 // 8  # bytes a second
RATE = UPLINK // 2
ROOM = Q(200 - 100 - 50, 1000)  # timeout - max(W, lat) - lat, in seconds


def ceil(a, b):
    return -(-a // b)


class Sizes:
    def __init__(s, n):
        s.n, s.f = n, (n - 1) // 3
        s.t = n - s.f
        s.list = 2 + ceil(n, 8) + SIG * s.t
        s.announce = 33 + SUBJECT + 2 + ceil(n, 8)
        s.ask = 49 + ceil(s.t, 8) + 8 * s.t
        s.whole = 33 + ceil(s.t, 8) + SIG * s.t  # L_F
        s.few = 33 + ceil(s.t, 8) + SIG * s.f  # L_f

    def wait(s, older):
        return Q((1 + older + (older + 2) * (s.n - 2)) * s.whole, RATE)

    def cycle(s):
        return Q((s.n - 1) * s.whole, RATE)


def bound(prices, income, repeated=False):
    """Theorem 1 in lengths, at the best lambda. The sum is convex and piecewise linear in lambda, so one of its corners is least."""
    lot = lambda x: min(Q(1), Q(SHARE, x)) if repeated and x else Q(0)
    corners = [Q(0)] + [(1 - lot(x)) / x for x in set(prices) if x]
    return min(c * income + sum(max(1 - c * x, lot(x)) for x in prices) for c in corners)


for n in (25, 100):
    z = Sizes(n)
    f, t = z.f, z.t
    print(f"N = {n}, f = {f}, T = {t}")
    print(f"  Announce {z.announce}, Ask {z.ask}, L_F {z.whole:,}, L_f {z.few:,}, list {z.list:,} bytes")
    print("  lists that f cheaters draw for each announcement, beside the first credit")
    print(f"    all prices f: {float(f * bound([f], SHARE)):.2f}")
    print(f"    repeats at the price f: {float(f * bound([f], SHARE, True)):.2f}")
    print(f"    the price 0 at f of N announcements and f at the others: {float(f * bound([0] * f + [f] * (n - f), SHARE * n) / n):.2f}")
    if n == 100:
        print(f"    the price 12 at one in six and f at the others: {float(f * bound([12] + [f] * 5, SHARE * 6) / 6):.2f}")
    ranks = bound([max(0, k - 1 - f) for k in range(1, t + 1)], SHARE * t)
    print(f"  lists that one cheater draws for a slot from all T holders: at most {float(ranks):.2f}, calm {float(Q(SHARE * t, f)):.2f}")
    print(f"  the same for f cheaters and two slots: at most {float(2 * f * ranks):,.0f}, calm {2 * SHARE * t}, no price {2 * f * t:,}")
    print(f"  2f lists: {2 * f * z.whole / 1e6:.2f} MB, 2s lists: {2 * SHARE * z.whole / 1e6:.2f} MB")
    print(f"  Q less tau at half of 1 Gbit/s: one cycle {float(z.cycle()) * 1000:.0f} ms, k = 0 {float(z.wait(0)) * 1000:.0f} ms, "
          f"k = 3 {float(z.wait(PLACES - 1)) * 1000:,.0f} ms; f whole Fills {f * z.whole / RATE * 1000:.0f} ms")
    burst = {25: 96, 100: 396}[n]
    print(f"  {burst} whole Fills: {burst * z.whole / 1e6:.1f} MB, {burst * z.whole / UPLINK:.2f} s at 1 Gbit/s")
    print(f"  asks in a round: {SHARE * 1024 // ceil(1024 * f, t)}")
    plain = 2 * (n - 1) * (SIG + z.list)
    for name, fill in (("L_F", z.whole), ("L_f", z.few)):
        load = 2 * (n - 1) * (SIG + z.announce + z.ask + fill)
        out = 2 * (n - 1) * (SIG + z.announce) + 2 * (t - 1) * (z.ask + fill) + 2 * f * z.whole
        into = 2 * (t - 1) * (SIG + z.announce + z.ask + fill)
        print(f"  L = {name}: B {load / 1e6:.2f} MB ({load / UPLINK * 1000:.0f} ms), out {out / 1e6:.2f} MB, in {into / 1e6:.2f} MB")
    small = 2 * (t - 1) * (SIG + z.announce + z.ask + 33)
    rounds = [small + 2 * (k * SHARE * SIG * t + 4 * (33 + ceil(t, 8))) for k in (1, 2)]
    print(f"  in, with one drawing round for each slot: {rounds[0] / 1e6:.2f} MB, or {rounds[1] / 1e6:.2f} MB at 2s lengths")
    print(f"  whole lists: B {plain / 1e6:.2f} MB ({plain / UPLINK * 1000:.0f} ms); votes and announcements {2 * (n - 1) * (SIG + z.announce) / 1e6:.2f} MB")

for name, wait in (("one cycle", Sizes.cycle), ("k = 0", lambda z: z.wait(0)), ("k = 3", lambda z: z.wait(PLACES - 1))):
    fits = [n for n in range(4, 200) if wait(Sizes(n)) < ROOM]
    assert fits == list(range(4, fits[-1] + 1))
    print(f"Q less tau is below 50 ms at half of 1 Gbit/s, {name}: up to N = {fits[-1]}")
