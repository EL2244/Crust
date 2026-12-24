#!/usr/bin/env python3
"""Attempts and bytes of unaided Moulin with the ranked pick, at 17 signers on a standard key (ideas/test-hidden/fewer-attempts.md).

Run: python3 ranked_pick_costs.py
Batches are laid out by the rule of specs/moulin-unaided-engine.md (section 5.3), and bytes are those that one party sends for
a later signature. The controls return the layouts and bytes of the four-round and three-round forms.
"""
import re
from pathlib import Path

import numpy as np
from scipy.stats import binom

from _ranked_pick import FILTER, bound, fit

N, T, P = 16384, 17, 240 * 8380417 * 2**13 + 1
FITS = P / 2**44                       # a candidate for a mask lies below P
VOID = (1 - FITS) ** 2                 # both candidates miss: the attempt takes its part of the batch and sends nothing after the message
CENTRED = re.search(r"^17 \| [\d.]+; [\d.]+ \+- [\d.]+; ([\d.]+) ", Path(__file__).with_name("centred_others.out").read_text(), re.M)
ATTEMPTS = {5: 1.763, 4: float(CENTRED.group(1))}      # one challenge: scales (5, 20), and (4, 16) with a centred row, from centred_others.py
RANK_BITS = 14
third = lambda masks: -(-masks // 3)


def less(digits):
    """Products of bits in one comparison on base-4 digits."""
    return 0 if digits == 1 else 2 * (digits // 2) - (digits % 2 == 0) + less(digits // 2 + digits % 2)


def layout(na, stride, wide, single, run, plain):
    """Ciphertexts, pairs and the largest row sum of B^2. Each attempt has stride places in the stacks with copies, then
    wide places of three masks or single places of one mask, a run of sources and square masks, and plain values."""
    grid, need, width = (na + 2) // 12 + 1, (wide or single) * na, 3 if wide else 1
    masks, copy = np.zeros(16 * N, dtype=np.int8), np.zeros((3, N), dtype=bool)
    masks[:2946] = 3
    for i in range(na):
        a = N * ((i + 3) // 12) + stride * ((i + 3) % 12)
        masks[a:a + stride] = 3
        k = np.arange(2816)
        copy[k % 3, (a + k // 3) % N] = True
    masks[np.flatnonzero(masks == 0)[:982]] = 3
    left = np.flatnonzero(masks[:N * grid] == 0)
    over = max(0, need - len(left))
    masks[left[:need]] = width
    masks[N * grid:N * grid + over] = width
    wd = [3] * grid + [width] * ((over + N - 1) // N)
    base = np.cumsum([0] + [3 + w for w in wd])
    twins, runs = 2816 * na, (21 * 2816 + run) * na
    spare = [(v, l) for b, w in enumerate(wd) for v in N * b + np.flatnonzero(masks[N * b:N * b + N] == 0) for l in range(w)][:twins]
    rest = 2 * twins - len(spare)
    first, tw = base[-1] + 3, (rest + N - 1) // N
    used = np.zeros((first + 2 * tw, N), dtype=bool)
    for b, w in enumerate(wd):
        m = masks[N * b:N * b + N]
        used[base[b]:base[b] + 3] = m > 0
        for g in range(w):
            used[base[b] + 3 + g] = m > g
    if spare:
        v, l = np.array(spare).T
        used[base[v // N] + l, v % N] = True
        used[base[v // N] + 3 + l, v % N] = True
    used[base[-1]:first] = copy
    for k in range(tw):
        used[first + 2 * k:first + 2 * k + 2, :min(N, rest - N * k)] = True
    flat = used.reshape(-1)
    flat[np.flatnonzero(~flat)[:2946 + plain * na]] = True
    pairs = [(base[b] + l, base[b] + 3 + g) for b, w in enumerate(wd) for g in range(w) for l in range(3)]
    pairs += [(base[b] + 3 + g, base[-1] + g) for b in range(grid) for g in range(3)]
    pairs += [(first + 2 * k, first + 2 * k + 1) for k in range(tw)]
    sources = {first + 2 * (v // N) for v in range(rest - twins, rest, N)} | {first + 2 * ((rest - 1) // N)}
    never = {base[b] + 3 + g for b in range(len(wd)) for g in range(3)} if wide else set()
    squared, have = [], 0
    for k in range(len(used)):
        empty = N - int(used[k].sum())
        if k in sources or (empty >= 5461 and have < runs and k not in never):
            squared.append(k)
            have += empty
    count = len(used) + max(0, runs - have + N - 1) // N
    pairs += [(k, k) for k in squared + list(range(len(used), count))]
    B = np.zeros((count, count), dtype=int)
    for a, b in pairs:
        B[a, b] += 1
        B[b, a] += 1
    return count, len(pairs), int((B @ B.sum(1)).max())


def batch(na, shape, opened, load):
    """Bytes that one party sends for a batch, or None if the layout passes the engine's caps."""
    count, pairs, rows = layout(na, *shape)
    if count > 176 or pairs > 192 or rows > 24:
        return None
    opened = 8835 + 3 * 2946 + 2816 * min(na, 12) + na * (5632 + 128 + 2816 + 2816 + 256 + opened)
    engine = 52224 + 483328 + 278528 + 139264 + 45696 + 110208 + 157696 + 3584 + 170752 + 661120 + 39424
    channel = 64 + 3 * (128 + 64) + (81 + 64) + 6 * 32 * (T - 1)
    total = count * N * 114 // 8 + pairs * N * (40 + (15 * T).bit_length()) // 8 + opened * 5.5 + engine + channel + 32423 + na * load
    return total / (1 - 24 * 15 * 2**134 / (9 * 2**152) - 2 * N * 17 * 2**15 / (3 * 2**47)) ** T


NOISE = 12 * 46 + 4 * 31, 12 * 23 + 13 * less(23)          # signs and products of bits for E
MASK = 44, 22 + less(22) + 2**7 - 1 - 7 - 3                # the same for one candidate with its cell bits


def picked(J, spares, na, seeds=False, second_row=False):
    """Bytes per attempt before the message, with J + spares candidates for masks.

    seeds: committed seeds fix w, so the digit rows leave. second_row: a second test row in place of a second hashed sum."""
    sums = 1 if second_row else 2
    test, cell, digit, release = third(3200 + J), third(120 * J + 1), 0 if seeds else 256, 2 * T + 3 * sums - 1
    wide = cell + digit + sums * J + release * third(J) + (test if second_row else 0)
    squares = NOISE[1] + (J + spares) * MASK[1] + RANK_BITS // 2 + (J - 1) * less(RANK_BITS // 2)
    run = NOISE[0] + (J + spares) * MASK[0] + RANK_BITS + squares
    later_keys = 3 * (test - 1 + cell - 1 + release * (third(J) - 1)) + (3 * (test - 1) if second_row else 0)
    ties = J + 120 * J + 1 + release * J + (3200 + J if second_row else 0)
    total = batch(na, (test, wide, 0, run, 0), squares + J + spares + later_keys + ties, 2752 if seeds else 4224)
    return total and total / na


def usable(J, spares):
    """The mean share of the J places that hold a challenge and a mask."""
    k = np.arange(1, J + 1)
    points = 2 ** (1 + (J - 1).bit_length())
    return float((binom.sf(k - 1, points, FILTER) * binom.sf(k - 1, J + spares, FITS)).mean())


def signature(J, g1, M, **how):
    """The cheapest choice of spares and batch: bytes, attempts, bytes per attempt, spares, batch."""
    best, single = None, np.exp(9 * bound(g1))      # the constant M of the signing layer's one test
    for spares in range(0, 6):
        share = usable(J, spares) * single / (M[J] * (1 + J / 2**RANK_BITS))      # dyadic chances round each cap up
        attempts = ATTEMPTS[g1] * (1 - VOID) / share
        sums = 1 if how.get("second_row") else 2
        online = (64 + 32 * (T // 2) if how.get("seeds") else 4224) + J * (5.5 + 16.5 * sums + 16.5)
        last = (3680 + 33 * T) * 0.9457 / single * share    # only an attempt with a pick sends its last round
        for na in range(4, 33, 4):
            each = picked(J, spares, na, **how)
            if each and (best is None or attempts * (each + online + last) < best[0]):
                best = attempts * (each + online + last), attempts, each + online + last, spares, na
    return best


def main():
    four = (1363, 0, 429, 764 + 1165, 0)
    assert [layout(k, *four)[:2] for k in (4, 16, 32)] == [(24, 30), (86, 95), (167, 176)], "control: Table 5 of the engine"
    three = (1067, 6 * (2 * T + 2), 0, 764 + 959, 3)
    assert layout(32, *three)[:2] == (161, 173), "control: the three-round layout at 17 signers"
    assert layout(32, 1363, 0, 429, 764 + 1165 + 600, 0)[:2] != (167, 176), "plant: 600 more squares change the layout"
    assert NOISE[0] + 2 * MASK[0] == 764 and NOISE[1] + 2 * MASK[1] == 1165, "control: signs and products of one attempt"
    each4 = batch(32, four, 320 + 611 + 2 + 1 + 3315 + 426 + 234 + 120, 4224) / 32
    each3 = batch(32, three, 320 + 611 + 2 + 1 + 3198 + 28 + 30 * (2 * T + 2), 2752) / 32
    plain = lambda a: a * (each4 + (1 - VOID) * 11287)
    short = lambda a: a * 0.590862 / 0.58553 * (each3 + (1 - VOID) * (64 + 22 + 66 * T + 3680 + 32 * (T // 2)))
    assert abs(plain(1.763) - 3.44e6) < 1e4 and abs(short(1.763) - 3.36e6) < 1e4, "control: the two forms with one challenge"
    print(f"controls pass: four rounds {plain(1.763) / 1e6:.2f} MB, three rounds {short(1.763) / 1e6:.2f} MB; an attempt {plain(1) / 1e3:,.0f} kB")
    place, square, sign = (6 * 114 + 9 * 48 + 6 * 44) / 8, (114 + 48 + 44) / 8, (114 + 48) / 8
    print(f"unit prices: a sign {sign:.1f} B, a product of bits {square:.1f} B, a mask under a MAC {place / 3:.1f} B")
    parts = (MASK[0] * sign + MASK[1] * square) / FITS, 40 * place, (2 * T + 5) / 3 * place, 2 * place + place / 3 + less(7) * square + 55
    print("one more challenge: mask %.1f, cell bits under a MAC %.1f, release rows %.1f, the rest %.1f, in all %.1f kB" % (*[x / 1e3 for x in parts], sum(parts) / 1e3))
    sizes = (1, 4, 6, 8, 9, 12, 15, 16, 24, 32)
    M = {g: {J: fit(bound(g), J)[0] for J in sizes} for g in (5, 4)}
    sharp = {J: fit(bound(5), J, form="tail", over="Z")[0] for J in (8, 12, 16)}
    print("J | M, attempts, kB per attempt, spares, batch, MB, saving | centred: M, attempts, MB, saving")
    for J in sizes:
        rows = [(plain(ATTEMPTS[g]), ATTEMPTS[g], plain(1), 1, 32) if J == 1 else signature(J, g, M[g]) for g in (5, 4)]
        a, b = rows
        print(f"{J:2} | {M[5][J]:.3f} {a[1]:.3f} {a[2] / 1e3:,.0f} {a[3]} {a[4]} {a[0] / 1e6:.2f} {100 - 100 * a[0] / plain(ATTEMPTS[5]):.1f}%"
              f" | {M[4][J]:.3f} {b[1]:.3f} {b[0] / 1e6:.2f} {100 - 100 * b[0] / plain(ATTEMPTS[4]):.1f}%")
    for label, caps, how, base in (("committed seeds fix w, beside three rounds", M[5], dict(seeds=True), short(1.763)),
                                   ("a second test row in place of the second sum", M[5], dict(second_row=True), plain(1.763)),
                                   ("caps fitted to the sharper bound", sharp, {}, plain(1.763))):
        print(label + ": " + ", ".join(f"J = {J} {x[0] / 1e6:.2f} MB ({100 - 100 * x[0] / base:.1f}%)" for J in (8, 12, 16) for x in [signature(J, 5, caps, **how)]))


if __name__ == "__main__":
    main()
