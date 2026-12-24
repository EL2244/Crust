"""Varve under copies, against quantum queries: the terms of Theorem 5 in proofs/resets-range-keys.md.

Run: python3 resets-varve-quantum.py

Part 1 evaluates the terms with the counts of copies. Part 2 checks, on short strings, the hidden set for fresh bytes that the
adversary may supply, serve again or read. Part 3 shows why a collision of session names must halt the game first.
Each check has a control that fails.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil, comb, log2


def lsum(*xs):
    """log2 of a sum of powers of two."""
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def up(x):
    return ceil(10 * x - 1e-9) / 10


def terms(N, epochs, q, d, n, t, seeds_apart, extra=3):
    """log2 of the terms that name no problem. Each party deals under t pairs of a seed and a name in each epoch,
    on one seed (copies) or on t seeds (restarts on new bytes). Seeds only, no Varve keys."""
    f = (N - 1) // 3
    T = N - f
    s = lsum(q, n)
    seeds = t if seeds_apart else 1
    nct = epochs + log2(seeds * N * N * t + N * N * t)   # keys times a cap on ranks, for dealings and for files
    nd = epochs + log2(seeds * N * N * t)
    nr = epochs + log2(3 * seeds)                            # fresh strings, process seeds and phase seeds
    npr = epochs + log2(2 * seeds * N)
    ns = epochs + log2(max(1, N * t // (T - f)))
    eF = -21 * log2(3329)
    eG = lsum(nr, log2(extra)) - 256
    deg = log2(comb(N, f + 2) + comb(N, 2 * f + 1)) - 36 * log2(3329)
    d1 = lsum(d, 0)
    A = lsum(1 + (d + q) / 2 + lsum(deg / 2, (log2(N * N + N + 2) + s - 384) / 2), n + (log2(N + 1) + s - 384) / 2)
    out = dict(nct=nct)
    out['shared'] = 1 + (d1 + nct + lsum(2 + s, nct) - 256) / 2
    out['uniform'] = log2(9) + (d1 + s + eG) / 2
    out['call'] = lsum(2 + (d1 + q + eF) / 2, (ns + s + eF) / 2)
    out['new'] = 1 + 2 * npr - 256
    out['chain'] = 2 * lsum(A, lsum(n + deg, 1 + A + (n + deg) / 2) / 2)
    out['fit'] = 2 * lsum(1 + (d + q) / 2, n, lsum(ns + s, n) / 2) + eF
    beta = 2 * lsum(1 + (d + q) / 2, n / 2)
    add = lsum(log2(3) + 2 * npr - 256, nct + lsum(nct, n) - 256, n + eG, out['chain'], out['fit'], nd + beta - 256)
    out['Q'] = lsum(add, out['shared'], out['uniform'])
    out['one'] = 2 * lsum(add / 2, out['uniform'], 2 + (d + nd + q - 256) / 2)
    # part 2 of Theorem 2' before its factor M_1: here N_r also counts the pairs of a seed and a name
    out['two'] = 1 + log2(N + 2) + beta + lsum(nr, epochs + log2(t), log2(extra)) - 256
    return out


def part1():
    print('100 validators, 2^20 epochs, seeds only, Q = D = 2^64, n = 2^60; advantages and failures set to zero')
    for name, t, apart in (('no copy', 1, False), ('2^10 join lists on one seed', 1024, False), ('2^10 seeds', 1024, True)):
        o = terms(100, 20, 64, 64, 60, t, apart)
        print(f"{name:28s} N_ct {o['nct']:.1f} | shared keys {up(o['shared'])} uniform keys {up(o['uniform'])} seed call {up(o['call'])}"
              f" new term {up(o['new'])} chain {up(o['chain'])} fit {up(o['fit'])} | eps_Q {up(o['Q'])} eps_1 {up(o['one'])} | 2(N+2) beta eps_G {up(o['two'])}")
        assert o['new'] < o['one'] - 80 and abs(o['Q'] - o['shared']) < 0.2
    o = terms(100, 20, 64, 64, 0, 1, False, extra=2)
    got = (round(o['nct'], 1), up(o['shared']), up(o['uniform']), up(o['call']))
    print('with no copy, the sizes of adaptive-seed-numbers.py:', got)
    assert got == (34.3, -44.8, -50.0, -56.8)
    bad = terms(100, 20, 64, 64, 0, 2, False, extra=2)
    got2 = (round(bad['nct'], 1), up(bad['shared']), up(bad['uniform']), up(bad['call']))
    print('control: one copy for each party does not give them:', got2)
    assert got2 != got


def best_guess(rule):
    """The best chance to name the unread string k, over all programs that see all tables. Four strings, three values.
    Party 1 ran on k, erased and fell, and its seed is shown in full. Party 3 has fallen too."""
    K, V = range(4), range(3)
    seen = defaultdict(lambda: [0] * 4)
    total = 0
    for k, seed1, seed3, other in product(K, V, V, V):
        for t1 in product(V, repeat=4):
            for t3 in product(V, repeat=4):
                o1, o3 = list(t1), list(t3)
                o1[k] = seed1 if rule == 'no hiding' else other
                o3[k] = seed3                                   # the entry of k at party 3 shows
                view = (seed1, tuple(o1), tuple(o3))
                if rule == 'served at 3, not hidden there':
                    view += (seed3,)                            # party 3 ran on k too, so its seed shows
                if rule == 'held by a fallen party, not counted as read':
                    view += (k,)
                if rule.startswith('supplied'):
                    view += (t3[0],)                            # party 3 ran on the supplied bytes 0, and honest code read at the bytes
                total += 1
                if rule == 'supplied, end at the fault' and k == 0:
                    continue                                    # the game has ended, and nothing is named
                seen[view][k] += 1
    return Fraction(sum(max(c) for c in seen.values()), total)


def part2():
    ok = best_guess('as in the proof')
    print('hidden set as in the proof: best guess', ok)
    assert ok == Fraction(1, 4)
    ok = best_guess('supplied, end at the fault')
    print('with supplied bytes and an end at the fault: best guess', ok)
    assert ok == Fraction(1, 4)
    for rule in ('supplied, no end at the fault', 'no hiding', 'served at 3, not hidden there', 'held by a fallen party, not counted as read'):
        b = best_guess(rule)
        print(f'control, {rule}: best guess {b} = {float(b):.3f}')
        assert b > Fraction(1, 4)


def coins_on_two_keys(bits, lists=64):
    """A twin deals under many join lists, which differ in the key at one place. Its coin reads the name of the list."""
    used = defaultdict(set)
    for key in range(lists):
        name = int.from_bytes(sha256(b'join list' + bytes([key])).digest(), 'big') >> (256 - bits)
        used[name].add(key)
    return sum(len(v) > 1 for v in used.values())


def part3():
    print('coins that serve two keys, names of 256 bits:', coins_on_two_keys(256), '; control, names of 6 bits:', coins_on_two_keys(6))
    assert coins_on_two_keys(256) == 0 and coins_on_two_keys(6) > 0


part1()
part2()
part3()
