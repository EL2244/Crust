"""Nilas under copies, against quantum queries: the small terms, and two toys on steps of the proof.

Run: python3 resets-lift-short-keys.py

Part 1 evaluates the terms of proofs/resets-lift-short-keys.md. Part 2 counts exactly the step that draws the key of a seal
ahead. Part 3 shows why a seed must be hidden under all labels.
The toys hold no protocol: hashes are random tables on values of a few bits.
Each toy has a control that fails.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import cosh, log, log2, pi, sinh, sqrt
import random


def lsum(*xs):
    """log2 of a sum of powers of two."""
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def weak(d):
    """The constant of weak tests at depth 2^d."""
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def collide(q, d, qc, bits):
    return 2 + 2 * lsum(1 + (1 + d + q) / 2, qc / 2) + lsum(q, qc) - bits


def collide_least(q, d, qc, bits):
    """The smaller of the two forms of the rule Collide."""
    return min(collide(q, d, qc, bits), 2 * lsum(1 + (1 + d + q) / 2, qc) + lsum(q, qc) - bits)


def terms(q, d, qc, qs, qt, qe, npair, u, n, tt, k0=1):
    """All arguments and results are log2. n counts the points of one Nilas origin, tt is the threshold, k0 the factor K."""
    s = lsum(q, qc)
    nk = lsum(qe, npair)
    t = {'col': collide(q, d, qc, 512)}
    t['seed'] = 2 * lsum(1 + (d + q + qs) / 2, (1 + qc + qs) / 2) - 512
    t['key'] = 2 * lsum(1 + (d + q + nk) / 2, (lsum(qc, nk) + nk) / 2) - 256
    t['x'] = lsum(1 + (d + q + qs - 384) / 2, log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + q) / 2, qc))
    t['e'] = log2(3) + qc + qs - 384
    t['tags'] = qt - 255
    sett = lambda w: lsum((s + w) / 2, log2(3) + s + w)
    t['euf'] = lsum(1 + 2 * lsum(1 + (d + q) / 2, qc / 2) - 256, 2 * qs - 257)      # for one identity key, Q_v = Q_s
    t['xN'] = log2(5) + (d + q + qs - 512) / 2
    t['eN'] = log2(5) + qc + qs - 512
    t['xL'] = 2 + (d + q - 256) / 2
    t['eL'] = lsum(1 + qc, qt) - 256
    t['srch'] = 2 * lsum(1 + (d + q) / 2, qc / 2) + u - 384
    t['xK'] = 2 + (d + q + qe - 256) / 2          # without the advantage
    t['xa'] = 1 + (d + q + qs - 512) / 2
    t['xP'] = 1 + (d + q + npair - 256) / 2
    t['eK'] = lsum(lsum(qc, qs) + qs - 512, t['key'], 2 * qe - 256)
    t['eP'] = lsum(qc + npair - 256, 2 * nk - 257)
    eKN = lsum(t['eN'], t['key'], 2 * qe - 256)
    # the bounds with all advantages and failures set to zero
    zN = u + k0 + sett(n - 2262)
    t['T1'] = lsum(t['col'], 2 * lsum(lsum(zN, t['e'], t['eN']) / 2, t['x'], t['xN']))
    kem = qe + 2 + d + q - 256                    # the advantage against ML-KEM priced by a search for the message
    for name, k in (('T4', None), ('T4p', kem)):
        root = [lsum(zN, t['e'], t['eL'], t['eP'], t['srch']) / 2, t['x'], t['xL'], t['xP'], t['xK']] + ([log2(weak(d)) + k / 2] if k else [])
        t[name] = lsum(t['col'], 2 * lsum(lsum(2 * lsum(*root), eKN, *([1 + k] if k else [])) / 2, t['xN']))
    z5 = u + k0 + lsum(qs - 383, sett(qs - 2281))
    t['T5'] = lsum(t['col'], t['seed'], t['key'], t['tags'], 2 * lsum(lsum(z5, t['e']) / 2, t['x']))
    t['T6s'] = lsum(t['col'], t['seed'], t['key'], t['tags'], 2 * lsum(lsum(u + k0 + sett(qs - 2281), t['e']) / 2, t['x']))
    z6 = tt + u + k0 + sett(qs - 2281)
    for name, k in (('T6', None), ('T6p', kem)):
        root = [lsum(z6, t['e'], t['eP'], t['tags']) / 2, t['x'], t['xP'], t['xK']] + ([log2(weak(d)) + k / 2] if k else [])
        t[name] = lsum(t['col'], 2 * lsum(lsum(2 * lsum(*root), t['eK'], *([1 + k] if k else [])) / 2, t['xa']))
    return t


def void(f, start):
    """The least log2 Q, in tenths, from which f passes 1."""
    k = round(10 * start)
    while f(k / 10) < 0:
        k += 1
    return k / 10


def part1():
    print('log2 of the terms at Q = 2^128, Q_c = 2^80, Q_s = Q_t = 2^64, U = 2^40, n = 2^13, T = 17')
    rows = [('one list of 25', log2(600), log2(25)), ('2^15 lists of 25', log2(600) + 15, log2(25) + 15)]
    for name, qe, npair in rows:
        for d in (40, 64):
            kw = dict(qc=80, qs=64, qt=64, qe=qe, npair=npair, u=40, n=13, tt=log2(17))
            t = terms(128, d, **kw)
            print(f"{name:16s} D=2^{d}: euf {t['euf']:.1f} col {t['col']:.1f} x^2 {2 * t['x']:.1f} xN^2 {2 * t['xN']:.1f} "
                  f"xL^2 {2 * t['xL']:.1f} srch {t['srch']:.1f} eN {t['eN']:.1f} eL {t['eL']:.1f} key {t['key']:.1f}")
            print(' ' * 24 + ' '.join(f"{k} {t[k]:.1f} (void from {void(lambda q: terms(q, d, **kw)[k], max(d, 64.0)):.1f})"
                                      for k in ('T1', 'T4', 'T5', 'T6s', 'T6')) + f" | priced T4 {t['T4p']:.1f} T6 {t['T6p']:.1f}")
    # the factor K up to which each column moves by under 0.05 bit, over all rows
    for key in ('T1', 'T4'):
        top = min(next(k for k in range(1, 2000) if terms(128, d, k0=k + 1, **kw)[key] - terms(128, d, **kw)[key] >= 0.05)
                  for d in (40, 64) for _, qe, npair in rows
                  for kw in [dict(qc=80, qs=64, qt=64, qe=qe, npair=npair, u=40, n=13, tt=log2(17))])
        print(f'{key} stands up to log2 K = {top}')
    kw = dict(qc=80, qs=64, qt=64, qe=log2(600), npair=log2(25), u=30, n=13, tt=0)
    # the constant 5 in x_N and e_N, and a control at 4
    print(f'2(1 + sqrt 2) = {2 * (1 + sqrt(2)):.3f}, 3 + 3/2 = 4.5; both at most 5, and above the control 4')
    assert 2 * (1 + sqrt(2)) <= 5 and 4.5 <= 5 and not 2 * (1 + sqrt(2)) <= 4
    t = terms(128, 40, **kw)
    print(f"EUF+ beside a search for the seed of the key (4 D Q 2^-256 = 2^{2 + 168 - 256}): the sum is "
          f"{lsum(t['euf'], -86) + 86:.2f} bits larger")
    for bits in (256, 384, 512):
        out = [f"D=2^{d}: 2^{collide(128, d, 80, bits):.1f} at Q = 2^128, void from 2^{void(lambda q: collide(q, d, 80, bits), 80.0):.1f}"
               for d in (40, 64)]
        print(f"Collide on handles of {bits // 8} bytes: " + '; '.join(out)
              + f"; D = Q: void from 2^{void(lambda q: collide(q, q, 40, bits), 40.0):.1f}")
    print('the smaller form of the rule on 32 bytes at Q_c = 2^80, void from: '
          + ', '.join(f"2^{void(lambda q: collide_least(q, d or q, 80, 256), 80.0):.1f} at D = {f'2^{d}' if d else 'Q'}" for d in (40, 64, 0)))


def seal_views(game, order, release_at_fall=True, open_test=False):
    """Place 1 binds first, on one request. Then places 2 and 3 send their tag ('s') or fall ('f') in the given order, and both
    moves show the tag. A fall of place 1 shows both tags and the opening. Tags, keys, openings and cells have two bits. The view
    holds, at each time, the whole table that the oracle shows and the key on which the oracle of Answer says yes, if any.
    Gives, for each time, the counts of (view, key, opening, hidden)."""
    M, out = range(4), [Counter() for _ in range(len(order) + 1)]
    for base in product(M, repeat=4):
        for cell, kappa, a3, op in product(M, repeat=4):
            if game == 'real':                    # tags are drawn, and the key is their sum
                a2, table = kappa, base
                key = a2 ^ a3
                if cell:
                    continue
                sealed = op ^ table[key]
            else:                                 # the key is drawn ahead, and the unsent tag of place 2 takes the difference
                key, a2 = kappa, kappa ^ a3
                table = tuple(cell if k == key else base[k] for k in M)
                sealed = op ^ cell
            view, done = (sealed,), []
            for time in range(len(order) + 1):
                closed = len(done) == 2 or (1, 'f') in done
                released = closed and (release_at_fall or done[-1][1] == 's')
                shown = table if game != 'hidden' or released else base
                view = view + (shown, key if game != 'hidden' or released or open_test else None)
                out[time][(view, key, op, not released)] += 4 if game == 'real' else 1
                if time < len(order):
                    done.append(order[time])
                    view = view + (order[time], {1: (a2, a3, op), 2: a2, 3: a3}[order[time][0]])
    return out


def best(counts, field):
    """The best chance of naming a hidden value from the view."""
    by, total = defaultdict(Counter), 0
    for k, c in counts.items():
        total += c
        if k[3]:
            by[k[0]][k[field]] += c
    return Fraction(sum(max(v.values()) for v in by.values()), total)


def part2():
    orders = [((a, x), (b, y)) for a, b in ((2, 3), (3, 2)) for x in 'sf' for y in 'sf']
    orders += [((1, 'f'),)] + [((a, x), (1, 'f')) for a in (2, 3) for x in 'sf']
    same = all(seal_views('real', o) == seal_views('ahead', o) for o in orders)
    hid = [seal_views('hidden', o) for o in orders]
    key, op = (max(best(c, f) for v in hid for c in v) for f in (1, 2))
    late = min(max(best(c, 1) for c in seal_views('hidden', o, release_at_fall=False)) for o in orders if o[-1][1] == 'f')
    test = min(best(seal_views('hidden', o, open_test=True)[0], 1) for o in orders[-3:])
    differ = any(seal_views('real', o) != seal_views('hidden', o) for o in orders)
    print(f'seal: real and drawn ahead agree in {len(orders)} orders: {same}; control, real against hidden differ: {differ}')
    print(f'seal: best chance of naming a hidden key {key}, a shut opening {op}; control with no release at a fall: {late}; '
          f'control with an oracle of Answer that never refuses the key: {test}')
    assert same and differ and key == op == Fraction(1, 4) and late == test == 1


# What a step shows later, with its bits, and the unknown bits beside the seed. One bit stands for 8 bytes, and images are cut to 32 bits.
SHOWS = [('draw-share, opening and image', 6 + 32, 0), ('draw-nonce, opening alone', 6, 0), ('draw-nonce, opening and image', 6 + 32, 0),
         ('handle, one', 4, 0), ('handle, three on a seed served again', 12, 0),
         ('pair-coin, one ciphertext', 4, 4), ('pair-coin, four ciphertexts', 16, 4)]


def seeds(bare, shows, unknown, runs, bits=8, count=4, seed=5):
    """The game after the first step. A fresh seed that has not shown serves steps under one label. The lasting secret and the
    hedge beside it are known, and so is the half of the seed of the KEM key that the public key fixes. Honest code reads a
    private table or, with bare, the oracle. The program may query all inputs, and wins if it names a seed that has not shown."""
    r, wins = random.Random(seed), 0
    for _ in range(runs):
        fresh = r.sample(range(2 ** bits), count)
        oracle = {(x, y): r.getrandbits(shows) for x in range(2 ** bits) for y in range(2 ** unknown)}
        shown = oracle[fresh[0], r.randrange(2 ** unknown)] if bare else r.getrandbits(shows)
        fits = Counter(x for (x, y), v in oracle.items() if v == shown) or Counter(range(2 ** bits))
        wins += r.choice([x for x, c in fits.items() if c == max(fits.values())]) in fresh
    return wins / runs


def part3():
    hidden = [seeds(False, shows, unknown, 1000 >> unknown // 2) for _, shows, unknown in SHOWS]
    bare = {name: seeds(True, shows, unknown, 1000 >> unknown // 2) for name, shows, unknown in SHOWS}
    print(f'seeds hidden under all labels: named with chance {min(hidden):.3f} to {max(hidden):.3f}, against 4/256 = {4 / 256:.3f}')
    print('seeds, control with one label left bare: ' + '; '.join(f'{name} {v:.2f}' for name, v in bare.items()))
    assert max(hidden) < 0.04 and all(bare[name] > 0.9 for name, shows, unknown in SHOWS if shows >= 12 + unknown)


if __name__ == '__main__':
    part1()
    part2()
    part3()
