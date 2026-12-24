"""Flurry against quantum queries: the small terms of Theorems 1 and 2, and a toy run on replayed ciphertexts.

Run: python3 quantum-flurry.py

Part 1 evaluates the terms of proofs/flurry-quantum.md. Part 2 shows on short strings why the hidden set must hold all secrets at
all addresses: with the smaller set a program that may query everything names a hidden input for certain, and with the full set
it does no better than a guess. Once the secrets are hidden, a key at a replayed address tells nothing of the keys of honest
pairs. Part 2 plays the ideal games of step 5 of section 3 on tables, with 8 bits for each hidden string and classical queries. No
KEM, signature or step of Pair and Join runs. Its checks, the sum of step 5 and the root inequality have controls that fail.
"""
from fractions import Fraction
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


def terms(q, d, qc, qs, qt, qe, npair, u):
    """All arguments and results are log2."""
    s = lsum(q, qc)
    nk = lsum(qe, npair)
    t = {}
    t['col'] = 2 + 2 * lsum(1 + (1 + d + q) / 2, qc / 2) + s - 512
    t['seed'] = 2 * lsum(1 + (d + q + qs) / 2, (1 + qc + qs) / 2) - 512
    t['key'] = 2 * lsum(1 + (d + q + nk) / 2, (lsum(qc, nk) + nk) / 2) - 256
    t['x'] = lsum(1 + (d + q + qs - 384) / 2, log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + q) / 2, qc))
    t['e'] = log2(3) + qc + qs - 384
    w = qs - 2281
    t['set'] = lsum((s + w) / 2, log2(3) + s + w)
    t['tags'] = qt - 255
    t['plant'] = u - 190
    t['xa'] = 1 + (d + q + qs - 512) / 2
    t['xK'] = 2 + (d + q + qe - 256) / 2          # without the advantage
    t['xP'] = 1 + (d + q + npair - 256) / 2
    t['eK'] = lsum(lsum(qc, qs) + qs - 512, t['key'], 2 * qe - 256)
    t['eP'] = lsum(qc + npair - 256, 2 * nk - 257)
    # step 5 of section 3: Never shown on secrets, Never shown on the stocks of keys, and a repeat among the keys in use
    t['parts'] = lsum(2 * lsum(1 + (d + q + qe) / 2, lsum(qc + qe, 2 * qe - 1) / 2) - 256,
                      2 * lsum(1 + (d + q + npair) / 2, (qc + npair) / 2) - 256, 2 * nk - 257)
    # the bounds with all advantages and failures set to zero, reading B
    z = lsum(qs - 383, t['set'], t['plant'])
    t['static'] = lsum(t['col'], t['seed'], t['key'], t['tags'], 2 * lsum(lsum(z, t['e']) / 2, t['x']))
    z2 = lsum(u + t['set'], t['plant'])
    y = 2 * lsum(lsum(z2, t['e'], t['eP'], t['tags']) / 2, t['x'], t['xP'], t['xK'])
    t['adaptive'] = lsum(t['col'], 2 * lsum(lsum(y, t['eK']) / 2, t['xa']))
    # the same with the advantage against ML-KEM priced by a search for the message
    kem = qe + 2 + d + q - 256
    y = 2 * lsum(lsum(z2, t['e'], t['eP'], t['tags']) / 2, t['x'], t['xP'], t['xK'], log2(weak(d)) + kem / 2)
    t['priced'] = lsum(t['col'], 2 * lsum(lsum(y, t['eK'], 1 + kem) / 2, t['xa']))
    return t


def void(d, key, **kw):
    """The log2 Q at which the small terms pass 1, rounded down to tenths."""
    q = max(d, 64.0)
    while terms(q + 0.1, d, **kw)[key] < 0:
        q += 0.1
    return q


def part1():
    rows = [('one list of 25', log2(25 * 24), log2(25), 30), ('2^15 lists of 25', log2(25 * 24) + 15, log2(25) + 15, 30),
            ('Q_e = 2^30', 30, 30, 40)]
    print('log2 of the terms at Q = 2^128, Q_c = 2^80, Q_s = Q_t = 2^64')
    for name, qe, npair, u in rows:
        for d in (40, 64):
            kw = dict(qc=80, qs=64, qt=64, qe=qe, npair=npair, u=u)
            t = terms(128, d, **kw)
            print(f"{name:18s} D=2^{d}: col {t['col']:.1f} seed {t['seed']:.1f} key {t['key']:.1f} x^2 {2 * t['x']:.1f} "
                  f"e {t['e']:.1f} set {t['set']:.1f} plant {t['plant']:.1f} | static {t['static']:.1f} void from "
                  f"{void(d, 'static', **kw):.1f} | adaptive {t['adaptive']:.1f} void from {void(d, 'adaptive', **kw):.1f}"
                  f" | with ML-KEM at the price of a search {t['priced']:.1f}")
            assert abs(t['static'] - t['key']) < 0.1, 'the search for a secret or a key leads the static terms'
            assert t['parts'] <= t['key'] + 1e-9, 'the parts of step 5 sum to at most the printed term'
    # the sum of step 5 on random counts, and a control that leaves the keys out of the printed term
    r = random.Random(2)
    runs = [dict(q=r.uniform(0, 140), d=r.uniform(0, 64), qc=r.uniform(0, 100), qe=r.uniform(0, 90), npair=r.uniform(0, 90)) for _ in range(10000)]
    fits = sum(t['parts'] <= t['key'] + 1e-9 for t in (terms(qs=64, qt=64, u=40, **k) for k in runs))
    short = sum(terms(qs=64, qt=64, u=40, **k)['parts'] <= terms(qs=64, qt=64, u=40, **k | {'npair': -99})['key'] + 1e-9 for k in runs)
    print(f'the parts of step 5 stay within the term: {fits} of 10000; control with secrets alone in the term: {short} of 10000')
    assert fits == 10000 and short < 10000
    for d in (32, 40, 64):
        c = weak(d)
        print(f'weak tests at depth 2^{d}: c = {c:.2f}, log2(c^2 + 2) = {log2(c * c + 2):.1f}')
    assert abs(weak(32) - 11.26) < 0.01 and weak(40) <= 0.472 * 40 * log(2) + 1
    # Lambda at U = 2^40 and Q_s = 2^64, and Lambda' at U = 2^40
    one = log(1 + 2.0 ** -40) * 2.0 ** -37 + 8 * 2.0 ** -100.4
    print(f"log2(ln Lambda) = {log2(one * (2.0 ** 64 + 2.0 ** 40)):.1f}, log2(ln Lambda') = {log2(one * 2.0 ** 64):.1f}")
    # nonces in cores of charged requests: nu_D^2 B / 49 for the last D of each row (Table 1 of specs/flurry.md)
    rowsB = {3: 1441100, 5: 849300, 10: 403500, 16: 265100, 25: 164900, 40: 99400, 64: 64700, 100: 39300, 128: 29700}
    worst = max(Fraction(D * D * B, 49) for D, B in rowsB.items())
    print(f'nonces in cores of one key: at most 2^{log2(worst):.2f}')
    assert worst + 1 < 2 ** 24
    # control: the root inequality holds, and fails on most samples with half the step
    r = random.Random(1)
    ok = bad = 0
    for _ in range(10000):
        a, x, e = r.random(), r.random(), r.random()
        ok += sqrt((a + x) ** 2 + e) <= sqrt(a * a + e) + x + 1e-12
        bad += sqrt((a + x) ** 2 + e) <= sqrt(a * a + e) + x / 2
    print(f'root inequality: {ok} of 10000; control with half the step: {bad} of 10000')
    assert ok == 10000 and bad < 10000


def cell(r, bits, tab, x):
    if x not in tab:
        tab[x] = r.randrange(2 ** bits)
    return tab[x]


def secrets(full, replay, runs, bits=8, count=4, tags=3, seed=7):
    """The ideal game of the step on secrets. An input of pair-key is (secret, address), and ciphertext e was made for address e.
    The set S holds the inputs at which the shown oracle differs from the real one. With full, S holds each secret at all
    addresses. Else it holds secret e at address e alone, and the oracle shows the private table at secret e under other
    addresses. After a replay of e at the address 'c', the receiver sends tags under the key from the private table. The program
    may query all inputs. It wins if it names an input of S."""
    r = random.Random(seed)
    wins = 0
    for _ in range(runs):
        S = r.sample(range(2 ** bits), count)
        base, private, keyed = {}, {}, {}
        def pair_key(s, address):
            if not full and s in S and S.index(s) != address:
                return cell(r, 32, private, (S.index(s), address))
            return cell(r, 32, base, (s, address))
        tag = lambda key, word: cell(r, bits, keyed, (key, word))
        e = r.randrange(count)
        guess = r.randrange(2 ** bits)
        if replay:
            shown = [tag(cell(r, 32, private, (e, 'c')), w) for w in range(tags)]
            fits = [s for s in range(2 ** bits) if all(tag(pair_key(s, 'c'), w) == shown[w] for w in range(tags))]
            if fits:
                guess = fits[0]
        wins += (guess in S) if full else (guess == S[e])
    return wins / runs


def keys(hashed, runs, bits=8, lists=4, seed=8):
    """The ideal game of the step on keys, for one pair of places on several lists. The program replays ciphertext e at the
    address 'c', reads the key that the receiver stores there, and names it. It wins if this is a key of an honest pair."""
    r = random.Random(seed)
    wins = 0
    for _ in range(runs):
        private = dict(((e, e), k) for e, k in enumerate(r.sample(range(2 ** bits), lists)))
        e = r.randrange(lists)
        read = cell(r, bits, private, (e, 'c' if hashed else e))
        wins += read in [private[(e, e)] for e in range(lists)]
    return wins / runs


def part2():
    a, b, c = secrets(False, True, 400), secrets(False, False, 4000), secrets(True, True, 4000)
    print(f'small set, with a replay: names a hidden input with chance {a:.3f}')
    print(f'small set, no replay (control): {b:.4f}, against 1/256 = {1 / 256:.4f}')
    print(f'full set, with a replay: {c:.4f}, against 4/256 = {4 / 256:.4f}')
    assert a > 0.99 and b < 0.01 and c < 0.03
    d, e = keys(True, 20000), keys(False, 400)
    print(f'a read after a replay gives the key of an honest pair: {d:.4f}, against 4/256; control with no hash: {e:.3f}')
    assert d < 0.02 and e == 1


if __name__ == '__main__':
    part1()
    part2()
