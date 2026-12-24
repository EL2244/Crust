#!/usr/bin/env python3
"""Yedoma beside second committees: late falls and terms of proofs/second-committees-seeds.md.

Command: python3 calc/security/second-committees-yedoma.py   (from code/; exit code 0 if each case ends as wanted)

Part 1: a list has erased its places, and its machines keep their ML-KEM seeds. E holds the places whose stores were read, and
X the machines that fall after the erasure. A pair key opens if an end lies in E or both lie in X. A seed opens at a holder in
E, or under an open pair key of its maker with another holder (Algorithm 6 of specs/seed-engine.md).
Part 2: the terms that many lists change, as base-2 logarithms, by the formulas of proofs/seed-engine-adaptive.md and
proofs/seed-engine-quantum.md.
"""
import sys
from itertools import combinations
from math import ceil, comb, cosh, log, log2, sinh, sqrt

ok = True
def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")

def maker(n, U):
    rest = [j for j in range(n) if j not in U]
    return rest[sum(U) % len(rest)]
def stands(n, f, E, X):
    """Some set C of f holders keeps its seed and all pair keys outside it hidden."""
    pair = lambda a, b: a in E or b in E or (a in X and b in X)
    for U in combinations(range(n), f):
        out, m = [j for j in range(n) if j not in U], maker(n, U)
        if not any(j in E for j in out) and not any(pair(a, b) for a, b in combinations(out, 2)):
            assert not any(pair(m, v) for v in out if v != m)
            return True
    return False
def all_seeds(n, f, E, X):
    pair = lambda a, b: a in E or b in E or (a in X and b in X)
    def opens(U):
        out, m = [j for j in range(n) if j not in U], maker(n, U)
        return any(j in E for j in out) or any(pair(m, v) for v in out if v != m)
    return all(opens(U) for U in combinations(range(n), f))
def cases(n, e, x):
    for E in combinations(range(n), e):
        for X in combinations([j for j in range(n) if j not in E], x):
            yield set(E), set(X)
print("1. late falls")
for n, f in ((3, 1), (4, 1), (5, 2), (7, 2), (7, 3), (9, 4), (10, 3)):
    free = all(stands(n, f, E, X) for e in range(f + 1) for E, X in cases(n, e, f + 1 - e))
    lost = sum(all_seeds(n, f, E, X) for E, X in cases(n, f, 2)), sum(1 for _ in cases(n, f, 2))
    want(f"{f} of {n}: f + 1 falls of which one or more come late leave a hidden set", free, True)
    want(f"    control, f stores and two late falls open all seeds in {lost[0]} of {lost[1]} choices", lost[0] > 0, True)
    want("    control, f + 1 stores leave a hidden set", any(stands(n, f, E, X) for E, X in cases(n, f + 1, 0)), False)

q, p, DEL = 8380417, 1021, -512.0
def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))
root = lambda x, e: 2 * add(x, e / 2)
up = lambda x: "%.1f" % (ceil(min(0, x) * 10 - 1e-9) / 10)
LQ, LP, TH = log2(q), log2(p), log2(1.07)      # TH is theta^Q, on all terms in the bracket of a theorem
CALL, TREE = log2(14) + add(-256, -11 * LQ, -26 * LP), -255
LINK = add(-9 * LQ, log2(q + 1) + 43 - 256, -20 * LP)

def classical(N, f, lists, r, k, printed=False):
    """2^128 calls, 2^64 batches, 2^75 tests, each PRF term as a search for one key. Lists, set-ups of a list and keys of a list."""
    once, tests, lk, core, key = add(log2(3) - 256, 128 + CALL), 75 + add(-256, -11 * LQ), 64 + LINK, -123.6, -128
    lam = log2(comb(N, f))
    prf, cell = r + log2(N * (N - 1) + 1) + key, r + log2((N - f) * (N - f - 1) + 1) + key
    static = add(once, tests, lk, lists + k + TH + core, lists + (prf if printed else r + log2(N * (N - 1) + N + 2) + key))
    oracle = add(once, tests, lk, lists + k + TH + core, 2 + key)
    each = lambda j: lists + log2(comb(N, j)) + add(tests, lk, k + TH + core, r + log2((N - j) * (N - j - 1) + 3) + key, once if printed else -1e9)
    guess = add(*map(each, range(f + 1)), *([] if printed else [once, lists + r + log2(N * (N - 1)) + key]))      # a set of j leaves the keys among N - j
    part_b = add(once, lists + prf, 1 + key, lists + lam + add(tests, cell, lk, key), lists + k + lam + TH + add(core, tests, cell))
    return static, oracle, guess, part_b

def hc(eps, Q, D, n, w=2**20, nu=2**16):
    s = add(Q, n)
    g, lam = add(eps / 2, (log2(w * nu + 2) + s + DEL) / 2), (log2(nu + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, n + lam)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)
def c_d(D):
    ln = D * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 80))

def quantum(N, f, D, priced, nct, ndec, lists=0, r=0, k=0, npk=None, Q=128, n=100, ns=67):
    """Static with F as an oracle, pads set late, and one carrier with a PRF. The stock term and core(0) are put to zero.
    nct counts cells and npk pair keys, which are fewer where keys last."""
    s, npk = add(Q, n), nct if npk is None else npk
    u, v, th = (D + Q) / 2 - 128, s / 2 - 128, 2 * add(1 + (D + Q) / 2, n / 2)
    adv, sw = (2 + 2 * u if priced else -1e9), s + ns + DEL
    luck = root(sw / 2, add(hc(CALL, Q, D, n), hc(TREE, Q, D, n), n + ns + DEL, sw))
    col = 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + s + DEL
    rest = add(col, 76 + add(-256, -256, -11 * LQ), log2(1.02) + 62 + LINK, -256)
    x0, e0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2), add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, e: root(x0, add(e0, e1, root(x, e)))
    kem, sets = nct + adv, log2(comb(N, f))
    static = add(luck, wrap(kem, add(2 + u, 0.5 + add(npk, ndec) + v), add(rest, log2(3) + th - 256, add(log2(5) + n, 2 * nct) - 256)))
    xk, ek = add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256)
    seeds = lists + r + sets
    x1 = add(1.5 + u, v + npk / 2, 1 + u, v + seeds / 2, x0)
    e1 = add(2 + n - 256, s + add(npk, seeds) - 256, 2 * add(npk, seeds) - 256, e0)
    pads = add(luck, wrap(ek, add(xk, x1), add(e1, rest)))
    big = lists + k + log2(1.07)
    cell = sets + add(lists, big) + add(rest, r + log2((N - f) * (N - f - 1) + 1) + adv)
    plain = add(luck, wrap(ek, xk, add(cell, lists + r + log2(N * (N - 1)) + adv, big + log2(N / (N - f)) + root(add(xk, x0), add(ek, e0)))))
    return static, pads, plain

print("2. terms, 8 of 25")
one = log2(600)
want("control, classical, one set-up and key, printed -118.4 -120.7 -98.4 -98.7 for the static bound, an oracle, the guess and one carrier", " ".join("%.1f" % x for x in classical(25, 8, 0, 0, 0, True)), "-118.4 -120.7 -98.4 -98.7")
want("control, depth 2^64, printed -54.8 -49.3 -46.6", " ".join(map(up, quantum(25, 8, 64, False, one, one))), "-54.8 -49.3 -46.6")
want("control, priced, printed -52.4 -43.5 -32.7", " ".join(map(up, quantum(25, 8, 64, True, one, one))), "-52.4 -43.5 -32.7")
want("control, a count of half the ciphertexts gives the printed figures", " ".join(map(up, quantum(25, 8, 64, True, one - 1, one))) == "-52.4 -43.5 -32.7", False)
for lists in (10, 20):
    r = k = 2
    print(f"2^{lists} lists, four set-ups and four key generations on each; the factor on the stock signer is 2^{lists + k}")
    print("  classical: static with a PRF %.1f, F as an oracle %.1f, the guess %.1f, one carrier with a PRF %.1f" % classical(25, 8, lists, r, k))
    for name, nct in (("a key for each list", lists + r + one), ("2^10 lasting keys, each in up to all lists", 10 + lists + r + log2(24))):
        print("  %s: cells 2^%.1f, failures 2^%.1f" % (name, nct, nct - 174.8))
        for D in (40, 64):
            a, b = (quantum(25, 8, D, pr, nct, lists + r + one, lists, r, k, lists + r + one) for pr in (False, True))
            print("    depth 2^%d: static %s (%s), pads set late %s (%s), one carrier with a PRF %s (%s), search %d" % (
                D, up(a[0]), up(b[0]), up(a[1]), up(b[1]), up(a[2]), up(b[2]), D + 128 - 225))
for D in (40, 64):
    first = next(x for x in range(10, 80) if quantum(25, 8, D, False, one, x)[0] > D + 128 - 225)
    print(f"one list, depth 2^{D}: the static bound passes the search at 2^{first} decapsulations in set-ups of strangers")
sys.exit(0 if ok else 1)
