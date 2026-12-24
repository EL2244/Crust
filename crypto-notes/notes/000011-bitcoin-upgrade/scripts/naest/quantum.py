#!/usr/bin/env python3
"""The levels that Appendix K's theorems give against quantum attackers.

The attacker makes q quantum queries to each hash function and to AES. Signing is randomized, and no
message is signed twice under one key. Each advantage has its value for an ideal cipher, from note 000006's
proof paper or from Appendix K. An entry is log2 of the q at which the bound reaches 1.

    python3 quantum.py    (needs mpmath, numpy and cryptography, and note 000006 beside this note)
"""

import os
import sys
from functools import cache
from collections import Counter
from itertools import count, permutations, product

import numpy as np
from mpmath import binomial, exp, factorial, log, mpf, sqrt

NOTE_000006 = os.environ.get("NOTE_000006", "../../../000006-faest")
sys.path.insert(0, NOTE_000006 + "/faest-v3-security/python/bounds")
import qrom
from parameters import ETA, SETS, TWO, ParamSet, threshold
from variant import mean_fullest_salt

N, K = TWO**128, TWO**126
N1, N2 = TWO**1088, TWO**448  # the first two challenge spaces
FAEST = [p for p in SETS if p.lam == 128]
OURS = [ParamSet(p.name, 128, 2240 if p.em else 2560, p.tau, p.grind, p.t_open, p.n_mult) for p in FAEST]


# ---- The terms of Theorem 7.2 of note 000006, with c classical cipher calls ----


def tree(p, q, c, qs, one_key):
    """A2 as the three parts of Theorem A.14, and A5. With one_key, both come from security under one key."""
    if one_key:
        a5 = qrom.distinct_blocks(p, qs) * ((p.D + 2) * (16 * q**2 + 2 * c) / N + TWO**-p.ell)
        return p.tau * qs * (16 * q**2 + 2 * c + 2 * qs * p.B) / N, 0, 0, a5
    theta = 128 * qs * p.B / N
    eps0 = (96 * q**2 + 12 * c + mpf("2.02") * theta * (c + qs * p.B)) / N
    eps0 += 2 * qs * p.B * theta**3 / 24 + qs * p.B**2 / N**2
    R = 3 * qs * p.B * sqrt(128 * q) / N
    return eps0, R, N**3 / factorial(129), TWO ** (14 if p.em else 20) / N


def reprogramming(p, q, qs, a5):
    r2 = 2 * qs * (sqrt((q + qs) * a5 / N) + sqrt((q + qs) / N1) + sqrt((q + TWO**32 * qs) / N2))
    r5 = 2 * qs * sqrt((q + 2 * p.n_mult * qs) * p.K / N**2) + sqrt(1 / N)
    return r2, r5


def soundness(p, q, qs, a3, chosen_key=True):
    """eps_fs + eps_amb + eps_pre. With chosen_key, the message hash joins the compressed oracles."""
    Q0 = (q + qs + 1) * chosen_key
    Q1 = q + (p.tau + 1) * (qs + 1)
    Q = Q0 + Q1 + 3 * (q + 1)
    eps1, eps2 = mpf(17) / 96 * TWO ** (-128 - 3 * p.grind), (1 + TWO**-38) / N
    rounds = sqrt(10 * (eps1 + 2 * Q / N1)) + sqrt(10 * (eps2 + 2 * Q / N2)) + sqrt(70 / N)
    fs = ((Q0 + Q1) * sqrt(20 * Q / N**2) + (q + 1) * rounds) ** 2
    amb = a3 if p.em else 2 * p.tau / N * (sqrt(q + qs + 1) + sqrt(q * (q + 1))) ** 2
    return fs + amb + 16 * (q + 1) ** 2 * qs * (1 / N1 + 1 / N2)


def theorem_7_2(p, q, qs, one_key):
    """These terms, assembled as note 000006 does for FAEST. Only a check that they are that note's."""
    c = (qs + 1) * p.W
    eps0, R, delta_K, a5 = tree(p, q, c, qs, one_key)
    a2 = eps0 if one_key else (1 + ETA) * eps0 + (1 + 1 / ETA) * R**2 + delta_K
    a1 = (64 * (3 * q) ** 2 + 8 * (c + (2 * p.n_mult + 1) * (qs + 1))) / (3 * N) * (2 if p.em else 1)
    r2, r5 = reprogramming(p, q, qs, a5)
    Gamma = qrom.distinct_blocks(p, qs) * (1 + ETA) ** p.n_h

    def Omega(eps):
        key_only = mpf("2.01") * 130 * ((1 + ETA) * eps + a1) / (1 - (1 + ETA) * p.rho)
        return (sqrt(Gamma * ((sqrt(key_only) + r5) ** 2 + p.n_h * a2)) + r2) ** 2

    forging = Omega(soundness(p, q, qs, qrom.a3_heuristic(p, q, c), False)) + qrom.sharing(p, qs)[1]
    return 10 * (q + qs + 1) ** 3 / N**2 + (sqrt(forging) + 2 * q * sqrt(Omega(0) / N)) ** 2


for p in FAEST:
    for q, qs, one_key in ((50, 20, False), (54, 40, False), (45, 20, True), (35, 40, True)):
        ours = theorem_7_2(p, TWO**q, TWO**qs, one_key)
        assert abs(ours / qrom.bound(p, TWO**q, TWO**qs, "distinct", prp=one_key) - 1) < 1e-9


# ---- Appendix K ----

fullest = cache(mean_fullest_salt)


@cache
def repeats(n):
    """An upper bound on the mean of the largest multiplicity among n uniform inputs or n uniform outputs."""
    total = 0
    for m in count(1):
        term = min(1, 2 * N * binomial(n, m) / N**m)
        total += term
        if term < 1e-9:
            return total + term


class Game:
    """W wallets, qs signatures and A addresses in all."""

    def __init__(self, p, W, qs, A, one_key=False, repeated=1):
        self.p, self.W, self.qs, self.A, self.one_key, self.repeated = p, W, qs, A, one_key, repeated
        self.M, self.delta_M = qrom.sharing(p, qs)
        # Signing and verifying with their key tests, address keys, and key generation, cut off after 2^27 tries.
        self.c = (qs + 1) * (p.W + 4 * self.M * p.n_mult + 4) + 4 * A + TWO**27 * W

    def search(self, p):
        return (16 * p**2 + 2 * self.c) / K

    def eps_X(self, p):  # also eps_t
        return (fullest(int(self.W)) + 1) * self.search(p) + self.W / TWO**63

    def eps_f(self, p, keys):
        return 2 * repeats(2 * keys) * self.search(p) + keys / TWO**127 + keys**2 / TWO**252

    def eps_sim(self, q):  # less the chance that a signer runs out of counters, below 2^-44000 (note 000006)
        p, qs = self.p, self.qs
        eps0, R, delta_K, a5 = tree(p, q, self.c, qs, self.one_key)
        r2, r5 = reprogramming(p, q, qs, a5)
        collisions = 10 * (q + qs + 1) ** 3 / N**2 + 10 * (q + qs + self.A + 1) ** 3 / N**4
        return (
            collisions + 8 * self.repeated * q**2 / N + self.delta_M + 2 * r2
            + p.n_h * (eps0 + R + delta_K) + qrom.distinct_blocks(p, qs) - 1 + qs / N + 2 * r5
        )

    def eps_zk(self, q):  # A query to H_5 needs M tests of two AES calls, computed and undone.
        delta, eps_t = self.W / TWO**123, self.eps_X((1 + 4 * self.M) * q)
        return self.eps_sim(q) + delta + eps_t + self.W / TWO**129 + self.eps_X(q)

    def eps_ss(self, q, calls):
        return soundness(self.p, q, self.qs, qrom.a3_proven(self.p, calls, self.c))

    def viewers(self, q):
        return self.eps_zk(q) + 12 * self.eps_ss(q, q) + 16 * self.eps_X(q) + 16 * self.eps_f(q, self.A) + 9 / K

    def unlinkable(self, q):
        eps_H = 8 * (q + self.qs) ** 2 * self.A / N**2 + self.A**2 / TWO**257
        return self.eps_zk(q) + eps_H + self.eps_f(q, self.A) + 9 / K

    def payers(self, q, small_range=True):
        # Here q also counts the addresses of requests. An answer of H takes 2 calls to the function under
        # test and 4 to AES, or else 8 to AES.
        if small_range:
            eps_f = 36 * sqrt((2 * q) ** 3 * self.search(7 * q) / N) + 514 * self.search(7 * q)
        else:
            eps_f = 2 * self.search(5 * q)
        return self.eps_zk(q) + 12 * self.eps_ss(q, 9 * q) + 16 * self.eps_X(q) + 16 * eps_f + 9 / K

    def isolation(self, q):  # one wallet and M = 1; a test takes one AES call
        rest = 12 * self.eps_ss(q, q) + 16 * self.eps_X(3 * q) + 16 * self.eps_f(3 * q, self.A)
        return self.eps_sim(q) + 258 * rest + 9 / K

    def hiding(self, q):  # M = 1
        rest = self.unlinkable(q) - self.eps_zk(q) + self.eps_sim(q)
        return rest + 4 * sqrt((q + 1) * self.eps_X(3 * q))


class Hybrids(Game):
    """eps_X, eps_t and eps_f from one wallet and one key, by hybrids over the wallets and the addresses."""

    def eps_X(self, p):
        return self.W * (2 * self.search(p) + TWO**-63)

    def eps_f(self, p, keys):
        return keys * super().eps_f(p, 1)


def row(label, games, method, *args):
    print(f"  {label:46}" + "".join(f"{threshold(lambda q: getattr(g, method)(q, *args), 1):9.1f}" for g in games))


header = f"{'':48}" + "".join(f"{p.name:>9}" for p in OURS)
print(f"2^40 addresses; AES in the tree of seeds secure under many keys\n{header}")
for log_qs in (40, 64):
    for method, label in ("viewers", "forgery with fixed z"), ("unlinkable", "linking"):
        for n in (0, 20, 30):
            games = [Game(p, TWO**n, TWO**log_qs, TWO**40) for p in OURS]
            row(f"2^{log_qs} sigs, 2^{n} wallets, {label}", games, method)
print(f"\nlog2 of the bound on forgery with fixed z, at 2^40 signatures\n{header}")
for log_q, n in product((0, 35), (0, 20, 30)):
    values = [log(Game(p, TWO**n, TWO**40, TWO**40).viewers(TWO**log_q), 2) for p in OURS]
    print(f"  {f'q = 2^{log_q}, 2^{n} wallets':46}" + "".join(f"{float(x):9.1f}" for x in values))
for kind, title in (Game, "The tree and the guessed field from one key"), (Hybrids, "eps_X, eps_t and eps_f as well"):
    print(f"\n{title}\n{header}")
    for log_qs in (20, 40):
        for method, label in ("viewers", "forgery with fixed z"), ("unlinkable", "linking"):
            for n in (0, 30):
                games = [kind(p, TWO**n, TWO**log_qs, TWO**40, True) for p in OURS]
                row(f"2^{log_qs} sigs, 2^{n} wallets, {label}", games, method)

qs = TWO**40
print(f"\nVariants, under many keys with 2^40 signatures\n{header}")
for n in (0, 30):
    games = [Game(p, TWO**n, qs, 1) for p in OURS]
    row(f"2^{n} wallets, payers, by small ranges", games, "payers")
    row(f"2^{n} wallets, payers, at the value of search", games, "payers", False)
one = [Game(p, 1, qs, qs) for p in OURS]
row("one wallet, forgery without a second block", one, "isolation")
row("one wallet, linking without a second block", one, "hiding")
row("one wallet, one message signed 2^40 times", [Game(p, 1, qs, qs, repeated=qs) for p in OURS], "viewers")
for label, extended in ("FAEST, Theorem 7.2", False), ("FAEST, with Remark 7.9", True):
    levels = [threshold(lambda q: qrom.bound(p, q, qs, "distinct", extended=extended), 1) for p in FAEST]
    print(f"  {label:46}" + "".join(f"{x:9.1f}" for x in levels))

# The ideal-cipher lemma uses that the number V of valid pairs has mean K and variance at most K, and
# that programming one valid pair gives a cipher probability proportional to V.
print("\nValid pairs of 4,000 random 8-bit ciphers with 64 keys and a 3-bit salt")
rng = np.random.default_rng(1)


def valid(E):
    return int((E[:, :8] % 8 == np.arange(8)).sum())


plain, programmed = [], []
for _ in range(4000):
    E = rng.permuted(np.tile(np.arange(256), (64, 1)), axis=1)
    plain.append(valid(E))
    k, X = rng.integers(64), rng.integers(256)
    at = int(np.flatnonzero(E[k] == X)[0])
    E[k, at], E[k, X % 8] = E[k, X % 8], X
    programmed.append(valid(E))
plain = np.array(plain)
print(f"  mean {plain.mean():.1f}, variance {plain.var():.1f} (exact: 64, {64 * (1 - 1 / 8 + 7 / 8 / 255):.1f})")
print(f"  mean after programming {np.mean(programmed):.1f} (exact: {64 + 1 - 1 / 8 + 7 / 8 / 255:.1f})")

# Its last part uses a bound on the mean multiplicity, and that programming only the clear entries of two
# samples leaves the cipher uniform. We check the latter for every input, with 2-bit blocks and 1-bit keys J.
assert log(N) / 0.75 < 128 and 2 * (exp(0.75) - 1) / 0.75 < 3


def program(E, entries):
    E = [list(row) for row in E]
    clash = lambda e, f: f is not e and f[0] == e[0] and (f[1] == e[1] or f[2] == e[2])
    clear = [e for e in entries if not any(clash(e, f) for f in entries)]
    for k, x, y in clear:
        at = E[k].index(y)
        E[k][at], E[k][x] = E[k][x], y
    assert all(E[k][x] == y for k, x, y in clear)
    return tuple(map(tuple, E))


perms, pairs = list(permutations(range(4))), list(permutations(range(4), 2))
for em in (False, True):
    keys = list(permutations(range(2))) if em else pairs  # EM: both samples under the cipher keys 0 and 1
    for r, J in product(product(keys, repeat=2), product(range(2), repeat=2)):
        if not em and (J != (0, 0) or r[0] != (0, 1)):  # up to symmetry, and other keys share nothing
            continue
        law = Counter()
        for y in product(product(range(4), repeat=2) if em else pairs, repeat=2):
            entries = [[r[i][b], J[i], y[i][b] ^ J[i]] if em else [0, r[i][b], y[i][b]] for i in (0, 1) for b in (0, 1)]
            law.update(program(E, entries) for E in product(perms, repeat=1 + em))
        assert len(law) == 24 ** (1 + em) and len(set(law.values())) == 1
print("Programming the clear entries leaves a 2-bit cipher uniform, in both forms.")
