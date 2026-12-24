# Checks, constants and margins for proofs/rime-wider-quantum.md.
# Command, from code/: python3 calc/security/rime-wider-quantum.py
# Part 1 checks the rewinding lemma and the end of the window on toys. Part 2 gives the constants of the planted key and checks opened points. Part 3 sizes the database.
# Part 4 prints the small terms. Part 5 prices the bounds with the stored prices of calc/margins. Most checks have a control.
import importlib
import os
import sys
from collections import Counter
from itertools import combinations, product
from math import ceil, comb, exp, lgamma, log, log2, pi, prod, sqrt

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "methods"))
margins = importlib.import_module("_margins")  # the programs and prices of security/margins.md
circuit = importlib.import_module("_database_costs")  # the circuit of proofs/quantum-database.md

word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
rng = np.random.default_rng(20261203)


def unitary(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def amplified(U, P0, PO, a):
    """T_a: a uses of U or its inverse, for odd a."""
    I = np.eye(len(U))
    Q = -U @ (I - 2 * P0) @ U.conj().T @ (I - 2 * PO)
    return np.linalg.matrix_power(Q, (a - 1) // 2) @ U


print("Part 1. Rewinding on toys")
d = 12
U = unitary(d)
P0, PO = np.diag([1.0] * 5 + [0.0] * 7), np.diag([0.0] * 3 + [1.0] * 4 + [0.0] * 5)
S = lambda a: PO @ amplified(U, P0, PO, a) @ P0
for c, name in ((4 / 3, "factor 4/3"), (1.0, "control, factor 1")):
    L = 4
    gap = np.linalg.norm(S(1) - c * sum(S(3 ** l) @ S(3 ** l).conj().T @ S(3 ** l) / 3 ** l for l in range(L)) - S(3 ** L) / 3 ** L, 2)
    print(f"identity of Lemma 1 on a random unitary, L = {L}, {name}: {(must_fail if 'control' in name else word)(gap < 1e-9)}")


def toss(G, m, kind, theta=None):
    """A toss on Z_G. Registers: r, the opening (m values, or G), a work qubit and the bit of the test O."""
    m = G if kind == "free" else m
    dim = m * 4
    blocks = []
    for r in range(G):
        if kind == "free":  # the opening follows r, so that the total is always 0: no binding
            B = np.kron(np.roll(np.eye(m), -r, axis=0), np.kron(np.eye(2), np.array([[0, 1], [1, 0]])))
        else:  # the opening stays, and the rest moves by a unitary for each r and opening
            B = np.zeros((dim, dim), complex)
            for x in range(m):
                if kind == "rare":
                    t = theta * (1 + 0.5 * ((r + x) % 2))
                    V = np.kron(unitary(2), np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]]))
                else:
                    V = unitary(4)
                B[4 * x:4 * x + 4, 4 * x:4 * x + 4] = V
        blocks.append(B)
    U = np.zeros((G * dim, G * dim), complex)
    for r, B in enumerate(blocks):
        U[r * dim:(r + 1) * dim, r * dim:(r + 1) * dim] = B
    plus = np.ones(G) / sqrt(G)
    fresh = np.kron(np.eye(m * 2), np.diag([1.0, 0.0]))  # the bit of O starts at 0
    P0 = np.kron(np.outer(plus, plus), fresh)
    PO = np.kron(np.eye(G * m * 2), np.diag([0.0, 1.0]))
    E = [np.kron(np.eye(G), np.kron(np.diag(np.eye(m)[x]), np.eye(4))) for x in range(m)]
    a = rng.normal(size=m * 2) + 1j * rng.normal(size=m * 2) if kind != "free" else np.eye(m * 2)[0]
    psi = np.kron(plus, np.kron(a / np.linalg.norm(a), [1.0, 0.0]))
    win = np.zeros((G * dim, G * dim), complex)  # after r and the opening are measured, the win reads the work qubit
    for r in range(G):
        for x in range(m):
            u = unitary(2)[:, 0] if kind == "bound" else None
            w = np.outer(u, u.conj()) if u is not None else np.eye(2)
            i = r * dim + 4 * x
            win[i:i + 4, i:i + 4] = np.kron(w, np.eye(2))
    S = lambda a: PO @ amplified(U, P0, PO, a) @ P0
    p = np.linalg.norm(win @ S(1) @ psi) ** 2
    pm = lambda l: sum(np.linalg.norm(win @ E[x] @ S(3 ** l) @ S(3 ** l).conj().T @ E[x] @ S(3 ** l) @ psi) ** 2 for x in range(m))
    return p, pm


def holds(p, pm, L):
    return sqrt(p) <= 4 / 3 * sum(sqrt(pm(l)) / 3 ** l for l in range(L)) + 3.0 ** -L + 1e-12


ok = all(holds(*toss(5, 3, "bound"), L) for _ in range(8) for L in (1, 3, 5))
print(f"bound openings, measured after the first pass, 8 toys: {word(ok)}")
p, pm = toss(7, 0, "free")
print(f"control, openings that follow the toss (win {p:.2f}, measured runs {pm(0):.3f}): {must_fail(holds(p, pm, 6))}")
p, pm = toss(4, 2, "rare", 0.01)
print(f"an adversary that rarely opens (win 2^{log2(p):.1f}): {word(holds(p, pm, 7))};"
      f" control, the first level alone with its factor summed to 2: {must_fail(sqrt(p) <= 2 * sqrt(pm(0)) + 3.0 ** -7)}")
lat = (4 / 3 * sqrt(3) / (1 - 3 ** -0.5)) ** 2
print(f"linear rule, all work in the window: factor {lat:.1f}, {log2(lat):.1f} bits; none of it: factor 4, 2.0 bits")


def play(requests, runs=3, limit=None, again=False):
    """Round 8 after the last opening. A request names an honest run and is refused at (V2), good, or bad at (V5). A refusal leaves the run as it was.
    Run 0 opened last, and its host drops it after limit steps. Gives the win and the place of the first request that a run takes."""
    state, first, start = ["open"] * runs, None, 0
    for t, (j, kind) in enumerate(requests):
        if limit is not None and t - start >= limit and state[0] == "open":
            state[0] = "dropped"
        if state[j] == "open" and kind == "refused" and again and j == 0:
            start = t + 1
        if state[j] == "open" and kind != "refused":
            state[j], first = kind, t if first is None else first
    return all(x == "good" for x in state), first


lists = [s for k in range(6) for s in product(product(range(3), ("refused", "good", "bad")), repeat=k)]
wins = lambda **how: [(s, first) for s in lists for win, first in [play(s, **how)] if win]
print(f"round 8 at three runs, {len(lists):,} lists of requests, {len(wins()):,} wins: each passes (V5) at the first request that is taken: {word(all(s[i][1] == 'good' for s, i in wins()))};"
      f" control, at the first request that comes: {must_fail(all(s[0][1] == 'good' for s, i in wins()))}")
print(f"a time-out of two steps at the last run to open ends the window: {word(all(i < 2 for s, i in wins(limit=2)))};"
      f" control, a clock that a refusal starts again: {must_fail(all(i < 2 for s, i in wins(limit=2, again=True)))}")

print("\nPart 2. The planted key")
q, tau, B0, zmax = 8380417, 49, 724481, 2 ** 19 - 196
s1, s2 = sqrt(32) * 1183, 1183.0
tail = lambda b, s: exp(-b * b / (2 * tau * s * s))
fail = lambda B: 1536 * (tail(B - B0, s2) + tail(B, s2)) + 1280 * (tail(B - zmax, s1) + tail(B, s1))
for B, name in ((762000, "bound 762,000"), (750000, "control, bound 750,000")):
    k = 1 / (1 - fail(B)) if fail(B) < 1 else float("inf")
    print(f"{name}: the shifted solution is too long with chance {min(fail(B), 1):.4f}, factor within 1.07: {(must_fail if 'control' in name else word)(k <= 1.07)}")
eta = (sqrt(1 + 2.0 ** -30 * 2) - 1) / 2.0 ** -30  # sqrt(1 + 2 eps) - 1 over eps, with e_s cut at first order, at a size that doubles can hold
print(f"sqrt(e_s) - 1 is eps to first order (ratio {eta:.6f}); 2^-110 (1 + 2^-100) + 3 2^-120 under 2^-109: {word(2.0 ** -110 * 1.001 + 3 * 2.0 ** -120 < 2.0 ** -109)};"
      f" control, states prepared to 2^-110: {must_fail(2.0 ** -110 * 1.001 + 3 * 2.0 ** -110 < 2.0 ** -109)}")
cut = 19
print(f"a cut at {cut} deviations moves the state of 2,816 coefficients by 2^{(log2(2816 * 2) - cut * cut / 2 / log(2)) / 2:.1f}, under 2^-121:"
      f" {word((log2(5632) - cut * cut / 2 / log(2)) / 2 < -121)}; control at 17: {must_fail((log2(5632) - 17 * 17 / 2 / log(2)) / 2 < -121)}")
inp = {"ramp": 64 + 64 + 2 + 3520 + 4416 + 32, "group estimates": 64 + 64 + 2 + 4416 + 32}
blocks = {k: (136 + v) // 136 + 1 for k, v in inp.items()}
print("bytes of an input under contribution and its permutations:", ", ".join(f"{k} {inp[k]}, {blocks[k]}" for k in inp))
digest, fraction, image, fresh = 64, 2816 * 10 // 8, 1536 * 23 // 8, 32
for k, masked in (("ramp", fraction + image), ("group estimates", image)):
    print(f"bytes of rounds 5 and 7, {k}: bare {digest} and {masked + fresh}, padded {digest + masked} and {fresh}; {masked} move")



def points(N, T, C, masks, F=7):
    """Opened points over Z_F: for each total of the hidden pieces, the distributions of the honest values that they can give."""
    val = lambda U, x: prod((x - j) * pow(-j, -1, F) for j in U) % F
    hid = [U for U in combinations(range(1, N + 1), T - 1) if set(C) <= set(U)]
    msk = [U for U in combinations(range(1, N + 1), T - 2) if set(C) <= set(U)] if masks else []
    seen = {}
    for s in product(range(F), repeat=len(hid)):
        view = Counter(tuple((sum(a * val(U, x) for a, U in zip(s, hid)) + x * sum(r * prod(x - j for j in U) for r, U in zip(rs, msk))) % F
                             for x in range(1, N + 1) if x not in C) for rs in product(range(F), repeat=len(msk)))
        seen.setdefault(sum(s) % F, set()).add(frozenset(view.items()))
    return all(len(v) == 1 for v in seen.values())


def fixed(N, T, f, F=7):
    """Do the honest values fix the value at 0? Count polynomials of degree below T that vanish on them."""
    return all(c[0] == 0 for c in product(range(F), repeat=T) if all(sum(a * x ** i for i, a in enumerate(c)) % F == 0 for x in range(f + 1, N + 1)))


print(f"opened points over Z_7 at 3 of 4 with one corrupt party show the total alone: {word(points(4, 3, (1,), True))}; control with no masks: {must_fail(points(4, 3, (1,), False))};"
      f" with no masks at f = T - 1 (3 of 5): {word(points(5, 3, (1, 2), False))}")


def ring_points(whole):
    """The same at 3 of 4 over the Galois ring Z_4[x]/(x^3 + x + 1), for pieces in Z_4 and masks in the whole ring or in Z_4 alone."""
    def mul(a, b):
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i + j] += a[i] * b[j]
        for k in (4, 3):  # x^3 = -x - 1
            c[k - 2], c[k - 3] = c[k - 2] - c[k], c[k - 3] - c[k]
        return tuple(x % 4 for x in c[:3])
    add = lambda *v: tuple(sum(x) % 4 for x in zip(*v))
    neg = lambda a: tuple(-x % 4 for x in a)
    ring = list(product(range(4), repeat=3))
    inv = lambda a: next(b for b in ring if mul(a, b) == (1, 0, 0))
    pt = {1: (1, 0, 0), 2: (0, 1, 0), 3: (1, 1, 0), 4: (0, 0, 1)}
    lam = lambda U, x: mul(*[mul(add(pt[x], neg(pt[j])), inv(neg(pt[j]))) for j in U])
    base = {x: [lam((1, j), x) for j in (2, 3, 4)] for x in (2, 3, 4)}
    zero = {x: mul(pt[x], add(pt[x], neg(pt[1]))) for x in (2, 3, 4)}
    seen = {}
    for s in product(range(4), repeat=3):
        view = Counter(tuple(add(mul(r, zero[x]), *[mul((a, 0, 0), b) for a, b in zip(s, base[x])]) for x in (2, 3, 4))
                       for r in (ring if whole else [(a, 0, 0) for a in range(4)]))
        seen.setdefault(sum(s) % 4, set()).add(frozenset(view.items()))
    return all(len(v) == 1 for v in seen.values())


print(f"the same over a Galois ring, masks in the whole ring: {word(ring_points(True))}; control, masks in Z_4 alone: {must_fail(ring_points(False))}")
print(f"honest values fix the key at 3 of 4 with f = 1: {word(fixed(4, 3, 1))}; control with f = 2: {must_fail(fixed(4, 3, 2))}")
print(f"sets of T - 2 and of T - 1 parties at 17 of 25: {comb(25, 15):,} and {comb(25, 16):,}; among 10^4 drawn sets a corrupt set of 8 misses {1e4 * comb(17, 7) / comb(25, 15):.0f} on average, and 8 are needed")

print("\nPart 3. A database in memory with quantum addresses")
lfac = lambda k: lgamma(k + 1) / log(2)
kap, b = 80, 384
for ls in (100, 140, 180):
    rho = log2(2.0 ** -(lfac(kap) - 300) + 2.0 ** -(b - 300)) - 300  # C(s, kap) 2^(-a kap) <= 1/kap! at 2^a >= s
    err = 2 * (log2(3) + ls) + rho
    print(f"s = 2^{ls}: 9 s^2 rho = 2^{err:.0f}, against s calls at a price of 199 bits, 2^{ls + 21 - 199}: {word(err < ls + 21 - 199 - 10)};"
          f" control with 40 slots: {must_fail(2 * (log2(3) + ls) - lfac(40) < ls + 21 - 199 - 10)}")
a = 180
unit = lambda w, a: 4 * (w + 2 * a) * a  # gates of one access, as the file on counted reductions prices a table
local = 2.0 ** 21
listed = 2 * unit(a + b + 513, 90)  # two reads of the list of logged cells, 2^90 entries, at a key of a + b bits for a flag and a value
whole, kept = {}, {}
rate = {"ramp": (27.51, 27.8), "group estimates": (26.7, 27.1)}  # C of the margins, and C for whole inputs at the smaller depth
for k in inp:
    mem = 2 * unit(kap * (b + 1), a) + 2 * unit(8 * inp[k] + 512, a + 7) + listed + local + 2.0 ** 21  # the last term: the pass of extraction
    whole[k], kept[k] = log2(1 + mem / (blocks[k] * 2.0 ** 22.7)), log2(1 + (mem + 2 * (blocks[k] - 1) * 2.0 ** 21) / 2.0 ** 22.7)
    print(f"{k}: memory 2^{log2(mem):.1f} gates per query; bits beyond a list's 2^22.7 per permutation: {whole[k]:.1f} for whole inputs, {kept[k]:.1f} with kept states"
          f" ({log2(1 + mem / 2.0 ** 22.7):.1f} if the private function keeps states too)")
print(f"180 bits of queries at a precision of 2^-300 for each prepared state: 2^{2 * (181 - 300)} after squaring")
floor = {}
for k in inp:
    last = 8 * ((136 + inp[k]) % 136)
    f = lambda j: (last + 1088 * (j - 1) - 256 - 512 - 5) / 4 / j ** 2
    j = max(range(2, blocks[k]), key=f)
    floor[k] = log2(f(j))
    print(f"{k}: floor 2^{floor[k]:.1f} gates per stored call and layer, per permutation squared, at {j} varied blocks ({last + 1088 * (j - 1) - 768} bits beyond the digest);"
          f" bits at the two depths {floor[k] + 30 - 22.7:.1f}, {floor[k] + 54 - 22.7:.1f}")
    least = [circuit.rate(cap, 8 * inp[k], 512) + 1.7 for cap in (30, 54, 24, 48)]
    print(f"{k}: the circuit needs C = {least[0]:.2f}, {least[1]:.2f} with kept states and {least[2]:.2f}, {least[3]:.2f} for whole inputs;"
          f" the rates {rate[k][0]} and {rate[k][1]} cover it: {word(max(least[0], least[1], least[3]) <= rate[k][0] and least[2] <= rate[k][1])};"
          f" control, one rate for both: {must_fail(least[2] <= rate[k][0])}")
    print(f"{k}: bits with kept states {rate[k][0] + 30 - 22.7:.1f}, {rate[k][0] + 54 - 22.7:.1f};"
          f" for whole inputs {rate[k][1] + 30 - 22.7 - 2 * log2(blocks[k]):.1f}, {rate[k][0] + 54 - 22.7 - 2 * log2(blocks[k]):.1f}")


def errors(lq, ld, ln, f, L):
    """The terms of Theorem 3 that count queries, summed over the levels, in the root (log2). All queries lie in the window,
    and its classical calls add up to 2^54 layers."""
    t, ld = [], margins.lsum([ld, min(lq, 54)])
    for l in range(L):
        k = (l + 1) * log2(3)
        Q, D = lq + k, ld + k
        s = margins.lsum([Q, ln, log2(f)])
        bind = margins.lsum([log2(pi) + (1 + D + Q) / 2, 1.5 + ln]) + (s + 0.001 - 512) / 2
        t.append(log2(4 / 3) - l * log2(3) + margins.lsum([4 + s + (log2(f) - 512) / 2, 1 + bind, 2 + log2(f) - 256]))
    return margins.lsum(t)


print("\nPart 4. Small terms of Theorem 3 at Q = 2^128, n = 2^90, f = 8, squared (log2)")
for ld in (40, 64, 96):
    S = 2 + ld + 128 - 225.35
    L = max(1, ceil((-S / 2 + 4) / log2(3)))
    e = 2 * errors(128, ld, 90, 8, L)
    print(f"D = 2^{ld}: L = {L}, terms {e:.0f}, search among challenges {S:.0f}, 20 bits under it: {word(e < S - 20)}")
work = 2000 * 2.0 ** 30 * 72 + 25 * 2.0 ** 30 * 72 + 2 * 1280 * 2.0 ** 25 + 2 * 1536 * 2.0 ** 23
print(f"honest work of one pass: 2,000 turns of signing and 25 verifications at 2^30 steps of 72 gates, and the tables of the state: 2^{log2(work):.1f}")
test = log2(25 * 2.0 ** 30 * 72 + 25 * ((136 + 64 + 64 + 1 + 2 + 7968) // 136 + 1) * 2.0 ** 21)  # the verifications, and the calls under entry
tests = test + 54 + log2(25)
print(f"a test of (V2) at 25 parties: 2^{test:.1f} gates; 2^54 in a row at each of 25 runs: 2^{tests:.1f}")
ball = lambda n: min(sum(log2((i + 1) / 256 * x / (1 - (255 - i) / 256 * x)) for i in range(196, 256)) - n * log2(x) for x in (1 + j / 1000 for j in range(1, 3330)))
turns = 3.91  # the mean of ML-DSA-87 in NIST's list of updates to FIPS 204 (ideas/across/other-sets.md)
print(f"cuts: 2,000 turns at {turns} on average, 2^{ceil(2000 * log2(1 - 1 / turns))}; SampleInBall past four blocks, over 2^512 seeds, 2^{512 + ball(536):.0f}, under 2^-400:"
      f" {word(512 + ball(536) < -400)}; control at three blocks: {must_fail(512 + ball(400) < -400)}")
print(f"fixed terms at L = 90: 2^{2 * log2(90 * 4 / 3 * sqrt(1.07) * 2.0 ** -109 + 2 * 2.0 ** -109.5):.0f}; control, digests of 32 bytes at D = 2^64:"
      f" {must_fail(2 * errors(128, 64, 90, 8, 13) + 256 < -33 - 20)}")

print("\nPart 5. Margins at the depths 2^40 and 2^64")
files = [os.path.join(margins.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = margins.load(files)
WIDER = 199.1 - 197.8  # SelfTargetMSIS at the bounds 724,481 and 762,000 with the quantum sieve, by a run of the estimator as for the margins
SIEVE = (0.2653 - 0.2563) * 638  # the published exponents of quantum sieves, at the block size of the problem


class Priced(margins.Pricer):
    mode, f, fixed = ("free",), 8, None

    def adv(self, name, w):
        if name != "stmsis-65" or self.mode[0] == "free":
            return super().adv(name, w)
        price, q = self.m.price(self.instances[name]), w - self.m.hash_cost
        d = min(q, self.m.depth)
        search = 2 + q + d - 225.35
        if self.mode[0] == "gates":  # the database's gates raise the work on the lattice problem alone
            rate, drop = self.mode[1:]
            return min(0.0, margins.lsum([w + max(0, rate(d)) - price + drop, search]))
        how, tau_d, tau_w, dear = self.mode[1:]
        calls = (2 + w - 18 - 225.35) / 2  # kept classical calls of one pass, at 2^18 gates each, add under a root of their own
        best, acc = 0.0, []
        for l in range(120):
            k = (l + 1) * log2(3)
            work = w + (log2(1 + (3 ** (l + 1) - 1) * 2 ** dear) if tau_w is None else log2(1 + 2 ** (k - tau_w)))  # the last pass runs at its own price
            work = work if self.fixed is None else margins.lsum([work, k + self.fixed])  # fixed work of the solver in each pass
            if how == "all":
                root = margins.lsum([search / 2, calls]) + k
            else:
                qw = q - (tau_w or 0)
                root = margins.lsum([search / 2, k + (2 + qw + min(qw, self.m.depth - tau_d) - 225.35) / 2, k + calls])
            adv = min(0.0, margins.lsum([work - price + WIDER, 2 * root]))
            acc.append(log2(4 / 3) - l * log2(3) + (log2(1.07) + adv) / 2)
            best = min(best, 2 * margins.lsum(acc + [-(l + 1) * log2(3), errors(q, d, 90, self.f, l + 1) if l % 10 == 9 or l < 10 else errors(q, d, 90, self.f, 10 * (l // 10 + 1))]))
        return best


HOUR = {"q40": log2(365.25 * 24), "q64": log2(3652.5 * 24)}
rows = [("a free database; the two variants", lambda k, m: ("free",), {}),
        ("check: this script's price of ST with no added gates", lambda k, m: ("gates", lambda d: 0, 0), {}),
        ("circuits, straight line, the rate of the margins on the lattice price, kept states", lambda k, m: ("gates", lambda d: rate[k][0] + d - 22.7, 0), {}),
        ("the same, whole inputs", lambda k, m: ("gates", lambda d: rate[k][d <= 30] + d - 22.7 - 2 * log2(blocks[k]), 0), {}),
        ("circuits, straight line, the floor", lambda k, m: ("gates", lambda d: floor[k] + d - 22.7, 0), {}),
        ("quantum addresses, whole inputs", lambda k, m: ("gates", lambda d: whole[k], 0), {}),
        ("quantum addresses, kept states", lambda k, m: ("gates", lambda d: kept[k], 0), {}),
        ("the same two, at the lower exponent: whole inputs", lambda k, m: ("gates", lambda d: whole[k], SIEVE), {}),
        ("the same two, at the lower exponent: kept states", lambda k, m: ("gates", lambda d: kept[k], SIEVE), {}),
        ("rewinding, all queries counted", lambda k, m: ("rewind", "all", None, None, 0), {}),
        ("rewinding, a window of one hour in depth", lambda k, m: ("rewind", "depth", HOUR[m], None, 0), {}),
        ("rewinding, the same share of depth, queries and work", lambda k, m: ("rewind", "depth", HOUR[m], HOUR[m], 0), {}),
        ("rewinding, all queries, the window twice as dear", lambda k, m: ("rewind", "all", None, None, 1), {}),
        ("rewinding, all queries, the window eight times as dear", lambda k, m: ("rewind", "all", None, None, 3), {})]
cells = (("ramp", "rime-majority", 17, 25, 8), ("ramp", "rime-majority", 7, 10, 3), ("group estimates", "rime-few-of-many", 3, 25, 2))
models = margins.models()
print(f"fall of the price at the wider bound {WIDER:.1f}; between the exponents {SIEVE:.1f}; an hour is 2^-{HOUR['q40']:.1f} of a year and 2^-{HOUR['q64']:.1f} of a decade")
print("columns:", "; ".join(f"{k} {T} of {N}" for k, _, T, N, _ in cells))
seen, void, read = {}, {}, set()
for name, mode, over in rows:
    out = []
    for k, ident, T, N, f in cells:
        dsg = next(x for x in designs if x["id"] == ident and x["model"] == "QROM" and x["setting"]["T"] == T and x["setting"]["N"] == N)
        pair = []
        for m in ("q40", "q64"):
            p = Priced(instances, designs, models[m])
            base = margins.yardstick(p, False)
            p.mode, p.f = mode(k, m), f
            level, at, _, void[name, T, m] = p.level(dsg, {"db": 0, **over})
            read |= {round(at)} if name.startswith("rewinding") else set()
            seen[name, T, m] = level
            pair.append(f"{level - base:+.1f}")
        out.append(", ".join(pair))
    print(f"{name}: " + "; ".join(out))
same = lambda a, b: all(abs(seen[rows[a][0], T, m] - seen[rows[b][0], T, m]) < 0.01 for T in (17, 7, 3) for m in ("q40", "q64"))
print(f"the second line meets the margins' own program in the first: {word(same(0, 1))}; control, the floor: {must_fail(same(0, 4))}")
least = min(w for (name, _, _), w in void.items() if name.startswith("rewinding"))
print(f"the bounds by rewinding reach 1 only above work 2^{int(least)}, 60 bits over these tests of (V2): {word(least > tests + 60)};"
      f" control, 2^90 in a row: {must_fail(least > tests + 36 + 60)}")
plateau = []
for fixed in (tests, None):
    for m in ("q40", "q64"):
        p = Priced(instances, designs, models[m])
        p.mode, p.fixed = ("rewind", "all", None, None, 0), fixed
        plateau.append(p.bound(next(x for x in designs if x["id"] == "rime-majority" and x["model"] == "QROM" and x["setting"]["T"] == 17), 85, {"db": 0})[0])
print(f"their rows are read at work {', '.join(f'2^{x}' for x in sorted(read))}; at 2^85 and 17 of 25 the bound is 2^{plateau[0]:.1f} and 2^{plateau[1]:.1f} with the tests as fixed work of the solver,"
      f" and 2^{plateau[2]:.1f} and 2^{plateau[3]:.1f} without")
