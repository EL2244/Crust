#!/usr/bin/env python3
# Checks for the three-round online phase of majority Moulin under adaptive corruption (proofs/adaptive-moulin-majority.md, section 6.2).
# (1) The added term at full size, and the caps of the check.
# (2) A toy on shares and masks over a small prime: how often round 3 closes after a false commitment.
# (3) Exact counts: the last sum and a later fall show nothing of the key, carry included.
# Run: python3 code/calc/security/adaptive-three-rounds.py
# Expected output: adaptive-three-rounds.out
import random
from collections import Counter
from itertools import product
from math import comb, log2

q = 8380417
P = 240 * q * 2**13 + 1
print("(1) log2 of the term for one attempt, 1/|E_q| + C(|W|, f) / |E_q|^(|W| - f), and of its second part")
for W, f in ((3, 1), (17, 8), (25, 8), (67, 33), (127, 63), (128, 63)):
    second = log2(comb(W, f)) - (W - f) * 16 * log2(q)
    print("    |W| = %3d, f = %2d: %.2f, %.0f; verdicts at f + 1 signers alone: %.2f"
          % (W, f, -16 * log2(q) + log2(1 + 2 ** max(second + 16 * log2(q), -1000)), second, log2(f + 2) - 16 * log2(q)))
K, W = 32, 128
mod_q = 5632 * K + 1536 + K * (16 + 16 * W) + 2 * 16
mod_P = (62716 + 3981 + 6130 + 1280) * K + 2816
print("    values in a batch of 32 at 128 signers: %d modulo q (cap 2^18: %s), %d modulo P (cap 2^22: %s)"
      % (mod_q, "pass" if mod_q < 2**18 else "FAIL", mod_P, "pass" if mod_P < 2**22 else "FAIL"))


def weights(points, p):
    out = []
    for i in points:
        x = 1
        for j in points:
            if j != i:
                x = x * j * pow(j - i, -1, p) % p
        out.append(x)
    return dict(zip(points, out))


def share(secret, f, points, p, rng):
    c = [secret] + [rng.randrange(p) for _ in range(f)]
    return {i: sum(a * pow(i, k, p) for k, a in enumerate(c)) % p for i in points}


def masks(points, p, rng):
    m = {i: 0 for i in points}
    for i in points:
        for j in points:
            if i < j:
                r = rng.randrange(p)
                m[i], m[j] = (m[i] + r) % p, (m[j] - r) % p
    return m


def closes(T, f, p, rng, mode):
    """The coordinator reports w + 1, guesses psi' and returns the sums of verdicts as they are, which is a best
    guess. Then it corrupts the signers that send zeros."""
    W = list(range(1, T + 1))
    L = weights(W, p)
    w, delta, phi = (share(rng.randrange(p), f, W, p, rng) for _ in range(3))
    one = share(rng.randrange(p), f, W, p, rng)
    a = {j: one if mode == "one key" else share(rng.randrange(p), f, W, p, rng) for j in W}
    m1, m2 = masks(W, p, rng), masks(W, p, rng)
    w_sum = sum(L[i] * w[i] + m1[i] for i in W) % p
    psi = sum(L[i] * (delta[i] * w[i] - phi[i]) + m2[i] for i in W) % p
    w_false, psi_false = (w_sum + 1) % p, (psi + rng.randrange(p)) % p
    if mode == "phi opened":
        psi_false = (psi + (psi + sum(L[i] * phi[i] for i in W)) * pow(w_sum, -1, p)) % p if w_sum else psi_false
    d = {i: (phi[i] + psi_false - delta[i] * w_false) % p for i in W}
    testers = W[:f + 1] if mode == "f + 1 testers" else W
    failed = []
    for j in testers:
        m = masks(W, p, rng)
        term = {i: (L[i] * a[j][i] * d[i] + m[i]) % p for i in W}
        if (sum(term[i] for i in W if i != j) + term[j]) % p:
            failed.append(j)
    return set(failed) <= set(W[T - f:]) if mode == "static" else len(failed) <= f


print("(2) share of runs in which round 3 closes after a false commitment")
for T, f, p, n in ((3, 1, 7, 30000), (5, 2, 7, 15000)):
    bound = 1 / p + comb(T, f) / p ** (T - f)
    for mode in ("adaptive", "static", "f + 1 testers", "one key", "phi opened"):
        rng = random.Random(1)
        rate = sum(closes(T, f, p, rng, mode) for _ in range(n)) / n
        slack = 4 * (bound / n) ** 0.5
        if mode in ("adaptive", "static"):
            verdict = "under the bound %.4f: %s" % (bound, "pass" if rate < bound + slack else "FAIL")
        elif mode == "f + 1 testers":
            verdict = "under (f + 2)/p = %.4f: %s" % ((f + 2) / p, "pass" if rate < (f + 2) / p else "FAIL")
        else:
            verdict = "control: " + ("passes the bound, as wanted" if rate > bound + slack else "DID NOT FAIL")
        print("    %d signers, f = %d, p = %d, %-13s %.4f, %s" % (T, f, p, mode + ":", rate, verdict))

print("(3) exact counts at 3 signers, f = 1, small primes 5 and 17; a view holds the last sum and the shares of fallen parties")
sq, sP, pts, c = 5, 17, (1, 2, 3), 2
Lq, LP = weights(pts, sq), weights(pts, sP)
at = lambda s, k, i, p: (s + k * i) % p


def views(y, s, delta, fallen, mode=""):
    out = Counter()
    for ky, ks, a0, ka, kd in product(range(sq), range(sq), range(sP), range(sP), range(sP)):
        if mode == "constant a" and ka:
            continue
        total = sum(Lq[i] * (at(y, ky, i, sq) + c * at(s, ks, i, sq)) % sq
                    + LP[i] * at(a0, ka, i, sP) * at(delta, kd, i, sP) for i in pts) % sP
        out[(total,) + tuple((at(y, ky, i, sq), at(s, ks, i, sq), at(a0, ka, i, sP), at(delta, kd, i, sP)) for i in fallen)] += 1
    return out


def same(cases, delta, fallen, mode=""):
    found = [views(y, s, delta, fallen, mode) for y, s in cases]
    return all(x == found[0] for x in found)


any_pair = [(0, 0), (1, 3), (4, 2)]
one_response = [((3 - c * s) % sq, s) for s in (0, 1, 4)]
for j in pts:
    print("    party %d falls: delta not 0, any nonce and key: %s; delta = 0, one response: %s"
          % (j, "pass" if same(any_pair, 6, (j,)) else "FAIL", "pass" if same(one_response, 0, (j,)) else "FAIL"))
wanted = lambda bad: "fails, as wanted" if bad else "DID NOT FAIL"
print("    control, two falls:", wanted(not same(one_response, 0, (1, 2))))
print("    control, a shared at degree 0:", wanted(not same(any_pair, 6, (1,), "constant a")))
print("    control, Z = 1 with v' = v - 1 and b = 0, so delta = 0 on any response:", wanted(not same(any_pair, 0, (1,))))
