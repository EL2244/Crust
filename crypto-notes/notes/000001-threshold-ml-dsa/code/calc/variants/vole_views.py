#!/usr/bin/env python3
"""The views of two colluding verifiers, for Lemma P6 (b) of proofs/glaze-vole.md, by a listing of all coins of the prover.
Run: python3 vole_views.py   (about a minute)

Values, MACs and keys lie in F_5. The prover shows that w is a bit by the check at degree 3, with two masks in the triangular sum. The verifiers
choose their keys: all pairs of values of Delta, zero among them, with three pairs of keys for the position. The weights are fixed. A view hides w
if the lists for w = 0 and w = 1 are equal. Correlations are ideal. The last two forms drop a rule and are the controls.
"""
import sys
from collections import Counter
from itertools import product

p = 5


def send(w, u, end, masks, weight):
    """U_0, U_1 and U_2 for g(x) = (m + w x)(m + (w - 1) x) x. The verifier's equation must hold."""
    delta, k, keys = end
    m, macs = k - u * delta, [key - x * delta for key, x in zip(keys, masks)]
    sent = ((macs[0]) % p, (weight * m * m + macs[1] + masks[0]) % p, (weight * m * (2 * w - 1) + masks[1]) % p)
    held = k + (w - u) * delta
    assert (weight * held * (held - delta) * delta + keys[0] + keys[1] * delta - sum(x * delta ** e for e, x in enumerate(sent))) % p == 0
    return sent


def view(w, one, two, form):
    coins = lambda n: product(range(p), repeat=n)
    if form == "pairwise form":
        return Counter(((w - u) % p, (w - v) % p, send(w, u, one, (a, b), 2), send(w, v, two, (c, d), 3)) for u, v, a, b, c, d in coins(6))
    if form == "shared form":
        return Counter(((w - u) % p, send(w, u, one, (a, b), 2), send(w, u, two, (c, d), 3)) for u, a, b, c, d in coins(5))
    if form == "one difference in two checks toward one verifier, on new masks":
        return Counter(((w - u) % p, send(w, u, one, (a, b), 2), send(w, u, one[:2] + two[2:], (c, d), 3)) for u, a, b, c, d in coins(5))
    if form == "control, shared form with the same masks toward both":
        return Counter(((w - u) % p, send(w, u, one, (a, b), 2), send(w, u, two, (a, b), 3)) for u, a, b in coins(3))
    assert form == "control, shared form with a slice that opens again for the bit 0"
    return Counter(((w - u) % p, -u % p, send(w, u, one, (a, b), 2), send(0, u, two, (c, d), 3)) for u, a, b, c, d in coins(5))


KEYS = [((x, k, (1, 3)), (y, l, (0, 2))) for x in range(p) for y in range(p) for k, l in ((0, 0), (1, 4), (2, 2))]
ok = True
for form in ("pairwise form", "shared form", "one difference in two checks toward one verifier, on new masks",
             "control, shared form with the same masks toward both", "control, shared form with a slice that opens again for the bit 0"):
    equal = sum(view(0, *keys, form) == view(1, *keys, form) for keys in KEYS)
    good = equal < len(KEYS) if "control" in form else equal == len(KEYS)
    ok = ok and good
    print("ok  " if good else "FAIL", "%s: views equal for %d of %d choices of keys" % (form, equal, len(KEYS)), flush=True)
sys.exit(0 if ok else 1)
