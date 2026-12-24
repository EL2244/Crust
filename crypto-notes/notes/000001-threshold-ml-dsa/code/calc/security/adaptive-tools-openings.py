#!/usr/bin/env python3
"""Two rules of masked programs, each dropped alone (proofs/adaptive-tools.md, section 4): a packed public factor enters a product opening only, and parties agree on opened values.

Run: python3 adaptive-tools-openings.py   (under a minute)

Parties hold points of polynomials modulo q, and f of them are corrupt. The constants of the sharing s are the 1,280 coefficients of s1 of an ML-DSA-65 key.
Real: the field, the key and OpenSSL's verifier. Ideal: private authentic links, the echo, and the random sharings, which come from a box.
"""
import numpy as np

import _mldsa65 as stock
from _adaptive_plays import H, Q, read, report, the_key


def share(rng, constants, degree, parties):
    """The points of a uniform polynomial of this degree whose constants are these rows: one at 0, or several at 129, 130, ..."""
    fixed = {(129 + k) * (len(constants) > 1): c % Q for k, c in enumerate(constants)}
    fixed |= {1000 + k: rng.integers(0, Q, constants[0].shape) for k in range(degree + 1 - len(constants))}
    return {i: read(fixed, i) for i in parties}


def kernel_row(xs, power):
    """Weights on the points at xs that give the coefficient of X^power of the polynomial through them."""
    rows = []
    for a in xs:
        poly, bottom = [1], 1
        for b in xs:
            if b != a:
                poly, bottom = [(u - b * v) % Q for u, v in zip([0] + poly, poly + [0])], bottom * (a - b) % Q
        rows.append(poly[power] * pow(bottom, -1, Q) % Q)
    return rows


def packed(f, k, opening, seed):
    """Party i sends y(i) + c(i) s(i). Returns the number of true relations for each sharing, and whether they give the key."""
    rng = np.random.default_rng(seed)
    key, d = stock.Key(rng), f + k - 1
    parties, s0 = range(1, d + k + 1), key.s1.reshape(k, -1) % Q
    s, y0 = share(rng, s0, d, parties), rng.integers(0, Q, s0.shape)
    factor = [int(x) for x in rng.integers(1, Q, k)] if opening != "one factor" else [int(rng.integers(1, Q))] * k
    c = {i: int(read({129 + j: np.int64(x) for j, x in enumerate(factor)}, i)) for i in parties}
    y = share(rng, y0, d + k - 1 if opening == "product" else d, parties)      # a product opening takes a mask of the degree of the product
    sent = {i: (y[i] + c[i] * s[i]) % Q for i in parties}
    # The adversary writes s by its constants and its own f points. Each coefficient of the opened polynomial above degree d is then a linear form in the constants.
    base = [129 + j for j in range(k)] + list(parties[:f])
    weight = {i: stock.lagrange(base, i) for i in parties}
    forms, values = [], []
    for power in range(d + 1, d + k):
        row = dict(zip(parties, kernel_row(list(parties), power)))
        forms.append([sum(row[i] * c[i] * weight[i][j] for i in parties) % Q for j in range(k)])
        known = sum(sum(row[i] * c[i] * weight[i][k + j] for i in parties) % Q * s[l] % Q for j, l in enumerate(parties[:f]))
        values.append((sum(row[i] * sent[i] % Q for i in parties) - known) % Q)
    forms, values = np.array(forms), np.array(values)
    true = sum(bool(any(a)) and bool((sum(int(w) * x % Q for w, x in zip(a, s0)) % Q == v).all()) for a, v in zip(forms, values))      # the judge
    guess = np.zeros_like(s0)
    for first in range(-4, 5):      # one constant is left free, and all are short
        rest = [stock.solve(forms[:, 1:], (v - forms[:, 0] * first) % Q)[0] for v in values.T]
        for col, x in enumerate(rest):
            if x is not None and np.abs(stock.centre(x)).max() <= 4:
                guess[:, col] = [first % Q, *x]
    return true, the_key(key, guess)


def two_products(f, how, echo, second, full, seed):
    """x y opens under a mask, and then z s with z = x y. The adversary gives honest party h another value of the first opening. second counts the senders of the second one."""
    rng = np.random.default_rng(seed)
    key, n = stock.Key(rng), 2 * f + 2
    parties, corrupt, h = list(range(1, n + 1)), list(range(1, f + 1)), f + 1
    one = lambda: rng.integers(0, Q, (1, 1280))
    x, y, s = share(rng, one(), f, parties), share(rng, one(), f, parties), share(rng, key.s1.reshape(1, -1), f, parties)
    r1, r2, top = one(), one(), n - 1 if full else 2 * f
    low, mask1, mask2 = share(rng, r1, f, parties), share(rng, r1, top, parties), share(rng, r2, top, parties)
    point = {i: (x[i] * y[i] + mask1[i]) % Q for i in parties}
    senders, opened = parties[:-1] if how == "one of 2f + 1" and not full else parties, {}
    check = dict(zip(parties, kernel_row(parties, n - 1)))
    for i in parties:
        got = {j: point[j].copy() for j in senders}
        if how == "relay":      # party 1 reads the value and passes it on
            opened[i] = (read(got) + (i == h)) % Q
            continue
        if i == h:
            got[1] = (got[1] + 1) % Q
            if how == "two of 2f + 2":
                got[2] = (got[2] - check[1] * pow(check[2], -1, Q)) % Q
        if len(got) == n and not full and (sum(check[j] * v % Q for j, v in got.items()) % Q).any():
            return "refused at the test of degree"
        opened[i] = read(got)
    if echo and len({H(opened[i]) for i in parties if i not in corrupt}) > 1:
        return "refused at the echo"
    z = {i: (opened[i] - low[i]) % Q for i in parties}
    sent = {i: (z[i] * s[i] + mask2[i]) % Q for i in parties[:second]}
    # The adversary forms the shift at h from its lies. It takes the miss of the point of h against the polynomial through the others.
    weight = stock.lagrange(senders, 0)
    shift = 1 if how == "relay" else (weight[0] - (how == "two of 2f + 2") * weight[1] * check[1] * pow(check[2], -1, Q)) % Q
    others = dict([(i, v) for i, v in sent.items() if i != h][:2 * f + 1])
    guess = (sent[h] - read(others, h)) * pow(shift, -1, Q) % Q
    return the_key(key, read({i: s[i] for i in corrupt} | {h: guess}))


print("1. y + c s opens, with K values in a sharing of degree f + K - 1")
for f, k in ((1, 2), (3, 2), (8, 5)):
    for kind, opening, text in (("event", "linear", "a factor for each value, in a linear opening"), ("control", "product", "the same in a product opening"), ("control", "one factor", "one factor for all values, in a linear opening")):
        got = [packed(f, k, opening, seed) for seed in range(2)]
        report(kind, f"f = {f}, K = {k}: {text}; true relations for each sharing: {', '.join(str(t) for t, _ in got)}", sum(w for _, w in got), 2)
print("2. Two products in a row among 2f + 2 parties")
for f in (2, 8):
    for how, text in (("relay", "a corrupt party relays the value"), ("one of 2f + 1", "one false point among 2f + 1 senders"), ("two of 2f + 2", "two false points among 2f + 2 senders")):
        for kind, echo, second, full, more in (("event", False, 2 * f + 2, False, "no echo"), ("control", True, 2 * f + 2, False, "an echo of the opened values"),
                                               ("control", False, 2 * f + 1, False, "no echo, and 2f + 1 senders at the second opening"), ("control", False, 2 * f + 2, True, "no echo, and masks of degree 2f + 1, so that all 2f + 2 send")):
            got = [two_products(f, how, echo, second, full, seed) for seed in range(2)]
            why = {g for g in got if isinstance(g, str)}
            report(kind, f"f = {f}: {text}; {more}" + "".join(f" ({w})" for w in why), sum(g is True for g in got), 2)
    got = two_products(f, "one of 2f + 2", False, 2 * f + 2, False, 0)
    report("control", f"f = {f}: one false point among 2f + 2 senders; no echo ({got})", int(got is True), 1)
