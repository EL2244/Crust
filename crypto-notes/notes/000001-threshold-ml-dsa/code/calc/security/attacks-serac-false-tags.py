"""Serac (proofs/serac-keys.md, section 3): a helper that holds false points of the tag keys under the name of an honest key.

Run:  python3 attacks-serac-false-tags.py   (about two minutes)

First kind, six holders, f = 2. Holders 1 and 2 are corrupt and sign with holder 3, and holders 1 to 4 and 6 send the tags of a batch of
attempts. A second dealer reaches holder 6 first. Two rules are out: a holder forms the name of a key from its dealer, and attempts have
the preparers of their nonces. Points are real, at full size. Masks and blocks are uniform, sums under pads open at their receiver, the
low part opens in each attempt, and a batch of nonces passes if the points of s1 at its preparers lie on polynomials of degree f.
"""
import sys

import numpy as np

import _mldsa65 as M

q, f, S, C, PANEL, good = M.Q, 2, (1, 2, 3), (1, 2), (1, 2, 3, 4, 6), []
g = next(a for a in range(2, 99) if pow(a, (q - 1) // 11, q) != 1)      # the field of tags is F_q[X] / (X^11 - g)
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(bool(ok))
def matrix(K):
    """For each slot, the matrix of the product with K on the six coordinates that carry values of s2."""
    return np.stack([np.concatenate([K[:, 11 - j:] * g % q, K[:, :11 - j]], 1) for j in range(5, 11)], 2)
def each(K, x): return (matrix(K) * x.T[:, None, :] % q).sum(2) % q
def inner(K, x): return each(K, x).sum(0) % q
def weights(xs, at=0): return {a: int(np.prod([(at - b) * pow(a - b, -1, q) % q for b in xs if b != a], dtype=object) % q) for a in xs}


def run(attempts, formed, same, seed=1):
    """formed and same are the two rules. It gives the equations that the cheaters collect, or none if the nonces fail."""
    rng = np.random.default_rng(seed); key = M.Key(rng); s2 = M.ntt(key.s2)
    def share(v): co = rng.integers(0, q, (f,) + v.shape); return {j: (v + sum(c * j**(i + 1) for i, c in enumerate(co))) % q for j in range(1, 7)}
    K = {v: rng.integers(0, q, (256, 11)) for v in C}; points, sigma = {v: share(K[v]) for v in C}, {v: share(each(K[v], -16 * s2 % q)) for v in C}
    false, first, store = {v: rng.integers(0, q, (256, 11)) for v in C}, share(key.s1 % q), {j: {} for j in range(1, 7)}
    deals = [(6, "second dealer", false | {0: rng.integers(0, q, (5, 256))})] + [(j, "dealer", {v: points[v][j] for v in C} | {0: first[j]}) for j in store]
    for j, dealer, record in deals: store[j].setdefault(("salt", dealer) if formed else "salt", record)      # both send one salt, and a stored name stays
    kid, LP, LS, L6, rows, sides = ("salt", "dealer") if formed else "salt", weights(PANEL), weights(S), weights((0,) + C, 6), [], []
    for j in (PANEL if same else (1, 2, 3, 4, 5))[3:]:
        if ((store[j][kid][0] - sum(w * store[l][kid][0] for l, w in weights(S, j).items())) % q).any(): return None
    delta = {v: (false[v] - L6[0] * K[v] - sum(L6[l] * points[v][l] for l in C)) % q for v in C}      # the cheaters rebuild the true point of holder 6
    for _ in range(attempts):
        xi, c = rng.integers(0, q, (6, 256)), M.ntt(M.sample_in_ball(rng.bytes(48))); at, low = share(xi), (xi - 16 * c * s2) % q
        for v in C:
            mask = share(rng.integers(0, q, 11))
            tag = sum(LP[l] * (inner(store[l][kid][v], at[l]) - mask[l]) % q for l in PANEL); sums = sum(LS[l] * (mask[l] + (c[:, None] * sigma[v][l] % q).sum(0)) % q for l in S)
            extra, known = (tag + sums - inner(K[v], low)) % q, (L6[0] * low + sum(L6[l] * at[l] for l in C)) % q
            sides.append((extra * pow(LP[6], -1, q) - inner(delta[v], known)) % q * pow(16 * L6[0], -1, q) % q)
            rows.append((matrix(delta[v]) * c[:, None, None] % q).transpose(1, 0, 2))      # 11 sums of delta times c s2
    return key, np.concatenate(rows), np.concatenate(sides)


def on_s2(key, rows, sides):
    x = M.solve(rows.reshape(len(rows), -1), sides)[0] if len(rows) >= 1536 else None
    return x is not None and bool((M.centre(M.intt(x.reshape(256, 6).T)) == key.s2).all())
def on_s1(key, rows, sides):
    """With s2 = t - A s1, slot by slot."""
    m = np.einsum("rxi,ilx->rxl", rows.astype(object), key.A.astype(object)) % q; y = (np.einsum("rxi,ix->r", rows.astype(object), M.ntt(key.t).astype(object)) - sides) % q
    x = M.solve(m.reshape(len(m), -1).astype(np.int64), y.astype(np.int64))[0]
    return M.forges(key.pk, M.centre(M.intt(x.reshape(256, 5).T)), np.random.default_rng(0))


key, rows, sides = run(70, False, False); a, b = on_s2(key, rows, sides), on_s1(key, rows[:22 * 59], sides[:22 * 59])
check("both rules out: 22 equations in each attempt; all of s2 from 70 attempts %s; with t known a key that signs from 59 attempts %s" % (a, b), a and b)
key, rows, sides = run(70, True, False); a, b = on_s2(key, rows, sides), on_s1(key, rows, sides)
check("control, the holder forms the name: s2 from 70 attempts %s, a key that signs %s" % (a, b), not a and not b)
check("control, attempts have the preparers of their nonces: by the model of the batch the nonces fail, and they pass if the holder forms the name too", run(1, False, True) is None and run(1, True, True) is not None)
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
