"""The least largest variance of a part in a sharing on two blocks (proofs/glaze-block-keys.md, Theorem 1 and Table 1).

Run: python3 block_keys_bound.py   (about two minutes)
The lower value comes from the dual of the program and the upper one from a feasible Gram matrix. On the last row, with f < T - 1, the lower value
rests on an inner minimum and is no bound. Checks: with one block the program returns the
optimum over all sharings that lower-bounds/local-nonce-sharing.md prints, and in four small cases it agrees with a solve on whole matrices, one
row for each coalition, that uses no representation. Control: with the vectors of the second block left out the value falls.
"""
from _block_keys import *


def whole(n, t, blocks=(0, 1)):
    """The same program on the Gram matrix of all coalitions."""
    parties = [set(range(n[0])), set(range(n[0], sum(n)))]
    coalitions = [set(j) for j in combinations(range(sum(n)), t - 1)]
    kind = np.unique([len(j & parties[0]) for j in coalitions], return_inverse=True)[1]
    vectors = []
    for k in range(max(0, t - n[1]), min(n[0], t) + 1):
        for b, size in ((0, k), (1, t - k)):
            if size and b in blocks:
                vectors.append(np.array([[1 / len(set(s) - j) if i not in j and size > len(j & parties[b]) else 0 for j in coalitions]
                                         for s in combinations(sorted(parties[b]), size) for i in s]))
    means, count = [a.T @ a / len(a) for a in vectors], np.bincount(kind)
    mu, lam, low, high = np.ones(len(means)) / len(means), np.ones(len(count)) / len(count), 0, np.inf
    while high > low * 1.0002:
        d = np.sqrt((lam / count)[kind])
        w, v = np.linalg.eigh(np.outer(d, d) * sum(m * x for m, x in zip(mu, means)))
        v, root = v[:, w > 1e-13 * w.max()], np.sqrt(w[w > 1e-13 * w.max()])
        gram, inverse = (v * root) @ v.T / np.outer(d, d), np.outer(d, d) * ((v / root) @ v.T)
        each = np.array([np.einsum("ij,jk,ik->i", a, inverse, a).max() for a in vectors])
        diagonal = np.array([np.diag(gram)[kind == x].max() for x in range(len(count))])
        low, high = max(low, root.sum() ** 2), min(high, each.max() * diagonal.max())
        mu, lam = (np.maximum(x * y / y.max(), 1e-9) for x, y in ((mu, each), (lam, diagonal)))
        mu, lam = mu / mu.sum(), lam / lam.sum()
    return low, high


ok = True
print("T of N; blocks; f | one block: value, parts of a party | two blocks: lower, upper; parts in each block | the mean over a set's signers")
for n, t, f in (((2, 3), 3, 2), ((5, 5), 7, 6), ((9, 10), 13, 12), ((12, 13), 17, 16), ((10, 15), 17, 16), ((8, 17), 17, 16), ((17, 17), 23, 22), ((12, 13), 17, 8)):
    one, two = optimum((0, sum(n)), t, f), optimum(n, t, f, tol=3e-4) if f == t - 1 else optimum(n, t, f, tol=5e-4, damp=0.5)
    mean = "%.3f" % optimum(n, t, f, True)[0] if f == t - 1 else "not run"
    ok = ok and two[0] <= two[1] <= (1.0003 if f == t - 1 else 1.0005) * two[0] and one[1] < two[0]
    print("%d of %d; %d, %d; %d | %.3f, %s | %.4f, %.4f; %s | %s" % (t, sum(n), *n, f, one[0], f"{comb(sum(n) - 1, t - 1):,}", *two, ", ".join(f"{x:,}" for x in parts(n, t)), mean))
printed = {(3, 5): 1.36, (5, 9): 1.66, (7, 10): 1.67, (7, 25): 2.12, (17, 25): 2.21, (2, 64): 1.44}
same = all(round(optimum((0, n), t)[0], 2) == x for (t, n), x in printed.items())
print("check, one block returns the six printed optima:", same)
for n, t in (((2, 3), 3), ((3, 4), 5), ((4, 5), 5), ((5, 5), 7)):
    a, b, c = optimum(n, t), whole(n, t), whole(n, t, (0,))
    ok = ok and a[0] <= b[1] and b[0] <= a[1] and c[1] < 0.95 * b[0]
    print("check, %d of %d on whole matrices: %.3f, against %.3f; control, one block's parts only: %.3f" % (t, sum(n), b[0], a[0], c[0]))
print("all checks and controls hold" if ok and same else "FAILED")
