"""Stores above f: the Limitations of ideas/test-hidden/glaze-small-keys.md and of ideas/test-hidden/pingo-87.md, and the limits on a ramp in section 1 of proofs/pingo-87.md.

Run: python3 ramp_stores.py   (about three minutes)

Parts 1 and 2 count the pieces that a set of stores lacks on the five lists. Parts 3 and 4 take the sum of the missing pieces as normal.
The opened fraction shows this sum modulo 1, and t gives as many equations as the second part has coefficients. So the stores guess as
many integer parts as the first part has coefficients, those of least entropy, and solve for the others. Part 5 runs this at full size.
"""
from _few import rime
from _shared_keys import RAMP
from _small_keys import *

_mldsa, rng = rime("_mldsa"), np.random.default_rng(7)
Q = _mldsa.Q
mask = lambda parties: sum(1 << (p - 1) for p in parties)
COVERS = {25: None, 31: (1, 3, 4, 9, 13, 14, 16, 17, 19, 20, 22, 26, 27), 34: (2, 6, 7, 12, 16, 17, 18, 19, 20, 21, 23, 25, 27, 31),
          40: (4, 6, 8, 9, 10, 15, 19, 21, 22, 23, 27, 29, 32, 34, 36, 40), 49: (2, 8, 11, 13, 15, 16, 17, 18, 20, 22, 26, 33, 34, 39, 43, 44, 47, 48, 49)}


@njit
def lacks(fam, sets, most):
    """For each set of stores, the number of holder sets that it misses, counted up to 'most'."""
    out = np.zeros(len(sets), np.int64)
    for a in range(len(sets)):
        for u in fam:
            if u & sets[a] == 0:
                out[a] += 1
                if out[a] == most:
                    break
    return out


@njit
def descend(fam, starts, N):
    """The fewest holder sets missed at the end of a search that swaps one store at a time."""
    best, near, gain = len(fam), np.zeros(len(fam), np.int64), np.zeros(N, np.int64)
    for c in starts:
        while True:
            n = now = 0
            for u in fam:
                x = u & c
                if x & (x - 1) == 0:
                    near[n] = u
                    n += 1
                    now += x == 0
            least, move = now, c
            for i in range(N):
                if c >> i & 1:
                    less, missed = c ^ (1 << i), 0
                    gain[:] = 0
                    for u in near[:n]:
                        if u & less == 0:
                            missed += 1
                            for j in range(N):
                                gain[j] += u >> j & 1
                    for j in range(N):
                        if not c >> j & 1 and missed - gain[j] < least:
                            least, move = missed - gain[j], less | (1 << j)
            if move == c:
                break
            c = move
        best = min(best, now)
    return best


@njit
def listed(fam, N):
    """For each number of stores, the count of sets that lack 0, 1, 2 and more pieces, the least lack, and a set with it."""
    x = np.zeros(1 << N, np.int32)
    for u in fam:
        x[u] += 1
    below(x, N)
    count, least, where = np.zeros((N + 1, 4), np.int64), np.full(N + 1, len(fam)), np.zeros(N + 1, np.int64)
    for k in range(1 << N):
        n = N - ones(k)
        count[n, min(x[k], 3)] += 1
        if x[k] < least[n]:
            least[n], where[n] = x[k], ~k & ((1 << N) - 1)
    return count, least, where


pick = lambda N, k, n: np.array([sum(1 << int(j) for j in rng.choice(N, k, replace=False)) for _ in range(n)])
print("1. All sets of stores at 17 of 25: stores | sets | least lack | sets that lack no piece, and their share | share that lacks at most one, and two")
count, least, where = listed(family(17, 25, 10, 30000), 25)
for k in range(10, 15):
    all_ = count[k].sum()
    print(f"   {k} | {all_:,} | {least[k]} | {count[k, 0]:,}, {count[k, 0] / all_:.4f} | {count[k, :2].sum() / all_:.4f}, {count[k, :3].sum() / all_:.4f}")
COVERS[25] = tuple(p + 1 for p in range(25) if where[11] >> p & 1)
assert least[10] > 0 == least[11]

print("2. T of N | f + 3 stores that lack no piece; control, the least lack with one of them left out | the least lack that a search from 10^9 / m starts finds for f + 2 stores"
      " | stores: share of 2,000 random sets that lack no piece, and at most one")
for T, N, f, g, m, *_ in ROWS:
    fam, cover = family(T, N, g, m), COVERS[N]
    whole, less = lacks(fam, np.array([mask(cover)]), m)[0], lacks(fam, np.array([mask(set(cover) - {p}) for p in cover]), m).min()
    half = next(k for k in range(f, T) if m * comb(N - k, g) / comb(N, g) < log(2))
    shares = {k: lacks(fam, pick(N, k, 2000), 2) for k in (half - 1, half)}
    print(f"   {T} of {N} | {', '.join(map(str, cover))}; {less} | {descend(fam, pick(N, f + 2, 10**9 // m), N)} | "
          + "; ".join(f"{k}: {(x == 0).mean():.2f}, {(x < 2).mean():.2f}" for k, x in shares.items()), flush=True)
    assert len(set(cover)) == f + 3 and whole == 0 < less and (shares[half] == 0).mean() > 0.5 > (shares[half - 1] == 0).mean()


def guess(x, dev, n):
    """The n places of least entropy given the fractions, their entropy, and the surprise of the true integer parts there, in bits."""
    j, near = np.arange(-8, 9), np.rint(x)
    w = np.exp(-((x - near)[:, None] + j)**2 / (2 * dev[:, None]**2))
    w /= w.sum(axis=1, keepdims=True)
    h = -(w * np.log2(np.maximum(w, 1e-300))).sum(axis=1)
    at = np.argsort(h)[:n]
    return at, h[at].sum(), -np.log2(w[at, np.clip(near[at], -8, 8).astype(int) + 8]).sum(), int((near[at] != 0).sum())


def trials(key, variance):
    (name, r1, r2), out = KEYS[key], []
    l, k = SHAPE[name][:2]
    dev = np.repeat([r1, r2], [256 * l, 256 * k]) * sqrt(variance)
    for _ in range(200):
        out.append(guess(np.rint(rng.standard_normal(len(dev)) * dev * 1024) / 1024, dev, 256 * l)[1:])
    h, s, wrong = np.array(out).T
    return f"{h.mean():.0f}, {np.median(s):.0f}, {wrong.mean():.1f}, {(wrong == 0).sum()}", h.mean(), (wrong == 0).sum()


print("3. The best guesses on a small key: T of N | pieces missing | for the narrow key, the rebalanced key and ML-DSA-65: mean entropy and median surprise in bits, wrong guesses, trials of 200 with none wrong")
for T, N, f, g, m, v, *_ in ROWS:
    for j in (1, 2, 3) + (5,) * (N == 25):
        found = [trials(key, j * v) for key in ("87 narrow", "87 level", "65")]
        print(f"   {T} of {N} | {j} | " + " | ".join(x[0] for x in found), flush=True)
        assert (found[0][2] > 100) == (j == 1) or N == 49
print("4. The same on all sets: T of N | stores | pieces missing | the three keys")
for T, N, stores in ((17, 25, (15, 14, 13, 12)), (13, 19, (12, 11, 10))):
    for k in stores:
        j = comb(N - k, N - T + 1)
        print(f"   {T} of {N} | {k} | {j} | " + " | ".join(trials(key, j * float(RAMP[N, T][1]))[0] for key in ("87 narrow", "87 level", "65")), flush=True)


@njit
def solve(a, n):
    """Gauss and Jordan modulo q on the first n columns, in place. False if the matrix is singular."""
    for c in range(n):
        p = c
        while p < n and a[p, c] == 0:
            p += 1
        if p == n:
            return False
        row, inverse, base, e = a[p].copy(), 1, a[p, c], Q - 2
        a[p] = a[c]
        while e:
            inverse, base, e = (inverse * base % Q if e & 1 else inverse), base * base % Q, e >> 1
        row = row * inverse % Q
        a[c] = row
        for r in range(n):
            if r != c and a[r, c]:
                x = Q - a[r, c]
                for k in range(c, a.shape[1]):
                    a[r, k] = (a[r, k] + x * row[k]) % Q
    return True


print("5. At full size on ML-DSA-87: key, missing variance | wrong guesses | the key is found | control, one guess moved by 1: the key is found; the largest coefficient")
ps = _mldsa.SETS[87]
ahat = _mldsa.expand_a(ps, rng.bytes(32))
A = np.stack([_mldsa.mat_vec(ahat, u, _mldsa.ZETAS) % Q for u in np.eye(ps.n1, dtype=np.int64)], axis=1)
for key, variance, label in (("87 level", 55 * 0.0005744, "14 stores at 17 of 25 on all sets"), ("87 narrow", 0.055, "one piece at 27 of 40")):
    rho = np.repeat(KEYS[key][1:], [ps.n1, ps.n2])
    x, known = (np.rint(rng.standard_normal(len(rho)) * rho * 1024 * sqrt(y)).astype(np.int64) for y in (variance, 40))  # in steps of 2^-10
    phi, s = (x + known) % 1024, (x + known) // 1024
    t = (A @ s[:ps.n1] + s[ps.n1:]) % Q  # the stores hold known, phi and t
    u = (phi - known + 512) % 1024 - 512
    centre = (known + u - phi) // 1024
    at = guess(u / 1024, rho * sqrt(variance), ps.n1)[0]
    rows, free = at[at >= ps.n1] - ps.n1, np.setdiff1d(np.arange(ps.n1), at)
    right = (t - A @ centre[:ps.n1] - centre[ps.n1:])[rows] % Q
    system = np.column_stack([A[rows][:, free], right, (right - (np.arange(len(rows)) == 0)) % Q])
    assert solve(system, len(rows))
    found = []
    for col in (-2, -1):
        first = centre[:ps.n1].copy()
        first[free] += (system[:, col] + Q // 2) % Q - Q // 2
        found.append(((first == s[:ps.n1]).all(), abs(first).max()))
    print(f"   {key}, {label} | {(centre[at] != s[at]).sum()} | {found[0][0]} | {found[1][0]}; 2^{log2(found[1][1]):.0f}", flush=True)
    assert found[0][0] and not found[1][0]
