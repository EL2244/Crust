"""A nonce that is affine in a hashed factor cannot keep its rounding secret (proofs/lower-bounds/reductions.md, on a binding factor).

Run: python3 attacks-bounds-affine-factor.py   (about four minutes on four cores)

The form. The nonce of a request is y = y0 + Y u. The digits u are 16 ternary polynomials (6,492 bits) that a hash draws from the request. Each
signer holds code that gives HighBits(A y) for any digits and shows nothing else. The vectors y0 and Y answer one request, under the tests of FIPS 204.
They lie in +-500,000 and +-40, so that z stays inside its bound.

The move. A corrupt signer picks the one of 16 requests whose challenge is best to divide by, and gets a signature on it, with the digits u.
It runs the code on digits that differ from u at a few places of one polynomial.
On each row of the commitment an output is the cell of b_i + (a d)_i, for the change d, b = w of the signed request and a = A times one column of Y.
1. Changes at one place give each unknown up to q / 16.
2. Changes at four places then lift to the integers, and each output is a pair of inequalities. The reader projects its estimate onto each
   inequality that it breaks, and keeps those near an edge.
3. A linear program gives an inner point of the kept inequalities, and Newton steps give their centre.
4. w - (A z - c t1 2^13) = c (s2 - t0). Division by c over the rationals and rounding give s2 - t0, five rows give s1, and s1 signs.
The changes are drawn at random, and all 1,536 outputs of a run are read. In a second form they are aimed after 4,096 such runs: the reader matches
sums of two values, so that one output lies near an edge by its estimate, reads this output alone, and solves again after 1,536 runs on each row.

Controls: too few outputs; code whose nonce is hashed afresh from the digits; a second mask y' = y0' + Y' u in the commitment, under which the
move finds w as before and one signature shows only y' + c (s2 - t0). This signer has no test on low bits.
Ideal: the code is a box, and so are the sharing of the key and the joint tests. Sizes, hashes and the verifier are those of ML-DSA-65.
"""
from math import log2
from multiprocessing import Pool

from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from _bounds_plays import *

COLUMNS, WEIGHT, BATCH, AIMED, W = 16, 4, 4096, 1536, 2 * GAMMA2


@numba.njit
def cell_of(r):
    r %= Q
    r0 = r % W
    if r0 > GAMMA2:
        r0 -= W
    return 0 if r - r0 == Q - 1 else (r - r0) // W


@numba.njit
def cells(b, a, places, steps):
    """HighBits(b + a d) for changes d with the given steps at the given places."""
    out = np.empty((len(places), K, N), dtype=np.uint8)
    for j in range(len(places)):
        for r in range(K):
            for i in range(N):
                v = b[r, i]
                for e in range(places.shape[1]):
                    k = i - places[j, e]
                    v += steps[j, e] * (a[r, k] if k >= 0 else -a[r, k + N])
                out[j, r, i] = cell_of(v)
    return out


class Group:
    """The signers as one box: the key, the vectors of one nonce, the code that each signer holds, and one answer."""

    def __init__(g, key, rng, form):
        g.key, g.form, g.spent = key, form, False
        g.y0, g.Y = rng.integers(-500000, 500001, (L, N)), rng.integers(-40, 41, (COLUMNS, L, N))
        mask = form == "second mask"
        g.m0, g.M = rng.integers(-9000, 9001, (K, N)) * mask, rng.integers(-40, 41, (COLUMNS, K, N)) * mask
        g.images = (apply(g.key.A, g.Y) + g.M) % Q

    @staticmethod
    def digits(request):
        return (np.frombuffer(shake256(b"digits" + request, 4 * COLUMNS * N), dtype=np.uint32) % 3).astype(np.int64).reshape(COLUMNS, N) - 1

    def nonce(g, u):
        if g.form == "hashed":
            fresh = np.random.default_rng(list(shake256(g.y0.tobytes() + u.tobytes(), 32)))
            return fresh.integers(-500000, 500001, (L, N)), 0
        return g.y0 + sum(zmul(u[k], g.Y[k]) for k in range(COLUMNS)), g.m0 + sum(zmul(u[k], g.M[k]) for k in range(COLUMNS))

    def commitment(g, u):
        y, m = g.nonce(u)
        return (apply(g.key.A, y) + m) % Q

    def sign(g, request):
        assert not g.spent
        g.spent, u = True, g.digits(request)
        y, w = g.nonce(u)[0], g.commitment(u)
        ct, c = challenge(message_hash(g.key.pk, request), high(w))
        if g.form != "second mask" and np.abs(decompose(w - zmul(c, g.key.s2))[1]).max() >= GAMMA2 - BETA:
            return None
        return finish(g.key.A, g.key.t1, high(w), ct, c, y + zmul(c, g.key.s1))

    def code(g, u, places, steps):
        """The outputs on the digits u, changed at distinct places of the first polynomial. Digits out of range are refused."""
        assert places.shape == steps.shape and (np.abs(u) <= 1).all() and (places >= 0).all() and (places < N).all() and (np.abs(u[0][places] + steps) <= 1).all() and (np.diff(np.sort(places, axis=1), axis=1) > 0).all()
        if g.form == "hashed":
            out = []
            for p, s in zip(places, steps):
                v = u.copy()
                v[0, p] += s
                out.append(high(g.commitment(v)))
            return np.array(out, dtype=np.uint8)
        return cells(g.commitment(u), g.images[0], places, steps)


def edges(cell):
    cell = cell.astype(np.int64)
    return W * cell - GAMMA2 + (cell != 0), W * cell + GAMMA2


def intervals(w1, places, steps, out):
    """Step 1, for one row: the middles of the cells of b, and of the intervals that all outputs leave for a. None if an interval is empty."""
    (blo, bhi), (lo, hi) = edges(w1), edges(out)
    i = np.arange(N)[None, :]
    k, sign = (i - places) % N, np.where(i >= places, steps, -steps)
    x, y = np.where(sign > 0, lo - bhi, blo - hi), np.where(sign > 0, hi - blo, bhi - lo)  # a_k lies in [x, y] modulo q
    alo, ahi = np.zeros(N, dtype=np.int64), np.zeros(N, dtype=np.int64)
    alo[k[0]], ahi[k[0]] = x[0], y[0]
    lift = np.rint(((alo + ahi)[k] - x - y) / (2 * Q)).astype(np.int64) * Q
    np.maximum.at(alo, k, x + lift)
    np.minimum.at(ahi, k, y + lift)
    return None if (alo > ahi).any() else ((blo + bhi) / 2, (alo + ahi) / 2)


@numba.njit
def project(b, a, places, steps, out, near, kept, count):
    """Step 2. An inequality near an edge is kept as (run, place, side, bound)."""
    for r in range(K):
        for j in range(len(places)):
            for i in range(N):
                v = b[r, i]
                for e in range(WEIGHT):
                    k = i - places[j, e]
                    v += steps[j, e] * (a[r, k] if k >= 0 else -a[r, k + N])
                mid = W * np.int64(out[j, r, i])
                mid += Q * np.rint((v - mid) / Q)
                lo, hi = mid - GAMMA2 + (out[j, r, i] != 0) - 0.5, mid + GAMMA2 + 0.5
                if v - lo < near or hi - v < near:
                    n = count[r]
                    if n < kept.shape[1]:
                        side = 1.0 if hi - v < near else -1.0
                        kept[r, n, 0], kept[r, n, 1], kept[r, n, 2] = i, side, hi if side > 0 else lo
                        for e in range(WEIGHT):
                            k = i - places[j, e]
                            kept[r, n, 3 + 2 * e], kept[r, n, 4 + 2 * e] = k % N, steps[j, e] if k >= 0 else -steps[j, e]
                        count[r] = n + 1
                    move = (lo - v if v < lo else hi - v if v > hi else 0.0) / (1 + WEIGHT)
                    if move != 0.0:
                        b[r, i] += move
                        for e in range(WEIGHT):
                            k = i - places[j, e]
                            if k >= 0:
                                a[r, k] += steps[j, e] * move
                            else:
                                a[r, k + N] -= steps[j, e] * move


@numba.njit
def aim(b, a, digits, near, count, seed):
    """Changes at four places whose output at one place lies, by the estimate, within near of an edge. Sums of two values are sorted and matched."""
    np.random.seed(seed)
    pairs = np.array([(k, l, s, t) for k in range(N) for l in range(k) for s in (1, -1) for t in (1, -1)])
    sums = (pairs[:, 2] * a[pairs[:, 0]] + pairs[:, 3] * a[pairs[:, 1]]) % W
    order = np.argsort(sums)
    pairs, sums = pairs[order], sums[order]
    places, steps, at, j = np.zeros((count, WEIGHT), np.int64), np.zeros((count, WEIGHT), np.int64), np.zeros(count, np.int64), 0
    while j < count:
        i, x = j % N, np.random.randint(len(pairs))
        y = np.searchsorted(sums, (GAMMA2 + 0.5 + near * (2 * np.random.random() - 1) - b[i] - sums[x]) % W) % len(pairs)
        k = np.array([pairs[x, 0], pairs[x, 1], pairs[y, 0], pairs[y, 1]])
        sign = np.array([pairs[x, 2], pairs[x, 3], pairs[y, 2], pairs[y, 3]])
        place, step = (i - k) % N, np.where(k <= i, sign, -sign)
        v = (b[i] + (sign * a[k]).sum()) % Q % W
        if len(set(k)) == WEIGHT and np.abs(digits[place] + step).max() <= 1 and abs(v - GAMMA2 - 0.5) <= near:
            places[j], steps[j], at[j] = place, step, i
            j += 1
    return places, steps, at


def read_one(b, a, places, steps, at, cell):
    """The inequality of the aimed output, at the edge that is nearest to the estimate, in the form of project."""
    k, sign = (at[:, None] - places) % N, np.where(places <= at[:, None], steps, -steps)
    v = b[at] + (sign * a[k]).sum(1)
    lo, hi = edges(cell)
    lift = Q * np.rint((v - (lo + hi) / 2) / Q)
    upper = hi + lift - v < v - lo - lift
    rows = np.c_[at, np.where(upper, 1, -1), np.where(upper, hi + lift + 0.5, lo + lift - 0.5), np.zeros((len(at), 2 * WEIGHT))]
    rows[:, 3::2], rows[:, 4::2] = k, sign
    return rows


def centre_of(b, a, kept, near):
    """Step 3, for one row: the analytic centre of the kept inequalities that lie within near of the estimate."""
    n = len(kept)
    columns = np.c_[kept[:, 0], N + kept[:, 3::2]].astype(int)
    M = csr_matrix(((np.c_[np.ones(n), kept[:, 4::2]] * kept[:, 1:2]).ravel(), (np.repeat(np.arange(n), 1 + WEIGHT), columns.ravel())), (n, 2 * N))
    slack = kept[:, 1] * kept[:, 2] - M @ np.r_[b, a]
    M, slack = M[slack < near], slack[slack < near]
    box = [(-near, near)] * (2 * N) + [(None, 1)]
    lp = linprog(np.r_[np.zeros(2 * N), -1], A_ub=csr_matrix(np.c_[M.toarray(), np.ones(M.shape[0])]), b_ub=slack, bounds=box)
    if lp.status != 0 or lp.x[-1] <= 0:
        return centre_of(b, a, kept, 3 * near)
    x = lp.x[:-1]
    for _ in range(30):
        s = slack - M @ x
        step = np.linalg.solve((M.T @ M.multiply(1 / s[:, None] ** 2)).toarray() + np.eye(2 * N) / near**2, -(M.T @ (1 / s)) - x / near**2)
        rise = M @ step
        x = x + step * min(1, 0.9 * (s[rise > 0] / rise[rise > 0]).min())
    return b + x[:N], a + x[N:]


def key_from_commitment(pk, sig, w):
    """Step 4, on a real estimate of w."""
    ct, z, _ = sig_decode(sig)
    c, t1 = sample_in_ball(ct), unpack(pk[32:], 10).reshape(K, N)
    v = (apply(expand_a(pk[:32]), z) - mul(c, t1 << D)) % Q
    gap = w - v
    gap -= Q * np.rint(gap / Q)
    return key_from(pk, np.rint(coefficients(values(gap) / values(c))))


def pick_request(pk, code, rng):
    """The code shows the challenge of a request ahead. Of 16 requests the reader takes the one whose challenge is best to divide by."""
    none = np.zeros((1, 0), dtype=np.int64)
    cost = lambda m: (np.abs(values(challenge(message_hash(pk, m), code(Group.digits(m), none, none)[0].astype(np.int64))[1])) ** -2).mean()
    return min((rng.bytes(16) for _ in range(16)), key=cost)


def move(pk, code, request, sig, stops, rng, aimed):
    """The reader has the public key, the code, one request and its signature. Yields runs, outputs read, the estimate of w and s1 or None at each stop."""
    u = Group.digits(request)
    ct, z, h = sig_decode(sig)
    w1 = use_hint(h, apply(expand_a(pk[:32]), z) - mul(sample_in_ball(ct), unpack(pk[32:], 10).reshape(K, N) << D))
    one = np.array([(p, s) for p in range(N) for s in (1, -1) if abs(u[0, p] + s) <= 1])
    out = code(u, one[:, :1], one[:, 1:])
    first = [intervals(w1[r], one[:, :1], one[:, 1:], out[:, r]) for r in range(K)]
    if any(f is None for f in first):
        yield len(one), len(one) * K * N, None, None
        return
    b, a = (np.array(x) for x in zip(*first))
    runs, kept, count = len(one), np.zeros((K, 400000, 3 + 2 * WEIGHT)), np.zeros(K, dtype=np.int64)
    for stop in stops:
        while runs < stop:
            places = rng.random((BATCH, N)).argpartition(WEIGHT, axis=1)[:, :WEIGHT].copy()
            steps = np.where(u[0][places] == 0, rng.integers(0, 2, places.shape) * 2 - 1, -u[0][places])
            project(b, a, places, steps, code(u, places, steps), min(2000.0, 20 + 40.0 * W / runs), kept, count)
            runs += BATCH
        found = [centre_of(b[r], a[r], kept[r, :count[r]], 10 + 10.0 * W / runs) for r in range(K)]
        b, a = (np.array(x) for x in zip(*found))
        yield runs, runs * K * N, b, key_from_commitment(pk, sig, b)
    read, kept = runs * K * N, [kept[r, :count[r]] for r in range(K)]
    for near in aimed:
        for r in range(K):
            places, steps, at = aim(b[r], a[r], u[0], near, AIMED, rng.integers(2**31))
            kept[r] = np.r_[kept[r], read_one(b[r], a[r], places, steps, at, code(u, places, steps)[np.arange(AIMED), r, at])]
            b[r], a[r] = centre_of(b[r], a[r], kept[r], 3 * near)
        runs, read = runs + K * AIMED, read + K * AIMED
        yield runs, read, b, key_from_commitment(pk, sig, b)


def play(job):
    """The stops up to the first forgery: runs, outputs read, the deviation of the error on the median row of w, and the verdict."""
    seed, form, stops, aimed = job
    rng, out, sig = np.random.default_rng(seed), [], None
    key = Key(rng)
    while sig is None:
        g = Group(key, rng, form)
        request = pick_request(key.pk, g.code, rng)
        sig = g.sign(request)
    u = g.digits(request)
    changed = u.copy()
    changed[0, 7] = 0 if u[0, 7] else 1
    assert verify(g.key.pk, request, sig)
    assert (g.code(u, np.array([[7]]), np.array([[changed[0, 7] - u[0, 7]]]))[0] == high(g.commitment(changed))).all()
    for runs, read, b, s1 in move(g.key.pk, g.code, request, sig, stops, rng, aimed):
        error = None if b is None else np.median(centre(np.rint(8 * (b - g.commitment(u))).astype(np.int64), 8 * Q).std(1)) / 8
        out.append((runs, read, error, forges(key.pk, s1, rng)))
        if out[-1][3]:
            assert (s1 == key.s1).all()
            break
    return out


if __name__ == "__main__":
    drawn, aims = [2**17, 2**19] + [i * 2**17 for i in range(5, 13)], [3000 * 0.45**i + 3 for i in range(14)]
    jobs = [(s, "affine", drawn, []) for s in range(3)] + [(s, "affine", [4096], aims) for s in range(3)]
    with Pool(4) as pool:
        got = pool.map(play, jobs + [(0, "second mask", [4096], aims), (0, "hashed", [4096], aims)], 1)
    print(f"An output lies at an edge of its cell with chance 2^{log2(2 / W):.1f}")
    print("Form; key; log2 of runs and of outputs read at the first forgery; deviation of the error on w there, on the median row")
    for (seed, _, _, aimed), x in zip(jobs, got):
        check(f"{'aimed' if aimed else 'drawn'}; {seed}; {log2(x[-1][0]):.1f}, {log2(x[-1][1]):.1f}; {x[-1][2]:.2f}", x[-1][3])
    for i in (0, 1):
        check(f"control, drawn, too few: 2^{log2(got[0][i][0]):.0f} runs leave the errors " + ", ".join(f"{x[i][2]:.1f}" for x in got[:3]) + ", and no forgery",
              not any(x[i][3] for x in got[:3]))
    last = got[-2][-1]
    check(f"control, a second mask: 2^{log2(last[0]):.1f} runs leave the error {last[2]:.2f} on w, and no forgery", last[2] < 0.3 and not last[3])
    check("control, a hashed nonce: the outputs of step 1 fit no affine map", got[-1][-1][2] is None)
    done()
