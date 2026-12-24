#!/usr/bin/env python3
"""One-round Rime, stamped (suite 10) and plain (suite 13): how many uses of one token give a share, and how many tokens that are used twice.
It serves the row and the paragraph on the one-round form in security/randomness-local.md.
Run: python3 randomness-rime-once-counts.py      (about six minutes on four cores)
     python3 randomness-rime-once-counts.py long > _randomness-rime-once-counts.txt      (part 3 in full, one to two core-hours)

Party 1 is honest, the other T - 1 signers and the coordinator are corrupt, and one state of party 1 serves several requests of Sign. Less masks and known pieces, an answer
on attempt j is y_j + (sum over a of d_a p_a) + c s_1, for one nonce y_j, the m columns p_a, the digits d_a and the piece s that the corrupt parties lack.
 1. Uses. Two answers on one attempt cancel y_j, and their difference is far below q, so it holds over the integers. With m differences the matrix D of digits is square, Cramer's
    rule fixes s_1 modulo det D, and one rounding by det D gives s_1. This is run on messages of the reference. Ideal in the counts: a signer answers each attempt with chance 1/M,
    independently. The coordinator passes over contents in which the filter leaves an attempt with no challenge. The coin that stops one token in 4,096 is left out.
 2. Tokens used twice. The image of the difference of two answers shows (c - c') s_2 + sum over a of (d_a - d'_a) e_a, where e_a is the second part of a column less the five
    bits that a commitment drops, of variance vc2 + (32^2 - 1)/12. Least squares must round 1,792 of the 2,048 coefficients of s_2, which give the piece from its public
    image by linear algebra. These are seven fixed polynomials, or the coefficients that lie nearest to integers. The rule for the gain is rough, and is compared with the digits of the reference.
 3. A model of part 2 on keys of the reference, up to the share at 4 of 5 and up to an eighth of the count at 2 of 2. Ideal: answers as in part 1, rounded Gaussian columns,
    uniform low bits, and no test on digits or challenges.
randomness-rime-once.py solves modulo q, which takes one difference more, and randomness-rime-once-twice.py plays the equation of part 2 on the reference.
No further search picks the messages and no lattice reduction enters, so all counts bound from above what an attack needs."""
from math import comb, exp, gcd, log2, prod, sqrt
from multiprocessing import Pool

from scipy import fft
from scipy.optimize import brentq
from scipy.special import ndtr
from sympy import isprime, primitive_root

from _rime_once import *

ROWS = [P for byte in (10, 13) for T in range(2, 5) for N in range(T, 9) if (P := suites.params(suites.suite_of(byte), T, N))]
LOW = (32**2 - 1) / 12
good = []


def check(ok): good.append(ok); return "ok" if ok else "FAIL"
def name(P): return f"{P.suite.byte} | {P.T} of {P.N}"
def rate(P): return exp(-P.places[0].lnMZ / P.places[0].Z)


# 1. Uses

def enough(P, p, uses):
    """The chance that this many uses give m differences, if each attempt is answered with chance p."""
    one = np.zeros(uses)
    for h in range(uses + 1):
        one[max(h - 1, 0)] += comb(uses, h) * p**h * (1 - p)**(uses - h)
    law = np.ones(1)
    for _ in range(P.K):
        law = np.convolve(law, one)
    return law[len(P.bases):].sum()


def median(P, p): return next(u for u in range(1, 99) if enough(P, p, u) >= 0.5)


def drawn(P, p, uses, rng, tokens=200000):
    """The same chance from coins, and the chance for m + 1 differences, which is the control."""
    differences = np.maximum(rng.binomial(uses, p, (tokens, P.K)) - 1, 0).sum(1)
    return (differences >= len(P.bases)).mean(), (differences > len(P.bases)).mean()


def cramer(M, p):
    """M[root, equation, column] modulo the prime p, with the n columns of a square matrix first. Its determinant, and the numerators of the last unknown for the other columns."""
    n, scale = M.shape[1], 1
    for e in range(n - 1):
        scale = scale * M[:, e, e] % p
        M[:, e] = M[:, e] * np.array([pow(int(x), -1, p) for x in M[:, e, e]])[:, None] % p
        M[:, e + 1:] = (M[:, e + 1:] - M[:, e + 1:, e:e + 1] * M[:, e:e + 1]) % p
    return M[:, -1, n - 1:] * scale[:, None] % p


def cramer_over_integers(rows):
    """The same in Z[X]/(X^256 + 1), from 20 primes of 23 bits. A prime at which a pivot is zero is passed over."""
    found, at = {}, np.outer(np.arange(256), 2 * np.arange(256) + 1)
    for p in filter(isprime, range(2**23 + 1, 0, -512)):
        root = pow(primitive_root(p), (p - 1) // 512, p)
        power = np.array([pow(root, e, p) for e in range(512)])
        try:
            found[p] = cramer((rows % p @ power[at % 512] % p).transpose(2, 0, 1), p).T @ power[-at.T % 512] % p * pow(256, -1, p) % p
        except ValueError:
            continue
        if len(found) == 20:
            whole = prod(found)
            value = sum(x.astype(object) * (whole // p * pow(whole // p, -1, p)) for p, x in found.items()) % whole
            value = np.where(value > whole // 2, value - whole, value)
            assert abs(value).max() < whole >> 40
            return value


def product(a, b): return (lambda x: x[:len(a)] - np.append(x[len(a):], 0))(np.convolve(a, b))  # modulo X^n + 1, on Python integers
def constant(a, b): return a[0] * b[0] - a[1:] @ b[:0:-1]


def cofactor(d):
    """The norm of d, and the norm over d."""
    if len(d) == 1:
        return d[0], np.ones(1, object)
    turned, up = d * (-1)**np.arange(len(d)), np.zeros(len(d), object)
    norm, up[::2] = cofactor(product(d, turned)[::2])
    return norm, product(turned, up)


def from_differences(D, g, y):
    """s from y = D p + g s. Cramer's rule gives det p_m = Y - n s, so n s = Y modulo det. Away from a small factor G of the norm of det, s is congruent to an integer."""
    det, n, *Y = cramer_over_integers(np.concatenate([D, g[:, None], y], 1))
    norm, other = cofactor(det)
    alpha, rest = constant(n, other), norm
    while (common := gcd(rest, 2 * alpha)) > 1:
        rest //= common
    G, inverse, out = norm // rest, pow(alpha, -1, rest), []
    for x in Y:
        integer = G * (constant(x, other) * inverse % rest)
        left = -product(det, (2 * integer * other + norm) // (2 * norm))
        left[0] += integer
        out.append(left // G)
    return np.concatenate(out)


def on_reference(job):
    """Copies of one state answer until m differences are in hand. Case A has T - 1 corrupt signers. In case B nobody is corrupt, all are copied, and sums of answers show."""
    byte, T, N, case, number, spoiled = job
    key, name = born(byte, T, N, "once"), f"counts/{byte}/{T}/{N}/{case}/{number}"
    P, S = key.P, tuple(range(1, T + 1))
    hit, corrupt = (S, {}) if case == "B" else ((1,), {i: key.shares[i] for i in S[1:]})
    theirs = {U: x[:P.n1] for a in corrupt.values() for U, x in a.pieces.items()}
    known = sum((core.weight(P, 1, S, U) * x for U, x in theirs.items()), np.zeros(P.n1, np.int64)) * pow(P.L, -1, q) % q
    xs, first, rows, use = signers(key, S), {}, [], 0
    old = ahead(xs, name, bind=False)
    saved = copy.deepcopy(xs)
    while len(rows) < len(P.bases):
        xs |= {i: copy.deepcopy(saved[i]) for i in hit}
        co, use = ahead(xs, f"{name}/{use}", old, hit), use + 1
        z = [responses(P, xs[i].sign(b, yes)) for i, b in requests(co, b"message %d" % use, f"{name}/{use}").items() if i in hit]
        for k in (k for k in z[0] if all(k in x for x in z)):
            row = np.array(co.content.u[k]), co.picks[k].c, unmasked(corrupt, 1, S, co.lb, k, sum(x[k] for x in z)) - core.times(co.picks[k].c, known)
            rows += [[a - b for a, b in zip(row, first[k])]] if k in first else []
            first.setdefault(k, row)
    D, g, y = map(np.array, zip(*rows[:len(P.bases)]))
    y = core.centred(y).reshape(-1, 7, 256)
    y[0, :, 0] += spoiled
    return use, len(rows), bool((from_differences(D, g, y) == secret(key)[:P.n1] - sum(theirs.values())).all())


# 2. Tokens used twice

TWIST = np.exp(1j * np.pi * np.arange(128) / 256)
def at_roots(x): return fft.ifft((x[..., :128] + 1j * x[..., 128:]) * TWIST, norm="forward", overwrite_x=True)  # one root of each conjugate pair
def from_roots(X): return (lambda x: np.concatenate([x.real, x.imag], -1))(fft.fft(X, norm="forward") / TWIST)


def all_right(error, kept):
    """The chance that 1,792 coefficients all round truly, if they are the share kept of all that lies nearest to integers."""
    near = lambda d, ks: sum(ndtr((k + d) / error) - ndtr((k - d) / error) for k in ks)
    d = brentq(lambda d: near(d, range(-3, 4)) - kept, 0, 0.5) if kept < 1 else 0.5
    return (near(d, [0]) / near(d, range(-3, 4)))**1792


WHOLE, SUREST = (brentq(lambda error: all_right(error, kept) - 0.5, 0.05, 0.4) for kept in (1, 7 / 8))


def gain(P):
    """The precision on a coefficient of s_2 that one token adds: |c - c'|^2 = 120 times the mean trace x of (D D*)^-1, over the variance of a column. At a root the column a
    of D has the variance v_a. The rule solves sum over a of v_a x / (1 + v_a x) = J. For Gaussian entries and equal v this is exact, x = J / ((m - J) v)."""
    v, p = np.array([512 * (b * b - 1) / 12 for b in P.bases]), rate(P)**2
    trace = lambda J: brentq(lambda x: (v * x / (1 + v * x)).sum() - J, 0, 1)
    return sum(comb(P.K, J) * p**J * (1 - p)**(P.K - J) * trace(J) for J in range(P.K + 1)) * 120 / (P.column[1] + LOW)


def weights(D, g):
    """(D D*)^-1 g at each root, for D of shape (..., roots, J, m)."""
    return np.linalg.solve(D @ D.conj().swapaxes(-1, -2), g[..., None])[..., 0]


def true_gain(job):
    """The same for pairs of contents of the reference that pass Narrow, with challenges that pass the filter."""
    P, pairs = job
    rng, out = np.random.default_rng([3, P.suite.byte, P.T, P.N]), []

    def content():
        while not stamped.narrow(P, u := [stamped.digits(P, Record(digest=rng.bytes(64), bind=b""), j) for j in range(P.K)]):
            pass
        return np.array(u), np.array([next(c for _ in range(99) if core.passes_filter(P, c := fips.sample_in_ball(87, rng.bytes(64)))) for _ in range(P.K)])
    for _ in range(pairs):
        (d, c), (e, b) = content(), content()
        D, g, some = at_roots(d - e).transpose(2, 0, 1), at_roots(c - b).T, []
        for _ in range(8):
            both = rng.random(P.K) < rate(P)**2
            some.append((weights(D[:, both], g[:, both]).conj() * g[:, both]).sum(1).real.mean() if both.any() else 0)
        out.append(np.mean(some) / (P.column[1] + LOW))
    return np.mean(out), np.std(out) / sqrt(pairs)


# 3. The model up to the share

BLOCK = 1024


def block(job):
    """The two sums of least squares over 1,024 tokens. In the control the term of s_2 is left out of the answers."""
    T, N, number, leak = job
    key = born(10, T, N, "once")
    P, S = key.P, at_roots(pieces(key)[tuple(range(2, T + 1))][key.P.n1:].reshape(8, 256).astype(float)).T
    rng, m, top, bottom = np.random.default_rng([4, T, N, number, int(leak)]), len(P.bases), np.zeros((128, 8), complex), np.zeros(128)
    gaps = {b: (np.arange(b * b) // b - np.arange(b * b) % b).astype(np.int8) for b in set(P.bases)}
    for J, count in enumerate(np.bincount(rng.binomial(P.K, rate(P)**2, BLOCK))):
        for n in [min(16, count - a) for a in range(0, count, 16)] * (J > 0):
            d = np.empty((m, n, J, 256), np.int8)
            for b, gap in sorted(gaps.items()):
                where = np.equal(P.bases, b)
                d[where] = gap[rng.integers(0, b * b, (where.sum(), n, J, 256), np.uint8)]
            u = rng.random((2, n, J, 256))
            c = (u <= np.partition(u, 59)[..., 59:60]) * (2.0 * rng.integers(0, 2, u.shape) - 1)
            p = np.rint(rng.standard_normal((m, 8, n, 256)) * sqrt(P.column[1])) - rng.integers(0, 32, (m, 8, n, 256), np.uint8) + 15.5
            D, g = np.ascontiguousarray(at_roots(d).transpose(1, 3, 2, 0)), at_roots(c[0] - c[1]).transpose(0, 2, 1)
            y = D @ np.ascontiguousarray(at_roots(p).transpose(2, 3, 0, 1)) + leak * g[..., None] * S[:, None]
            w = weights(D, g).conj()
            top, bottom = top + np.einsum("nsj,nsjk->sk", w, y), bottom + np.einsum("nsj,nsj->s", w, g).real
    return top, bottom


def solve(rows, right):
    """The last unknown of a square system in R_q. rows[e, u] and right[e, polynomial] are values at the roots."""
    det, *numerators = cramer(np.concatenate([rows, right], 1).transpose(2, 0, 1) % q, q).T
    return core.centred(fips.ntt_inverse(np.array(numerators) * np.array([pow(int(x), -1, q) for x in det])))


def share_from(key, near, dropped):
    """The image t = A s_1 + s_2 and a row h with h A = 0 give 256 equations h s_2 = h t, which fix s_2 at 256 dropped places. Whether this gives a short s_1, and it is the piece."""
    P, U = key.P, tuple(range(2, key.P.T + 1))
    A, t, s2 = fips.expand_a(87, key.g.rho), key.g.images[U], near.copy()
    h = np.array([solve(np.roll(A[:7].transpose(1, 0, 2), 6 - r, 1), -A[7][:, None]) for r in range(7)] + [np.eye(1, 256, dtype=np.int64)[0]])
    s2[dropped] = 0
    M = np.array([core.rotate(h[x // 256], x % 256) for x in dropped] + [fips.ntt_inverse((fips.ntt(h) * fips.ntt(t - s2) % q).sum(0))]).T % q
    for e in range(256):
        pivot = e + np.flatnonzero(M[e:, e])[0]
        M[[e, pivot]] = M[[pivot, e]]
        M[e] = M[e] * pow(int(M[e, e]), -1, q) % q
        M[np.arange(256) != e] = (M - np.outer(M[:, e], M[e]))[np.arange(256) != e] % q
    s2[dropped] = core.centred(M[:, -1])
    s1 = np.concatenate([solve(np.roll(A[:7], 6 - l, 1), fips.ntt(t - s2)[:7, None]) for l in range(7)])
    return np.abs(s1).max() < 2**P.places[0].nb and (np.concatenate([s1, s2]) == pieces(key)[U]).all()


def model(pool, T, N, steps, leak=True):
    """One line for each count of tokens, 2^(step / 2)."""
    key = born(10, T, N, "once")
    s2, top, bottom, done = pieces(key)[tuple(range(2, T + 1))][key.P.n1:].reshape(8, 256), 0, 0, 0
    for step in steps:
        for a, b in pool.imap(block, [(T, N, number, leak) for number in range(done, round(2**(step / 2) / BLOCK))], 2):
            top, bottom, done = top + a, bottom + b, done + 1
        guess = from_roots((top / bottom[:, None]).T)
        near, said = np.rint(guess).astype(np.int64).flatten(), lambda found: "yes" if found else "no"
        wrong, unsure = near != s2.flatten(), np.argsort(np.abs(guess.flatten() - near))[1792:]
        yield (f"{T} of {N} | {done * BLOCK} | {(guess * s2).sum() / (s2 * s2).sum():.3f} | {sqrt(((guess - leak * s2)**2).mean()):.3f}"
               f" | {wrong.sum() - wrong.reshape(8, 256).sum(1).max()}, {said(any(share_from(key, near, 256 * r + np.arange(256)) for r in range(8)))}"
               f" | {wrong.sum() - wrong[unsure].sum()}, {said(share_from(key, near, unsure))}")


def judged(line, slope=1):
    """A line of the model beside the rule. The error is a root mean square over 2,048 coefficients, so it is good to 1.6%."""
    size, tokens, found, error, *_ = line.split(" | ")
    key = born(10, *map(int, size.split(" of ")), "once")
    law = (int(tokens) * gain(key.P))**-0.5
    spread = law / np.linalg.norm(pieces(key)[tuple(range(2, key.P.T + 1))][key.P.n1:])
    return f"{line} | {log2(int(tokens)):.1f} | {law:.3f} | {spread:.3f} | {check(abs(float(error) / law - 1) < 0.06 and abs(float(found) - slope) < 4 * spread + 0.001)}"


LONG = ((4, 5, (28, *range(32, 38))), (2, 2, (28, 32, 36, 38)))

if __name__ == "__main__":
    if sys.argv[1:] == ["long"]:
        print("python3 randomness-rime-once-counts.py long > _randomness-rime-once-counts.txt")
        with Pool() as pool:
            for row in LONG:
                for line in model(pool, *row):
                    print(line, flush=True)
        sys.exit()
    print("1. suite | T of N | m | K | M | one signer: chance that 3, 4, 5, 6, 7 uses suffice | median | sums over all signers, nobody corrupt: median")
    for P in ROWS:
        p = rate(P)
        print(f"{name(P)} | {len(P.bases)} | {P.K} | {1 / p:.3f} | {enough(P, p, 3):.1e}, {', '.join(f'{enough(P, p, u):.3f}' for u in (4, 5, 6, 7))} | {median(P, p)} | {median(P, p**P.T)}")
    rng = np.random.default_rng(1)
    for P, uses in ((ROWS[1], 5), (ROWS[6], 3), (ROWS[-1], 3)):
        want, (got, less) = enough(P, rate(P), uses), drawn(P, rate(P), uses, rng)
        error = sqrt(want * (1 - want) / 200000)
        print(f"{name(P)} | {uses} uses of 200,000 tokens: {got:.4f} +- {error:.4f}, against {want:.4f}; control, m + 1 differences: {less:.4f} | {check(abs(got - want) < 4 * error < abs(less - want))}")
    draws = [fips.sample_in_ball(87, rng.bytes(64)) for _ in range(20000)]
    print("Of 20,000 challenges " + " and ".join(f"{sum(core.passes_filter(P, c) for c in draws):,} pass the filter of suite {P.suite.byte}" for P in (ROWS[0], ROWS[-1])) + ". An attempt has one choice in suite 10 and 16 in suite 13.")
    print("suite | T of N | case | play on the reference | uses | differences in hand, of which the first m serve | s_1 is right")
    jobs = [(10, 2, 3, "A", 0, 0), (10, 2, 3, "A", 1, 0), (10, 3, 5, "A", 0, 0), (10, 3, 5, "A", 1, 0), (10, 4, 5, "A", 0, 0), (13, 3, 5, "A", 0, 0), (10, 2, 3, "B", 0, 0), (10, 2, 3, "A", 0, 1)]
    with Pool(4) as pool:
        for (byte, T, N, case, _, spoiled), (uses, have, right) in zip(jobs, pool.map(on_reference, jobs, 1)):
            print(f"{byte} | {T} of {N} | {case} | {'control, one value changed by 1' if spoiled else 'copies'} | {uses} | {have} | {right} | {check(right != spoiled)}")
    print(f"\n2. Rounding passes with chance 1/2 at the error {WHOLE:.4f} for seven fixed polynomials, and at {SUREST:.4f} for the 1,792 surest coefficients.")
    e = rng.normal(0, SUREST, (4000, 2048))
    surest, whole = (np.take_along_axis(np.rint(e), np.argsort(abs(e - np.rint(e)))[:, :1792], 1) == 0).all(1).mean(), (np.rint(e[:, :1792]) == 0).all(1).mean()
    print(f"Of 4,000 draws at the larger error {surest:.3f} +- 0.008 pass; control, seven fixed polynomials: {whole:.3f} | {check(abs(surest - 0.5) < 0.032 and whole < 0.01)}")
    with Pool(4) as pool:
        print("suite | T of N | mean J | log2 of tokens used twice by the rule, seven fixed polynomials | surest coefficients | gain on 100 pairs of contents, over the rule")
        for P, (mean, error) in zip(ROWS, pool.map(true_gain, [(P, 100) for P in ROWS], 1)):
            print(f"{name(P)} | {P.K * rate(P)**2:.1f} | {log2(WHOLE**-2 / gain(P)):.1f} | {log2(SUREST**-2 / gain(P)):.1f} | {mean / gain(P):.3f} +- {error / gain(P):.3f} | {check(abs(mean - gain(P)) < 4 * error)}")
        print("\n3. Suite 10. T of N | tokens | slope | error | best seven polynomials: wrong coefficients, the share follows | the same for the surest coefficients | log2 of tokens | error by the rule | error of the slope")
        stored = Path(__file__).with_name("_randomness-rime-once-counts.txt").read_text().splitlines()[1:]
        print("\n".join(map(judged, stored)))
        for T, N, steps in LONG:
            print(f"the first line of {T} of {N} is found again:", check(next(model(pool, T, N, steps)) in stored))
        print("control, no term of s_2 in the answers:", judged(next(model(pool, 4, 5, [26], False)), 0))
    sys.exit(not all(good))
