#!/usr/bin/env python3
"""What two uses of one token show in the stamped form of Rime, and what accept bits show on a token that is used again.
Run: python3 randomness-rime-once-twice.py      (it imports code/rime/reference)

Part 1 runs the reference. Beside T - 1 corrupt signers, party 1 answers twice on one token. For an attempt j that passes twice,
the adversary forms r = A z - c t* - sum over a of d_a D_a - v from the response, the image t* of the piece s that it lacks, the
published columns D_a and the published top bits v of the nonce. The difference of the two values is the sum of (d_a - d'_a) e_a, less (c - c') s2, where e_a is the second
part of column a with its rounding. The nonce is gone, and no test covers this term.
Part 2 adds such differences up by least squares, on a model of this equation with the key of the reference. Ideal there: uniform
digits and challenges, normal columns, and passes as independent coins, since the test reads only the part that cancels. The
rule for the count is printed, and narrower columns bring it into reach. The key is tested with the verifier of the package cryptography.
The slope is the share of s2 that the estimate holds, and the error is the deviation of one estimated coefficient. The control uses each
token once, and shows the adversary the tested second part of each response with no further noise. Its slope is taken along the whole
share of party 1, which the test reads.
Part 3 gives one core y to the accept test of the reference under many uniform challenges. The test reads c through its inner product
with g = conj(share) y, so the flags show g."""
from math import comb, exp, log2
from multiprocessing import Pool
from statistics import NormalDist

from _rime_once import *

TURN = np.exp(1j * np.pi * np.arange(256) / 256)
def at_roots(x): return np.fft.ifft(x * TURN)[..., :128] * 256
def from_roots(v): return (np.fft.fft(np.concatenate([v, v[..., ::-1].conj()], -1)) / 256 / TURN).real


def setting(T, N):
    key, S = born(STAMPED, T, N), tuple(range(1, T + 1))
    known = {U: s for i in S[1:] for U, s in key.shares[i].pieces.items()}
    return key, S, known, next(U for U in key.g.images if U not in known)


def identity(job):
    T, N, n, twice = job
    key, S, known, star = setting(T, N)
    g, P, name = key.g, key.P, f"twice/{T}/{N}/{n}"
    xs = signers(key, S)
    old = ahead(xs, name)
    own = sum(core.weight(P, 1, S, U) * s for U, s in known.items() if 1 not in U)[:P.n1] * pow(P.L, -1, q) % q

    def use(co, x, message):
        z = responses(P, x.sign(requests(co, message, name)[1], yes))
        columns, tops = split(co.m[1].tops[1] * 32 + 15, P.n2), split(co.m[1].tops[0] * 2**13 + 4095, P.n2)
        bare = {k: unmasked({i: key.shares[i] for i in S[1:]}, 1, S, co.lb, k, v) - core.times(co.picks[k].c, own) for k, v in z.items()}
        return {k: (core.image(P, g.rho, np.concatenate([v % q, -core.times(co.picks[k].c, g.images[star])])) - sum(map(core.times, co.content.u[k], columns)) - tops[k], co.picks[k].c, co.content.u[k]) for k, v in bare.items()}, columns
    true = xs[1].draws(xs[1].states[old.m[1].hd])[2]  # for the judge
    a, columns = use(copy.deepcopy(old), copy.deepcopy(xs[1]), b"one")
    b = use(*(old, xs[1]) if twice else (ahead(xs, name + "/new"), xs[1]), b"two")[0]
    e = [core.centred((core.image(P, g.rho, x) - D) % q) - x[P.n1:] for x, D in zip(true, columns)]
    out = []
    for k in a.keys() & b.keys():
        d = core.centred((a[k][0] - b[k][0]) % q)
        out.append(((d == sum(core.times(u - v, x) for u, v, x in zip(a[k][2], b[k][2], e)) - core.times(a[k][1] - b[k][1], pieces(key)[star][P.n1:])).all(), d.std()))
    return out


def information(P, variance):
    """What one token adds to the inverse variance of each estimated coefficient: J differences on m columns weigh J / (m - J).
    It takes the mean variance of the digits, which is exact where all bases are equal."""
    p, m = exp(-2 * P.places[0].lnMZ / P.places[0].Z), len(P.bases)
    digit = sum((b * b - 1) / 12 for b in P.bases) / m
    return sum(comb(P.K, J) * p**J * (1 - p)**(P.K - J) * J / (m - J) for J in range(P.K + 1)) * 2 * P.dsa.tau / (variance * 512 * digit)


def rule(P, variance): return (2 * NormalDist().inv_cdf(1 - (1 - 0.5**(1 / P.n1)) / 2))**2 / information(P, variance)


def batch(job):
    """The sums of least squares over some tokens. narrow divides the variance of columns and rounding."""
    T, N, narrow, count, seed = job
    key, S, known, star = setting(T, N)
    P, rng = key.P, np.random.default_rng([T, N, narrow, 1, seed])
    p, m, bases = exp(-2 * P.places[0].lnMZ / P.places[0].Z), len(P.bases), np.array(P.bases)[:, None]
    s2, top, bottom = at_roots(pieces(key)[star][P.n1:].reshape(-1, 256)), np.zeros((8, 128), complex), np.zeros(128)
    for _ in range(count):
        if not (J := rng.binomial(P.K, p)):
            continue
        d = at_roots(rng.integers(0, bases, (J, m, 256)) - rng.integers(0, bases, (J, m, 256))).transpose(2, 0, 1)
        c = np.zeros((2, J, 256))
        np.put_along_axis(c, np.argsort(rng.random(c.shape), 2)[..., :P.dsa.tau], rng.choice([-1, 1], (2, J, P.dsa.tau)), 2)
        c = at_roots(c[0] - c[1]).T
        e = at_roots((rng.normal(0, P.column[1]**.5, (m, 8, 256)) + rng.integers(0, 32, (m, 8, 256)) - 15.5) / narrow**.5).transpose(2, 0, 1)
        shown = d @ e - c[:, :, None] * s2.T[:, None, :]
        w = np.linalg.solve(d @ d.conj().transpose(0, 2, 1), c[:, :, None]).conj()
        top -= (w * shown).sum(1).T
        bottom += (w[:, :, 0] * c).sum(1).real
    return top, bottom


def once(job):
    """Single uses at 3 of 5, with normal cores at the roots: the sums of z2 conj(c) and of |c|^2 over the responses that leave."""
    test, seed = job
    key, S, *_ = setting(3, 5)
    P, rng, V = key.P, np.random.default_rng([test, seed]), key.P.places[0].V
    dev = np.repeat([(32 * V)**.5, V**.5], [7, 8])[:, None]
    w = at_roots(core.share(P, key.shares[1].pieces, 1, S).reshape(15, 256) / np.repeat([P.L, 4 * P.L], [7, 8])[:, None]) / dev / 16
    top, bottom = 0, 0
    for _ in range(10):
        c = np.zeros((2000, 256))
        np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :P.dsa.tau], rng.choice([-1, 1], (2000, P.dsa.tau)), 1)
        c, y = at_roots(c), rng.standard_normal((2000, 15, 256)).view(complex) / 2**.5
        v = c[:, None] * w
        e = (2 * (v.conj() * y).real + abs(v)**2).sum((1, 2)) + P.places[0].lnMZ / P.places[0].Z
        passed = (rng.random(2000) < np.exp(-e)) | (not test)
        top, bottom = top + ((y + v)[passed, 7:] * c[passed, None].conj()).sum(0), bottom + (abs(c[passed])**2).sum(0)
    return top, bottom, w[7:]


def gives_key(T, N, guess):
    """Seven of the eight rounded polynomials of s2 and the image give s1 by linear algebra modulo q."""
    key, S, known, star = setting(T, N)
    A, b = fips.expand_a(87, key.g.rho).transpose(2, 0, 1), fips.ntt((key.g.images[star] - guess) % q).T
    for out in range(8):
        M = np.delete(np.concatenate([A, b[:, :, None]], 2), out, 1)
        for col in range(7):
            M[:, col] = M[:, col] * np.array([pow(int(x), -1, q) for x in M[:, col, col]])[:, None] % q
            M = (M - M[:, :, col:col + 1] * M[:, col:col + 1] * (np.arange(7) != col)[:, None]) % q
        if signs_alone(key.g, (fips.ntt_inverse(M[:, :, 7].T).flatten() + sum(known.values())[:key.P.n1]) % q):
            return True
    return False


def bits(job):
    """The flags of one core, or of a new core each time, weigh their challenges. The judge compares the sum with g = conj(share) times the first core."""
    same, count, seed = job
    key = born(STAMPED, 2, 3)
    P, x, rng = key.P, stamped.StampedSigner(key.shares[1]), np.random.default_rng([same, seed])
    share, core_of = core.share(P, key.shares[1].pieces, 1, (1, 2)), lambda n: x.nonce(Record(tk=fresh(f"bits/{n}", 64)), 0)
    y, total, passed = core_of("first"), np.zeros(256), 0
    for n in range(count):
        c = fips.sample_in_ball(87, rng.bytes(64))
        flag = core.accept(P, c, share, y if same else core_of(f"{seed}/{n}"), [int(v) for v in rng.integers(0, 2**64, 64, np.uint64)])
        total, passed = total + (flag - exp(-P.places[0].lnMZ / P.places[0].Z)) * c, passed + flag
    g = sum((1 + 7 * (l >= 7)) * core.times(core.conj(f), v) for l, (f, v) in enumerate(zip(split(share, 256), split(y, 256))))
    return total, g


with Pool() as pool:
    print("Part 1. T of N | second use | attempts that passed twice | the identity holds | deviation of the difference | by the formula | of a nonce")
    for T, N, twice in ((2, 3, True), (3, 5, True), (2, 3, False)):
        seen, P = sum(pool.map(identity, [(T, N, n, twice) for n in range(4)]), []), born(STAMPED, T, N).P
        formula = (512 * sum((b * b - 1) / 12 for b in P.bases) * (P.column[1] + 85.25))**.5
        print(f"{T} of {N} | {'the same token' if twice else 'control, a new token'} | {len(seen)} | {sum(x for x, _ in seen)} | {np.mean([x for _, x in seen]):.0f} | {formula:.0f} | {(P.places[0].V + P.free[1])**.5:.0f}", flush=True)
    print("\nPart 2. The rule: tokens until 1,792 rounded values are right with chance 1/2 = (2 x 3.55)^2 / information of a token.")
    print("At the printed widths it gives", ", ".join("2^%.1f at %d of %d" % (log2(rule(P, P.column[1] + 85.25)), P.T, P.N) for P in (born(STAMPED, T, N).P for T, N in ((2, 2), (2, 3), (3, 5), (4, 5)))))
    print("T of N | the variance of columns and rounding is divided by | tokens used twice | tokens by the rule | slope | error, and by the rule | the key")
    for T, N, narrow, share in ((3, 5, 1, 1 / 64), (4, 5, 1, 1 / 32), (3, 5, 128, 0), (3, 5, 64, 0), (4, 5, 32, 0), (2, 2, 256, 0)):
        key, S, known, star = setting(T, N)
        need, s2 = rule(key.P, (key.P.column[1] + 85.25) / narrow), pieces(key)[star][key.P.n1:]
        step, top, bottom, used = round(need * (share or 1 / 8) / 8), 0, 0, 0
        while True:  # with no fixed share of the count, the play goes on in steps of an eighth until the key signs
            for a, b in pool.map(batch, [(T, N, narrow, step, used + k) for k in range(8)]):
                top, bottom = top + a, bottom + b
            used += 8 * step
            guess = from_roots(top / bottom).flatten()
            won = (share or used > need / 2) and gives_key(T, N, np.rint(guess).astype(np.int64))
            if won or share or used > 3 * need:
                break
        error = (guess - s2).std()
        print(f"{T} of {N} | {narrow} | {used} | {need:.0f} | {guess @ s2 / (s2 @ s2):.2f} +- {error / (s2 @ s2)**.5:.2f} | {error:.3f}, {(used * information(key.P, (key.P.column[1] + 85.25) / narrow))**-.5:.3f} | {won}", flush=True)
    for test, words in ((True, "control, each token once"), (False, "each token once, with no test")):
        top, bottom, w = (sum(x) for x in zip(*pool.map(once, [(test, seed) for seed in range(16)])))
        w = w / 16
        print(f"{words}, 3 of 5, 320,000 attempts: slope {(top * w.conj()).real.sum() / (bottom * abs(w)**2).sum():.2f} +- {(2 * (bottom * abs(w)**2).sum())**-.5:.2f}", flush=True)
    print("\nPart 3. 2 of 3. The challenges are summed with the weight flag - 1/M. The correlation of this sum with -g:")
    for same, count in ((True, 4000), (True, 16000), (False, 4000)):
        runs = pool.map(bits, [(same, count, seed) for seed in range(4)])
        print(f"{'one core' if same else 'control, a new core each time'}, {4 * count} flags: {np.corrcoef(sum(t for t, _ in runs), -runs[0][1])[0, 1]:.2f}", flush=True)
