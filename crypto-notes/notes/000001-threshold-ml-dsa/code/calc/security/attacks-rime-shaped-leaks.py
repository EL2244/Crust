#!/usr/bin/env python3
"""What leaked parts of a shaped nonce give, and what a 64-bit exponent gives, in shaped Rime at ML-DSA-65's sizes.
Run: python3 attacks-rime-shaped-leaks.py      (it imports code/rime/reference; about seven minutes on four cores)

The leaks lie outside the model. T - 1 parties are corrupt, so at N = T the share u of party 1 is the piece that they lack.
Part 1 reads pairs of nonce and ahead from states that the reference made at Commit and that were never revealed.
Part 2 reads the multiplier a beside released responses, part 3 keeps the exponent in 64 bits, and part 4 reads nonces alone.
Parts 2 and 3 need many attempts. They run Shape and Accept at the 128 pairs of roots of X^256 + 1 in floating point, which
the script first compares with the reference. Ideal there: normal draws for nonce, multiplier and the error of a cell, and uniform challenges.
Part 4 draws normal nonces by line 1 of Shape. It measures how far their widest direction meets the share, and tries no key.
A key counts if it signs a message that nobody approved, for the verifier of the package cryptography."""
from multiprocessing import Pool
from statistics import NormalDist

from scipy.linalg import cho_factor, cho_solve

from _rime_play import *

SUITE, CELL = 143, 8185**2 / 12
TURN = np.exp(1j * np.pi * np.arange(256) / 256)
def at_roots(x): return np.fft.ifft(x * TURN)[..., :128] * 256
def from_roots(v): return (np.fft.fft(np.concatenate([v, v[..., ::-1].conj()], -1)) / 256 / TURN).real


@cache
def setting(T, N):
    """The share of party 1 at the roots. w is the share in units of the nonce's deviations, times the deviation of the multiplier."""
    key, S = born(SUITE, T, N), tuple(range(1, T + 1))
    P = key.P
    x = Record(key=key, S=S, P=P, b2=P.shape[1], lnM=P.shape[2] / 2**30, V=P.places[0].V, shat=core.share(P, key.shares[1].pieces, 1, S))
    x.dev = np.repeat([(32 * x.V)**.5, x.V**.5], [5, 6])[:, None]
    x.u = at_roots(x.shat.reshape(11, 256) / np.repeat([P.L, 4 * P.L], [5, 6])[:, None])
    x.w = x.u / x.dev * x.b2**.5
    x.s = (abs(x.w)**2).sum(0)
    return x


def model(x, y0, a, c):
    """Shape and the exponent of Accept, over Z'. Nonces come over 16 times their deviations and a over 16 times its own, so that all values have variance 1."""
    y = y0 + a[:, None] * x.w
    g = (x.w.conj() * y).sum(1)
    ahead = ((1 - x.s)**2 * (1 + x.s) * abs(g)**2 + 2 * x.s**2 * (a.conj() * g).real - np.log1p(x.s)).sum(1) + x.lnM
    c = c / (16 * x.b2**.5)
    return y, y + c[:, None] * x.w, ahead + (2 * (c.conj() * g).real + abs(c)**2 * x.s).sum(1)


def state(job):
    """One state after Commit, as a leak shows it: its nonces and its values ahead over Z'."""
    T, N, n = job
    x = setting(T, N)
    signer = shaped.ShapedSigner(x.key.shares[1])
    hd = signer.offer(fresh(f"state/{n}/offer", 48))
    signer.commit(hd + fresh(f"state/{n}/salt") + core.set_code(x.S) + hd + fresh(f"state/{n}/handles", 64 * (T - 1)), fresh(f"state/{n}/next", 48))
    return [(y, ahead / (x.P.places[0].Z << shaped.shift(x.P))) for k in range(x.P.K) for y, ahead in [signer.shaped(signer.states[hd], k)]]


def compare(job):
    """The exponent of the reference over Z', that of the model on the same draws, and whether the first is negative as a signed number of 64 bits."""
    T, N, n = job
    x = setting(T, N)
    P, a, label = x.P, x.key.shares[1], fresh(f"compare/{n}", 64)
    y0, mult, c = core.sample(P, a.key, core.NONCE, label, (32 * x.V, 1), (x.V, 1)), shaped.short(a.key, label, x.b2), fips.sample_in_ball(65, label[:48])
    y, ahead = shaped.shape(P, *constants(T, N), y0, mult, shaped.dither(a.key, label, P.L, 2816))
    e = shaped.exponent(P, c, x.shat, y, ahead)
    return e / (P.places[0].Z << shaped.shift(P)), model(x, at_roots(y0.reshape(1, 11, 256)) / (16 * x.dev), at_roots(mult[None]) / (16 * x.b2**.5), at_roots(c[None]))[2][0], (e + 2**63) % 2**64 < 2**63


@cache
def constants(T, N): return shaped.ShapedSigner(setting(T, N).key.shares[1]).constants(setting(T, N).S)


def completes(x, s1): return signs_alone(x.key.g, (s1 + rest(x.key, set(x.S[1:]), x.S)) % q)


def solved(M):
    """The solutions of square systems modulo q, one at each root. The last column of M holds the right sides."""
    n = M.shape[1]
    for col in range(n):
        M[:, col] = M[:, col] * np.array([pow(int(v), -1, q) if v else 0 for v in M[:, col, col]])[:, None] % q
        M = (M - M[:, :, col:col + 1] * M[:, col:col + 1] * (np.arange(n) != col)[:, None]) % q
    return fips.ntt_inverse(M[:, :, n].T).flatten()


# Part 1. Given the nonce y, ahead is the sum over the roots of (1 - s)^2 (1 + s) |<w, y>|^2, a constant and a small rest.

def from_pairs(x, pairs):
    y = (at_roots(np.array([p[0] for p in pairs]).reshape(-1, 11, 256)) / (16 * x.dev)).transpose(2, 0, 1)
    h = np.array([p[1] for p in pairs])
    values, vectors = np.linalg.eigh(np.einsum("i,ria,rib->rab", h - h.mean(), y, y.conj()) / len(h))
    v, damp = vectors[:, :, -1] * (h.std() / 128**.5)**.5, 1.0  # the start: the top direction at each root
    def left(v):
        g = np.einsum("ra,ria->ri", v.conj(), y)
        r = (abs(g)**2).sum(0) - h
        return g, r - r.mean()
    g, r = left(v)
    for _ in range(40):  # Gauss and Newton's steps, with damping
        J = (2 * g.conj()[:, :, None] * y).transpose(1, 0, 2).reshape(len(h), -1)
        J = np.concatenate([J.real, J.imag], 1)
        J -= J.mean(0)
        G, b = J.T @ J, J.T @ r
        while True:
            step = cho_solve(cho_factor(G + damp * np.eye(len(G))), b)
            trial = v - (step[:1408] + 1j * step[1408:]).reshape(128, 11)
            g2, r2 = left(trial)
            if r2 @ r2 < r @ r or damp > 1e6:
                break
            damp *= 10
        done, v, g, r, damp = r2 @ r2 > 0.99 * (r @ r), trial, g2, r2, max(damp / 10, 1e-6)
        if done:
            break
    s = (abs(v)**2).sum(1)
    for _ in range(9):
        s = (abs(v)**2).sum(1) / ((1 - s)**2 * (1 + s))
    u = (v / ((1 - s)**2 * (1 + s))[:, None]**.5).T * x.dev / x.b2**.5
    # Each root leaves a phase open, which the integer products p_l = u_l conj(u_11) of the second part lack. With their ratios
    # the public image reads t = A u_1..5 + (p / p_11) u_11, which are six equations in six unknowns at each root modulo q.
    p = np.rint(from_roots(u[5:] * u[10].conj())).astype(np.int64)
    ratios, t = divide(p.flatten(), p[5]), core.share_image(x.P, x.key.g.images, 1, x.S)
    M = np.concatenate([fips.expand_a(65, x.key.g.rho).transpose(2, 0, 1), fips.ntt(ratios).T[:, :, None], fips.ntt(t).T[:, :, None]], 2)
    return completes(x, solved(M)[:1280]), r.std()


def pairs_play(job):
    pairs, mixed = job
    return from_pairs(setting(5, 5), list(zip([p[0] for p in pairs], np.roll([p[1] for p in pairs], mixed))))


# Parts 2 and 3.

def attempts(job):
    """Sums over the released responses z: z times conj(a), for the own multiplier a and for that of another attempt, and the lean of z along c u."""
    T, N, wrap, test, seed = job
    x, rng, count = setting(T, N), np.random.default_rng([T, N, seed]), 2000
    normal = lambda *shape: (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) / 2**.5
    out = np.zeros((2, 11, 128), complex), np.zeros(4)
    for _ in range(10):
        c = np.zeros((count, 256))
        np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :49], rng.choice([-1, 1], (count, 49)), 1)
        a, c = normal(count, 128), at_roots(c)
        y, z, e = model(x, normal(count, 11, 128), a, c)
        passed = (rng.random(count) < np.exp(-e)) | (e >= wrap) | (not test)
        shift = (z - y)[passed]
        z, a = z[passed], a[passed]
        out[1][:] += passed.sum(), (shift.conj() * z).real.sum(), (abs(shift)**2).sum(), (e >= 2**63 / (x.P.places[0].Z << shaped.shift(x.P))).sum()
        z[:, 5:] += normal(len(z), 6, 128) * (CELL / x.V)**.5  # the second part shows up to its place in a cell
        out[0][:] += np.einsum("ilr,ir->lr", z, a.conj()), np.einsum("ilr,ir->lr", z, np.roll(a, 1, 0).conj())
    return out


def from_multipliers(x, total, count):
    """The mean of z conj(a) is w / (1 + s). Five rounded polynomials of the second part and the image give the first part modulo q."""
    w = total / count
    s = (abs(w)**2).sum(0) - (11 + 6 * CELL / x.V) / count
    guess = from_roots(w[5:] * (1 + s) * x.dev[5:] / x.b2**.5).flatten()
    t = core.share_image(x.P, x.key.g.images, 1, x.S)
    A, b = fips.expand_a(65, x.key.g.rho).transpose(2, 0, 1), fips.ntt((t - np.rint(guess).astype(np.int64)) % q).T
    for out in range(6):
        if completes(x, solved(np.delete(np.concatenate([A, b[:, :, None]], 2), out, 1))):
            return True, guess
    return False, guess


# Part 4.

def spread(job):
    """The sum of y conj(y) over opened nonces, at each root. With shaped_nonces unset a is zero, as in plain Rime, where no share enters a nonce."""
    shaped_nonces, seed = job
    x, rng, total = setting(5, 5), np.random.default_rng([shaped_nonces, seed]), 0
    for _ in range(50):
        y, a = rng.standard_normal((128, 11, 4000), np.float32).view(np.complex64), rng.standard_normal((128, 1, 4000), np.float32).view(np.complex64)
        y = y + shaped_nonces * a * x.w.T[:, :, None].astype(np.complex64)
        total = total + (y @ y.conj().transpose(0, 2, 1)).astype(complex)
    return total


with Pool() as pool:
    for T, N, count in ((5, 5, 40), (2, 2, 40), (4, 5, 1600)):
        seen = pool.map(compare, [(T, N, n) for n in range(count)])
        print(f"{T} of {N}: model and reference differ by at most {max(abs(a - b) for a, b, _ in seen):.0e} in e / Z' on {count} draws, of which {sum(c for *_, c in seen)} turn negative in 64 bits")
    print("A negative e accepts. The exact test passes these draws with chance %.2f in the mean." % np.mean([np.exp(-a) for a, _, c in seen if c]))
    pairs = sum(pool.map(state, [(5, 5, n) for n in range(24)]), [])
    print("\nPart 1. 5 of 5, K = %d. States | pairs | the fitted form meets each ahead within 1e-5 (deviation) | the key" % setting(5, 5).P.K)
    cases = [(24, 0), (18, 0), (16, 0), (24, 1)]
    for (states, mixed), (won, left) in zip(cases, pool.map(pairs_play, [(pairs[:171 * states], mixed) for states, mixed in cases], 1)):
        print(f"{states}{', control, each ahead beside another nonce' if mixed else ''} | {171 * states} | {left < 1e-5} | {won}", flush=True)
    print("\nPart 2. The multiplier a beside each released response. The rule: (V + 8185^2 / 12) / (256 b2) x (2 x 3.46)^2 releases.")
    print("T of N | by the rule | releases until the key | error then | control, a of another attempt: the key, wrong values of 1,536")
    for T, N in ((5, 5), (2, 2)):
        x, total, count, seed = setting(T, N), 0, 0, 0
        need, true = (x.V + CELL) / (256 * x.b2) * (2 * NormalDist().inv_cdf(1 - (1 - 0.5**(1 / 1280)) / 2))**2, x.shat[1280:] // 4
        while True:
            for a, b in pool.map(attempts, [(T, N, np.inf, True, seed + k) for k in range(8)]):
                total, count = total + a, count + b[0]
            seed += 8
            won, guess = count > need / 2 and from_multipliers(x, total[0], count) or (False, None)
            if won or count > 3 * need:
                break
        other = from_multipliers(x, total[1], count)
        print(f"{T} of {N} | {need:,.0f} | {count:,.0f} | {(guess - true).std():.3f} | {other[0]}, {(np.rint(other[1]) != true).sum()}", flush=True)
    rows = [(T, N) for T in range(2, 6) for N in range(T, 6)]
    print("\nPart 3. Attempts among 20,000 with e of 2^63 or more:", ", ".join(f"{b[3]:.0f} at {T} of {N}" for (T, N), (_, b) in zip(rows, pool.map(attempts, [(T, N, np.inf, True, 99) for T, N in rows]))))
    x = setting(4, 5)
    print("4 of 5, where Z' lies just under 2^63. The share of the shift c u that released responses keep, and the rate of release times M, over 320,000 attempts.")
    for words, wrap, test in (("e wraps at 2^63 and accepts", 2**63 / (x.P.places[0].Z << shaped.shift(x.P)), True), ("control, the exact test", np.inf, True), ("no test", np.inf, False)):
        n, top, bottom, _ = sum(b for _, b in pool.map(attempts, [(4, 5, wrap, test, k) for k in range(16)]))
        print(f"{words}: {top / bottom:.2f} +- {(2 * bottom)**-.5:.2f}, {n / 320000 * np.exp(x.lnM):.3f}")
    print("\nPart 4. 5 of 5, opened nonces alone. The squared overlap of the widest direction at a root with the share, mean over the roots. Chance gives 1/11.")
    for shaped_nonces, steps in ((True, (20, 40)), (False, (20,))):
        total, done, x = 0, 0, setting(5, 5)
        for step in steps:
            total, done = total + sum(pool.map(spread, [(shaped_nonces, k) for k in range(done, step)])), step
            top = np.linalg.eigh(total)[1][:, :, -1]
            print(f"{'shaped' if shaped_nonces else 'control, plain'} nonces, {step * 100000:,}: {(abs((top.conj() * x.w.T).sum(1))**2 / x.s).mean():.2f}", flush=True)
