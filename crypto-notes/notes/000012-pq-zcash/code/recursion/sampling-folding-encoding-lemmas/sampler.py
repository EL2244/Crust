# Lemma A2: the constraints for SampleInBall against the algorithm, and the chance that it reads past one block.
# The functions take the length n of c and the number B of index bytes as parameters (256 and 128 in the standard),
# so that a small version can be run on every stream and every vector of marks.
import hashlib, random
from fractions import Fraction
from itertools import product
from math import log2


def sample_in_ball(sign, b, tau, n):
    # FIPS 204, Algorithm 29, on a finite stream. Returns c and the skipped positions, or None if the stream runs out.
    c = [0] * n
    p = 0
    rej = [0] * len(b)
    for t in range(tau):
        i = n - tau + t
        while p < len(b) and b[p] > i:
            rej[p] = 1
            p += 1
        if p == len(b):
            return None
        c[i] = c[b[p]]
        c[b[p]] = -1 if sign[t] else 1
        p += 1
    return c, rej


def counts(rej):
    # item 1: the planes pi_k, as integers with bit p for position p
    B = len(rej)
    M = rej
    pi = []
    for k in range(B.bit_length() - 1):
        pk = []
        a = 0
        for x in M:
            pk.append(a)
            a ^= x
        pi.append(pk)
        M = [x & y for x, y in zip(M, pk)]
    return pi


def test(b, rej, pi, tau, n):
    # item 2
    delta = [sum(pk[p] << k for k, pk in enumerate(pi)) for p in range(len(b))]
    return all(rej[p] == (b[p] + delta[p] > n - tau + p) for p in range(len(b))) and len(b) - sum(rej) >= tau


def rest(sign, b, rej, pi, tau, n):
    # items 3 and 4
    B = len(b)
    w = n.bit_length() - 1
    J = [0] * B
    for bit in range(w):
        y = [(b[p] >> bit & 1) & (1 - rej[p]) for p in range(B)]
        for k, pk in enumerate(pi):
            u = [x & z for x, z in zip(y, pk)] + [0] * B
            y = [y[p] ^ u[p] ^ u[p + 2**k] for p in range(B)]
        J = [J[p] | y[p] << bit for p in range(B)]
    N = [0] * n
    S = [0] * n
    h = w // 2
    for t in range(tau):
        i = n - tau + t
        O = [int(J[t] >> h == a >> h) & int(J[t] % 2**h == a % 2**h) for a in range(n)]
        P = [o & (1 - x) for o, x in zip(O, N)]
        R = [o & (x ^ sign[t]) for o, x in zip(O, S)]
        N = [x ^ y for x, y in zip(N, P)]
        N[i] ^= 1 ^ sum(P) % 2
        S = [x ^ y for x, y in zip(S, R)]
        S[i] ^= sign[t] ^ sum(R) % 2
    return N, S


def agrees(c, N, S):
    return all(x == a - 2 * s and x + 1 == (1 - a) + 2 * (a ^ s) for x, a, s in zip(c, N, S))


def exhaustive(n, B, tau):
    marks = [(list(r), counts(list(r))) for r in product((0, 1), repeat=B)]
    stops = total = 0
    for b in product(range(n), repeat=B):
        sol = [(r, pi) for r, pi in marks if test(b, r, pi, tau, n)]
        for sign in product((0, 1), repeat=tau):
            ref = sample_in_ball(sign, b, tau, n)
            assert len(sol) == (ref is not None)
            if ref:
                assert sol[0][0] == ref[1] and agrees(ref[0], *rest(sign, b, *sol[0], tau, n))
        total += 1
        stops += len(sol)
    print('n', n, 'bytes', B, 'tau', tau, ':', total, 'streams,', stops, 'with one solution, the rest with none')


for n, B, tau in (
    (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4), (8, 4, 2), (8, 4, 3), (8, 4, 4), (2, 8, 1), (2, 8, 2), (4, 8, 4),
):
    exhaustive(n, B, tau)


def full(sign, b, tau, rng):
    # the marks of the algorithm pass and give c; one flipped mark fails
    ref = sample_in_ball(sign, b, tau, 256)
    if ref is None:
        rej = []
        # the only marks that meet the comparisons
        for p in range(128):
            rej.append(int(b[p] + sum(rej) > 256 - tau + p))
        assert not test(b, rej, counts(rej), tau, 256)
        return 0
    c, rej = ref
    pi = counts(rej)
    assert test(b, rej, pi, tau, 256) and agrees(c, *rest(sign, b, rej, pi, tau, 256))
    bad = rej[:]
    bad[rng.randrange(128)] ^= 1
    assert not test(b, bad, counts(bad), tau, 256)
    return 1


rng = random.Random(1)
for tau in (39, 49, 60):
    a = z = 0
    for i in range(300):
        s = hashlib.shake_256(bytes([tau]) + i.to_bytes(4, 'little')).digest(136)
        a += full([s[t // 8] >> t % 8 & 1 for t in range(64)], list(s[8:]), tau, rng)
        lo = rng.randrange(150, 250)  # streams of large bytes, with many skips
        z += full([rng.randrange(2) for _ in range(64)], [rng.randrange(lo, 256) for _ in range(128)], tau, rng)
    print(
        'tau',
        tau,
        ': 300 SHAKE256 streams,',
        a,
        'stop in the block; 300 streams of large bytes,',
        z,
        'stop in the block',
    )

for tau in (39, 49, 60):
    st = [Fraction(1)] + [Fraction(0)] * tau  # st[t]: t bytes taken so far
    for _ in range(128):
        take = [st[t] * Fraction(257 - tau + t, 256) for t in range(tau)]
        st = [st[t] - (take[t] if t < tau else 0) + (take[t - 1] if t else 0) for t in range(tau + 1)]
    print('tau', tau, ': log2 Pr[reads past the first block] = %.2f' % log2(1 - st[tau]))
