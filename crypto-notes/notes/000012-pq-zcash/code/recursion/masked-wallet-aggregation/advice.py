"""The parameter test of Lemma 3, in integers, at all 70 levels. It finds the least advice L and u that pass."""

from math import comb

from shape import SLOTS, levels

q = 2**128


def least(test, hi):
    """The least integer in [0, hi] at which a monotone test holds."""
    lo = -1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if test(mid) else (mid, hi)
    return hi


def points(A, N, t, g_points, extra):
    """epsilon_2 + extra / q <= 2^(g' - 132), with both sides multiplied out."""
    num, den = ((A - 1) * (2**64 + N)) ** t, (N * 2**64) ** t
    return (num * q + extra * den) * 2**132 <= 2**g_points * den * q


def sampled(v, first):
    R, N, k, nu, a, j, D = (v[x] for x in 'R N k nu a j D'.split())
    tau = v['samples'] - 3 * first
    L = least(lambda L: N * a + L * N * (k - 1) < (L + 1) * a * a, q)
    left = L**3 * (R + nu - 1) ** tau
    u = least(lambda u: left <= u**R * D**3, q)
    spare = 2 ** v['g'] - (D + 1 + u + R + 2 * first)  # test 4 is N <= spare (j + 1)
    ok = (
        tau == R + 3
        and 2 <= k < N
        and k <= 2**nu
        and D >= 1
        and k + (R + 1) * j <= a <= N
        and a * a > N * (k - 1)
        and left <= q - 1
        and N <= spare * (j + 1)
        and points(a + (R - 1) * j, N, v['t'], v['g_points'], 1)
    )
    return ok, 'L %d u %d, test 4 has %d to spare' % (L, u, spare - -(-N // (j + 1)))


def last(v):
    R, N, k, r0, A = (v[x] for x in 'R N k r0 a'.split())
    seeds = 2 ** (R * (r0 + 1)) * comb(N, k + 2 * r0 + 1) * q <= 2 ** v['g'] * q ** (r0 + 1) * comb(A - r0 - 1, k + r0)
    return k + 3 * r0 < A <= N and seeds and points(A, N, v['t'], v['g_points'], 0), 'last'


passed = total = 0
for n in SLOTS:
    for l, v in enumerate(levels(n)):
        ok, text = last(v) if v['last'] else sampled(v, l == 0)
        passed, total = passed + ok, total + 1
        print('slots %d level %d: %s, %s' % (n, l, text, 'passes' if ok else 'FAILS'))
print('%d of %d levels pass' % (passed, total))
