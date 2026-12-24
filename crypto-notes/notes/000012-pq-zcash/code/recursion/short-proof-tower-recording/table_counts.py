# Gates per step s, overflow bound rho and qubits of the recording table at given parameters (mu, l0, theta, theta', A,
# K, B)
from math import ceil, log2, factorial


def sh(l, mu, l0, th, t1, A, K):
    w = A * (mu + t1) + K
    return 2 * (
        ceil((l - l0) / 64) * (128 + 3 * l0)
        + ceil(l0 / 64) * (128 + 3 * w)
        + A * (5 * mu + 2 * t1 + 3 * th)
        + 3 * l0
        + 2 * w
        + 2 * mu
        + 2 * th
    )


def mem(l, mu, l0, th, t1, A, K, B, W):
    return (
        (ceil((l - l0) / 64) * l0 + ceil(l0 / 64) * (A * (mu + t1) + K)) * 2.0**64
        + A * (mu + th) * 2.0 ** (mu + t1)
        + B * W * 2.0 ** (mu + th)
    )


def S(l, lp, par, idx=()):
    mu, l0, th, t1, A, K, B = par
    W = l + lp + K + 2
    s = sh(l, *par[:6]) + B * (4 * W + 16 * K + 20) + 2 ** (th + 2) + 3 * W + 2 * (mu + th + l) + 16 * K + 17 * lp + 64
    m = mem(l, *par, W)
    for l1, l2 in idx:
        W1 = l2 + K + 1
        s += 2 * (sh(l1, *par[:6]) + B * (3 * W1 + 14 * K + 20) + 2 * (mu + th + W1 + l1 + lp) + 4 * K)
        m += mem(l1, *par, W1)
    rho = 2 * (2.0 ** (mu - l0) + 2.0 ** (-t1 * A)) + 2.0 ** (-th * B) / factorial(B) + 2.0 ** (-th - K)
    return 'lg s %.4f lg rho %.2f lg qubits %.1f' % (log2(s), log2(rho), log2(m))


# Each row: name, (input bits, value bits, parameters, further indexes as (lambda_1, lambda_2)).
# The history proof's two rows have the same rho, since l0 rises with mu.
ROWS = (
    ('G: outputs', (1024, 512, (66, 216, 10, 19, 8, 138, 12))),
    ('G: states', (1024, 1024, (66, 216, 10, 19, 8, 138, 12))),
    ('G: outputs, with walks', (1024, 512, (66, 216, 10, 19, 8, 138, 12), ((320, 1024),))),
    ('G: states, with walks', (1024, 1024, (66, 216, 10, 19, 8, 138, 12), ((320, 1024),))),
    ('batch', (774, 512, (67, 218, 10, 19, 8, 139, 12))),
    ('batch with inverses', (774, 512, (67, 218, 12, 19, 8, 137, 11), ((1024, 262),))),
    ('wallet proof', (1336, 1344, (68, 219, 12, 19, 8, 137, 11))),
    ('wallet proof with inverses', (1336, 1600, (68, 219, 13, 19, 8, 136, 10), ((1600, 1336),))),
    ('history proof with inverses', (816, 512, (69, 244, 12, 18, 10, 161, 12), ((1024, 304),))),
    ('graded: wallet proof', (1336, 1344, (68, 225, 12, 20, 8, 143, 11))),
    ('graded: wallet proof with inverses', (1336, 1600, (68, 225, 12, 18, 9, 143, 11), ((1600, 1336),))),
    ('graded: history proof with inverses', (816, 512, (72, 247, 12, 18, 10, 161, 12), ((1024, 304),))),
    ('uncapped checks: wallet proof with inverses', (1336, 1600, (74, 249, 12, 18, 10, 161, 12), ((1600, 1336),))),
    ('the same rho for 2^66 steps', (1336, 1600, (66, 241, 12, 18, 10, 161, 12), ((1600, 1336),))),
)
if __name__ == "__main__":
    for nm, a in ROWS:
        print(nm, a[2], S(*a))
