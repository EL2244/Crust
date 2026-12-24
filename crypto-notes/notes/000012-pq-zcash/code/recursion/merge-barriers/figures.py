# The worked values of the five barriers.
from math import ceil, e, exp, log, log2

# Section 1: bits per round, and the small terms of the cited theorem
lam, c, v = 100, 2**24, 4
print(
    'Theorem 1(b): bits per round', round(lam - log2(c) - log2(v) - 4), '; constants', round(log2(e) + 2.2 + 1 / 3, 3)
)
print('error term at lambda 128, sigma 256, b 32 and error 2^-11:', round((128 + 256 + 32) * 2.0**-11, 3))

# Section 2: hidden chains
n, D = 2**20, 8
c = D * log(n)
R = 0.5 / ((c / n) ** D + D * exp(-c))
print('Theorem 2: entries 2^%d, runs for probability 1/2 2^%.1f' % (log2(n * D), log2(R)))
print('queries to the PRF at R = 2^104: 2^%d' % log2(2 * 2**104 * n * D))


# Section 5
def bits(Q, tau, t, c, J, eps=0.0):
    assert c <= Q / tau / (J * t) and (J + Q / tau + 1) * tau <= 2 * Q
    return (1 - eps - t * exp(-c)) * log2(Q / (c * tau * J * t)) - 1


Q, p = 2.0**100, 2**5
tau, t, c, J = 2.0**30, 2**10, 2**4, 2**15
print('Theorem 5(b): cJt 2^%d, t e^-c 2^%.1f' % (log2(c * J * t), log2(t * exp(-c))), end=', ')
print('bits per session', round(bits(Q, tau, t, c, J), 2))
L = log2(Q / (c * tau * J * t))
print('less than one bit lost needs eps < 1/%d, so p <' % L, ceil((J + 1) / L))
print('observer: blocks 2^%d, points 2^%d' % (round(log2(J + Q / tau + 1)), round(log2((J + Q / tau + 1) * t))))
print('abort: 2^%d at h = 128, reaches 1 at h = %d' % (log2(2 * Q * p) - 128, log2(2 * Q * p)))
for lm, lt in ((20, 40), (30, 50)):
    print('m = t = 2^%d, tau = 2^%d: bits per session' % (lm, lt), round(bits(Q, 2.0**lt, 2**lm, 2**5, J), 2))
m = 2**10
for lj in (15, 40):
    assert (m * 2**lj + 1) * tau <= 2 * Q
    print('Theorem 5(c): mp/(J+1) at m = 2^10, J = 2^%d: 2^%.2f' % (lj, log2(m * p / (2**lj + 1))))
J, J1 = 2**10, 2**25
print(
    "Theorem 5(a): p/(J+1) 2^%.2f, Jt/(J'+1) 2^%.2f, runs 2^%.2f"
    % (log2(p / (J + 1)), log2(J * t / (J1 + 1)), log2(J + J1))
)
