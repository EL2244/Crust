# Lemma A1, tested on every input: parts (a) and (b) for n <= 8 and every bound B, parts (c) and (d) at ML-DSA's sizes.
import numpy as np

q = 8380417


def planes(x, n):
    # sign s and magnitude bits m_k, from the n+1 bits of x + 2^n
    w = x + (1 << n)
    s = 1 - (w >> n & 1)
    return s, [(w >> k & 1) ^ s for k in range(n)]


def carry_out(m, c, B):
    # the n product constraints of part (b); returns c_n
    kappa = (1 << len(m)) - 1 - B
    for k, mk in enumerate(m):
        c = 1 - (1 - mk) * (1 - c) if kappa >> k & 1 else mk * c
    return c


def value(m):
    return sum(b << k for k, b in enumerate(m))


cases = 0
for n in range(1, 9):
    x = np.arange(-(2**n), 2**n)
    s, m = planes(x, n)
    assert (s == (x < 0)).all() and (value(m) + s == abs(x)).all()
    for B in range(2**n):
        assert ((carry_out(m, s, B) == 0) == (abs(x) <= B)).all()
        assert ((carry_out(m, 0 * s, B) == 0) == (value(m) <= B)).all()
        cases += len(x)
print('(a), (b): n = 1 to 8,', cases, 'pairs (x, B) agree')

for name, n, beta in (('ML-DSA-44', 17, 78), ('ML-DSA-65', 19, 196), ('ML-DSA-87', 19, 120)):
    z = np.arange(-(2**n), 2**n)
    s, m = planes(z, n)
    ok = carry_out(m, s, 2**n - beta - 1) == 0
    assert (ok == (abs(z) < 2**n - beta)).all()
    print('(c):', name, len(z), 'values of z agree,', ok.sum(), 'pass')


# FIPS 204, Decompose and UseHint, for gamma_2 = (q-1)/32
def use_hint(h, r):
    g = (q - 1) // 32
    r0 = r % (2 * g)
    r0 = np.where(r0 > g, r0 - 2 * g, r0)
    corner = r - r0 == q - 1
    r1 = np.where(corner, 0, (r - r0) // (2 * g))
    r0 = np.where(corner, r0 - 1, r0)
    return np.where(h == 0, r1, np.where(r0 > 0, r1 + 1, r1 - 1) % 16)


inside = hints = 0
for lo in range(-(2**23), 2**23, 2**20):
    v = np.arange(lo, lo + 2**20)
    s, m = planes(v, 23)
    ok = carry_out(m, 0 * s, 2**23 - 2**13) == 0
    h = carry_out(m, s, 2**22 - 2**12)
    assert (ok == ((-q <= v) & (v < q))).all() and (h == (abs(v) > (q - 1) // 2)).all()
    assert ((v + 2**23) % 16 == v % 16).all()
    r = -v * pow(16, -1, q) % q  # the coefficient that v stands for: 16 r = -v modulo q
    assert (use_hint(h, r) == v % 16)[ok].all()
    inside += ok.sum()
    hints += h[ok].sum()
print(
    '(d):',
    2**24,
    'values of v agree,',
    inside,
    'are in range,',
    hints,
    'of them with hint 1; UseHint is v mod 16 on all',
)
