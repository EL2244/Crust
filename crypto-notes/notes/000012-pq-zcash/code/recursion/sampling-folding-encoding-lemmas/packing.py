# Lemma B5(b): the products, the four linear forms and all 1,024 cases. Bytes are elements of F_2[x]/(x^8+x^4+x^3+x+1).
from itertools import product


def mul(a, b):
    r = 0
    for i in range(8):
        if b >> i & 1:
            r ^= a
        a = a << 1 ^ (0x11B if a & 0x80 else 0)
    return r


def trace(y):
    r = 0
    for _ in range(8):
        r ^= y
        y = mul(y, y)
    return r


nu = (2, 16, 77, 94)
theta = (147, 138, 218, 126)
phi = lambda a: __import__('functools').reduce(lambda s, i: s ^ a[i] * nu[i], range(4), 0)
assert phi((1, 1, 1, 1)) == 1
print('kernel of the trace:', sum(trace(y) == 0 for y in range(256)), 'elements')
pairs = [(j, j) for j in range(4)] + [(j, k) for j in range(4) for k in range(j + 1, 4)]
print('products', ' '.join('%d%d:%02x' % (j, k, mul(nu[j], nu[k])) for j, k in pairs))
for i in range(4):
    mask = sum(trace(mul(theta[i], 1 << b)) << b for b in range(8))
    print(
        'theta %02x' % theta[i],
        'mask %02x' % mask,
        'parities',
        [bin(mask & mul(nu[j], nu[k])).count('1') % 2 for j, k in pairs],
    )
n = 0
for a in product((0, 1), repeat=4):
    for b in product((0, 1), repeat=4):
        for i in range(4):
            assert trace(mul(theta[i], mul(phi(a), phi(b)))) == a[i] * b[i]
            n += 1
print(n, 'cases hold')
