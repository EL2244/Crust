# Irreducibility over GF(2) of the field polynomials of fold-lookup and field_bench.cpp.
def mm(a, b, f, n):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= f
    return r


def gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


for n, p, qs in ((128, 0x87, (2,)), (192, 0x87, (2, 3))):
    f = 1 << n | p
    x = 2
    h = {}
    for i in range(1, n + 1):
        x = mm(x, x, f, n)
        h[i] = x
    print(n, "irreducible", h[n] == 2 and all(gcd(f, h[n // q] ^ 2) == 1 for q in qs))
