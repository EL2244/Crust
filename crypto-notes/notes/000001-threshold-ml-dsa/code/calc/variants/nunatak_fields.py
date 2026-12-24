"""The moduli of the binary fields of Nunatak's check, for section 2.6 of proofs/nunatak.md.

Run: python3 nunatak_fields.py

Rabin's test: f of degree n over GF(2) is irreducible exactly if x^(2^n) = x modulo f and x^(2^(n/p)) - x is prime to f for
each prime p that divides n. A polynomial is an integer, with the coefficient of x^i in bit i.
"""
import sys


def poly(*powers):
    return sum(1 << i for i in powers)


def times(a, b):
    return 0 if b == 0 else (a if b & 1 else 0) ^ times(a << 1, b >> 1)


def rest(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length() - f.bit_length())
    return a


def gcd(a, b):
    return gcd(b, rest(a, b)) if b else a


def irreducible(f):
    n, power = f.bit_length() - 1, [2]
    for _ in range(n):
        power.append(rest(times(power[-1], power[-1]), f))
    primes = [p for p in range(2, n + 1) if n % p == 0 and all(p % d for d in range(2, p))]
    return power[n] == rest(2, f) and all(gcd(f, power[n // p] ^ 2) == 1 for p in primes)


cases = [("x^192 + x^7 + x^2 + x + 1", poly(192, 7, 2, 1, 0), True), ("x^256 + x^10 + x^5 + x^2 + 1", poly(256, 10, 5, 2, 0), True)]
cases.append(("control, x^192 + x^6 + x^2 + 1, a square", poly(192, 6, 2, 0), False))
half = [f for f in range(1 << 96, (1 << 96) + 4096) if irreducible(f)][:2]  # both factors have a degree that divides 192
cases.append(("control, a product of two irreducible factors of degree 96", times(*half), False))
held = [irreducible(f) == want for _, f, want in cases]
for name, f, _ in cases:
    print(f"{name}: irreducible {irreducible(f)}")
found = sum(irreducible(f) for f in range(1 << 12, 1 << 13))
held.append(found == (2**12 - 2**6 - 2**4 + 2**2) // 12)
print(f"the test passes {found} polynomials of degree 12, and Gauss's formula counts {(2**12 - 2**6 - 2**4 + 2**2) // 12}")
print("checks hold" if all(held) else "FAIL")
sys.exit(0 if all(held) else 1)
