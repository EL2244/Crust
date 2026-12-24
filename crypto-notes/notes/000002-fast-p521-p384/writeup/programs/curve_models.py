#!/usr/bin/env python3
"""Which models P-384 and P-521 have: the polynomial of Frobenius modulo small primes."""
CURVES = {
 "P-384": (2**384 - 2**128 - 2**96 + 2**32 - 1,
  0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973),
 "P-521": (2**521 - 1,
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409)}

def run(name, p, n):
    t = p + 1 - n
    root = lambda s, l: any((r * r - s * r + p) % l == 0 for r in range(l))
    for l in (2, 3):
        print(f"{name}: modulo {l}, T^2 + {-t % l} T + {p % l}, twist T^2 + {t % l} T + {p % l}; roots: {root(t, l)}, {root(-t, l)}")
    print(f"{name}: primes below 60 with a rational subgroup:", [l for l in range(2, 60) if all(l % d for d in range(2, l)) and root(t, l)])

for name, c in CURVES.items(): run(name, *c)
