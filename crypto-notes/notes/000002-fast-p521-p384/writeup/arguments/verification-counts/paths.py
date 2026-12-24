#!/usr/bin/env python3
"""Field multiplications that the calls of the C implementation execute in its portable backend, on ordinary inputs and on inputs chosen to be slow."""
import random
from counted import *


def meeting(c, rnd):
    """k1, k2 and d with k1 = k2 d, for which the lowest column of G is the lowest column of A = [d]G."""
    n, columns, g, places = c.n, (c.bits + 5) // 6, 6 if c.bits == 384 else 8, 8 * c.size
    while True:
        k1 = rnd.randrange(1, n)
        a = sum(s << g * v for v, s in enumerate(signs(k1, n, places)[::g]))
        want = [rnd.choice((1, -1)) for _ in range(6)]
        k2 = sum(s << columns * v for v, s in enumerate(want)) * k1 * pow(a, -1, n) % n
        if signs(k2, n, 6 * columns, 2 << columns)[::columns] == want: return k1, k2, k1 * pow(k2, -1, n) % n


print("Multiplications, squarings included, and inversions modulo p; arithmetic modulo n is left out. A doubling counts 8.")
for c in CURVES.values():
    x, rnd, n = Code(c), random.Random(9), c.n
    scalar = lambda: rnd.randrange(1, n)
    digest = lambda e: c.i2b(e << 8 * c.size - c.bits)

    def signed(d, parity):
        k, e = scalar(), scalar()
        if x.point(k)[-1] & 1 != parity: k = n - k
        r = c.multiple(k)[0] % n
        return d, e, r, (e + r * d) * pow(k, -1, n) % n
    d, k = scalar(), scalar()
    r = c.multiple(k)[0] % n
    even, odd, vanishing = signed(d, 0), signed(d, 1), (d, -r * d % n, r, scalar())
    k1, k2, other = meeting(c, rnd)
    while not c.multiple(2 * k1)[1] & 1: k1, k2, other = meeting(c, rnd)
    r = c.multiple(2 * k1)[0] % n
    equal = other, k1 * r * pow(k2, -1, n) % n, r, r * pow(k2, -1, n) % n
    seen = {}

    def line(what, base, result, status, per=1):
        assert result[0] == status, what
        seen[what] = result[1] / per
        print(f"{c.name} {what}: {result[1] / per:.0f}, {result[2] / per:.2g}; {seen[what] / seen[base]:.2f} of {base}; {seen[what] / seen['verify']:.2f} of verify")

    def ecdsa(name, first, sig): return x.call(name, *first, digest(sig[1]), c.size, c.i2b(sig[2]) + c.i2b(sig[3]))
    line("verify", "verify", ecdsa("verify", [x.point(d)], even), 0)
    line("verify, vanishing sum", "verify", ecdsa("verify", [x.point(d)], vanishing), 1)
    result = ecdsa("verify", [x.point(other)], equal)
    assert result[4] == 2
    line("verify, a collision and equal multiples", "verify", result, 0)
    line("prepare_key", "verify", x.call("prepare_key", x.key, x.point(d)), 0)
    line("verify_prepared", "verify", ecdsa("verify_prepared", [x.key], even), 0)
    line("verify_prepared, vanishing sum", "verify_prepared", ecdsa("verify_prepared", [x.key], vanishing), 1)
    most = seen["verify_prepared"] + seen["verify, a collision and equal multiples"]
    print(f"{c.name} verify_prepared, all its paths added up: {most:.0f}; {most / seen['verify']:.2f} of verify")
    for count in (2, 3, 6):
        stored, others = (b"".join(x.point(a << 6 // count * j * ((c.bits + 5) // 6)) for j in range(count)) for a in (d, other))
        line(f"verify_multiples {count}", "verify", ecdsa("verify_multiples", [stored, count], even), 0)
        line(f"verify_multiples {count}, vanishing sum", f"verify_multiples {count}", ecdsa("verify_multiples", [stored, count], vanishing), 1)
        line(f"verify_multiples {count}, a collision and equal multiples", f"verify_multiples {count}", ecdsa("verify_multiples", [others, count], equal), 0)
    line("one root", "verify", x.call("decompress", x.room, c.compress(c.G), 1), 0)
    line("verify_even", "verify", ecdsa("verify_even", [x.point(d)], even), 0)
    line("verify_even, odd y", "verify_even", ecdsa("verify_even", [x.point(d)], odd), 0)
    line("verify_even, vanishing sum", "verify_even", ecdsa("verify_even", [x.point(d)], vanishing), 1)
    line("verify_even, odd y, a collision and equal multiples", "verify_even", ecdsa("verify_even", [x.point(other)], equal), 0)
    line("check_claim", "verify", x.call("check_claim", x.claim(d, k, scalar())), 0)
    line("check_claim, R = A", "check_claim", x.call("check_claim", x.claim(d, d, scalar())), 0)
    line("check_claim, R = A and s = -h a, false", "check_claim", x.call("check_claim", x.claim(d, d, k, -k * d % n)), 1)
    for what, slow in (("", 0), (", one claim twice", 0), (", one claim twice and R = A in all", 1)):
        claims = [x.claim(a, a if slow else scalar(), scalar()) for a in [scalar() for _ in range(64)]]
        if what: claims[2] = claims[1]
        line("a claim in check_claims of 64" + what, "a claim in check_claims of 64", x.batch(claims, rnd), 0, 64)
