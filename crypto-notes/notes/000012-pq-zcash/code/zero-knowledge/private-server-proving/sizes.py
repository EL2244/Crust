"""Shared by fold_norms.py and costs.py: the field of the inner proof and the shape of its matrix."""
LAM, F_LOW = 135, (11, 0)          # f = T^135 + T^11 + 1
COPIES, LANES, COLS = 512, 8, 4096  # a column is a pair (copy, lane)
LINKS, ANDS = 500, 336 * 31         # 336 additions of 32 bits in a compression
CELLS = ANDS + 256 + 256 + 1        # products, outputs, fresh input and the constant 1
ROUNDS = 9 + 14                     # variables for the copy and for the constraint
OWN, OUT = -(-(CELLS - 256) // LANES), 256 // LANES
ROWS = OWN + OUT + ROUNDS
SIGMA = 2 ** 5.9                    # deviation of an honest phase


def remainders():
    """phi[c][n]: coefficient n of T^c rem f over the integers, c <= 2 LAM - 2."""
    cur, out = [1] + [0] * (LAM - 1), []
    for _ in range(2 * LAM - 1):
        out.append(cur)
        top, cur = cur[-1], [0] + cur[:-1]
        cur = [x - top * (n in F_LOW) for n, x in enumerate(cur)]
    return out


def irreducible():
    """Rabin's test for f modulo 2."""
    f = 1 << LAM | sum(1 << e for e in F_LOW)

    def mod(a, m):
        while a.bit_length() >= m.bit_length():
            a ^= m << a.bit_length() - m.bit_length()
        return a

    def power(k):  # T^(2^k) mod f
        x = 2
        for _ in range(k):
            x = mod(sum(1 << 2 * i for i in range(LAM) if x >> i & 1), f)
        return x

    def gcd(a, b):
        while b:
            a, b = b, mod(a, b)
        return a
    return power(LAM) == 2 and all(gcd(f, power(LAM // r) ^ 2) == 1 for r in (3, 5))


def weights():
    phi = remainders()
    mult = [min(c, 2 * LAM - 2 - c) + 1 for c in range(2 * LAM - 1)]  # pairs (a, b) with a + b = c
    return (max(sum(m * abs(r[n]) for m, r in zip(mult, phi)) for n in range(LAM)),
            max(sum(m * r[n] ** 2 for m, r in zip(mult, phi)) for n in range(LAM)))
