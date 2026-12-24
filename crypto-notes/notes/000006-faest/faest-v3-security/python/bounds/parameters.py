"""The twelve parameter sets (specification, Table 3.2) and the quantities derived from them.

The names follow the paper. The other scripts in this directory import this one.
"""

from mpmath import factorial, log, mp, mpf

mp.prec = 300
TWO = mpf(2)
ETA = TWO**-10  # the slack in the multiplicative advantages


def blocks(bits):
    """The number of AES blocks that hold this many bits."""
    return -(-bits // 128)


def lg(x):
    return float(log(x, 2))


class ParamSet:
    def __init__(self, name, lam, ell, tau, grind, t_open, n_mult):
        self.name, self.lam, self.ell, self.tau = name, lam, ell, tau
        self.grind, self.t_open, self.n_mult = grind, t_open, n_mult
        self.em = em = name.startswith("EM")

        # The tree: block sizes d_i, number of leaves, depth, and length of a stream.
        short, n_long = divmod(lam - grind, tau)
        self.d = [short + 1] * n_long + [short] * (tau - n_long)
        self.L = sum(2**d for d in self.d)
        self.D = (self.L - 1).bit_length()
        self.ell_hat = ell + 10 * max(self.d)

        # AES blocks that expand an inner node, commit to a leaf, and make a stream or u_hi.
        self.b_node = blocks(2 * lam)
        self.b_leaf = blocks(2 * lam if em else 4 * lam)
        self.b_stream = blocks(self.ell_hat)
        self.b_hi = blocks(10 * grind)

        per_leaf = self.b_leaf + self.b_stream
        hidden_inner = t_open + tau - 1
        # Blocks in a whole signature, in one level of the hybrid, and under all hidden keys.
        self.W = (self.L - 1) * self.b_node + self.L * per_leaf
        self.B = tau * (per_leaf if em else max(self.b_leaf, self.b_stream))
        self.B_star = hidden_inner * self.b_node + self.b_hi + tau * per_leaf
        # Hidden keys in a signature, and levels of the hybrid.
        self.nu = hidden_inner + tau * (1 if em else 2)
        self.n_h = self.D + (1 if em else 2)

        # The one-way function: its number of blocks, and |K| / |Y|.
        self.beta = 1 if em or lam == 128 else 2
        self.rho = mpf(3) / 4 * (TWO**-64 if lam == 192 and not em else 1)

        # The least K with (K + 1)! >= 2^(3 lam + 128).
        self.K = 1
        while factorial(self.K + 1) < TWO ** (3 * lam + 128):
            self.K += 1


SETS = [
    ParamSet("128s", 128, 960, 11, 7, 102, 312),
    ParamSet("128f", 128, 960, 17, 8, 108, 312),
    ParamSet("192s", 192, 1728, 16, 12, 162, 504),
    ParamSet("192f", 192, 1728, 24, 8, 163, 504),
    ParamSet("256s", 256, 2208, 22, 6, 225, 696),
    ParamSet("256f", 256, 2208, 33, 8, 229, 704),
    ParamSet("EM-128s", 128, 640, 11, 7, 103, 312),
    ParamSet("EM-128f", 128, 640, 17, 8, 105, 312),
    ParamSet("EM-192s", 192, 1152, 16, 8, 162, 504),
    ParamSet("EM-192f", 192, 1152, 25, 8, 171, 504),
    ParamSet("EM-256s", 256, 1792, 22, 6, 218, 696),
    ParamSet("EM-256f", 256, 1792, 33, 8, 229, 704),
]


def threshold(bound, level, start=0):
    """log2 of the largest t >= 2^start with bound(t) < level, or None if there is none."""
    if bound(TWO**start) >= level:
        return None
    low, high = float(start), 300.0
    for _ in range(24):
        middle = (low + high) / 2
        if bound(TWO**middle) >= level:
            high = middle
        else:
            low = middle
    return low
