"""The twelve parameter sets of FAEST v3, and a check of computed rows against the paper."""
import re
from fractions import Fraction
from math import comb
from pathlib import Path

POTLUCK = Path(__file__).resolve().parent.parent


def blocks(bits):
    """The number of AES blocks that hold this many bits."""
    return (bits + 127) // 128


def sponge_collisions(calls, output, capacity):
    """The generic value for collisions of a sponge: a birthday search on the output, and one on the inner state."""
    return Fraction(calls**2, 2 ** (output + 1)) + Fraction(calls**2, 2 ** (capacity + 1))


def committee_streams(n, honest, seeded):
    """The streams of an instance with n members that only the honest ones hold (app:mpc-shamir)."""
    return honest + 2 * honest * (honest - 1) + (comb(honest, n - (n - 1) // 2) if seeded else 0)


def lean_blocks():
    """The blocks of a stream that Lean's listings for larger committees may read in a batch of one, from streamBits."""
    menus = (POTLUCK.parent / "lean/Shamir/Spec/Menus.lean").read_text()
    f, s = re.search(r"def unit .* then 2 \^ (\d+) else 2 \^ (\d+)", menus).groups()
    factor = re.search(r"def streamBits .* then (\d+) \* unit s \* \(job.sessions \+ 1\) else 0", menus).group(1)
    return {sets: blocks(int(factor) * 2 ** int(unit) * 2) for sets, unit in (("f", f), ("s", s))}


class ParameterSet:
    """One parameter set, in the notation of app:scheme in the paper."""

    def __init__(self, name, lam, ell, tau, w_grind, t_open, n_mult, constraints):
        self.name, self.lam, self.ell, self.tau = name, lam, ell, tau
        self.w_grind, self.t_open, self.n_mult, self.constraints = w_grind, t_open, n_mult, constraints
        self.even_mansour = name.startswith("EM")
        self.n_delta = lam - w_grind
        self.depths = [self.n_delta // tau + (i < self.n_delta % tau) for i in range(tau)]
        self.leaves = sum(2**d for d in self.depths)
        self.stream_bits = ell + 10 * self.depths[0]
        # A bound on the number of hidden keys in one tree.
        self.nu = t_open + 3 * tau
        # Cipher calls to expand the tree, commit to its leaves and make their strings.
        per_leaf = blocks((2 if self.even_mansour else 4) * lam) + blocks(self.stream_bits)
        self.tree_calls = (self.leaves - 1) * blocks(2 * lam) + self.leaves * per_leaf


# From Table 3.2, Section 7 and Appendix B of the specification, version 3.0.
SETS = [
    ParameterSet("128s", 128, 960, 11, 7, 102, 312, 1121),
    ParameterSet("128f", 128, 960, 17, 8, 108, 312, 1121),
    ParameterSet("192s", 192, 1728, 16, 12, 162, 504, 1985),
    ParameterSet("192f", 192, 1728, 24, 8, 163, 504, 1985),
    ParameterSet("256s", 256, 2208, 22, 6, 225, 696, 2537),
    ParameterSet("256f", 256, 2208, 33, 8, 229, 704, 2537),
    ParameterSet("EM-128s", 128, 640, 11, 7, 103, 312, 721),
    ParameterSet("EM-128f", 128, 640, 17, 8, 105, 312, 721),
    ParameterSet("EM-192s", 192, 1152, 16, 8, 162, 504, 1297),
    ParameterSet("EM-192f", 192, 1152, 25, 8, 171, 504, 1297),
    ParameterSet("EM-256s", 256, 1792, 22, 6, 218, 696, 2017),
    ParameterSet("EM-256f", 256, 1792, 33, 8, 229, 704, 2017),
]
LEVELS = (128, 192, 256)
# The tables have columns for 2^20, 2^32 and 2^64 signatures and presignatures.
LOG_SESSIONS = (20, 32, 64)


def marked_keys(s):
    """The number of marked keys of app:pred, and of the blocks that they encrypt."""
    nodes = set()
    for node in range(s.leaves - 1, s.leaves - 1 + 2 * s.tau):
        while node >= 0:
            nodes.add(node)
            node = (node - 1) // 2
    per_leaf = blocks((2 if s.even_mansour else 4) * s.lam) + blocks(s.stream_bits)
    encrypted = (len(nodes) - 2 * s.tau) * blocks(2 * s.lam) + blocks(10 * s.w_grind) + 2 * s.tau * per_leaf
    return len(nodes) + (0 if s.even_mansour else 2 * s.tau), encrypted


def check_row(tex_file, tex_label, title, cells):
    """Prints a computed row, and stops unless the paper's table has the same one."""
    print(f"  {title:<52}" + "".join(f"{c:>7}" for c in cells))
    row = "&".join([tex_label, *cells]) + "\\\\"
    lines = (POTLUCK / "tex" / tex_file).read_text(encoding="utf-8").splitlines()
    if row.replace(" ", "") not in (line.replace(" ", "") for line in lines):
        raise SystemExit(f"This row differs from the one in tex/{tex_file}.")
