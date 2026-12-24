"""The ledger's bound with long digests (K_i = 1): log2 of the time at which it reaches a given success."""
import sys
from math import floor, log2

sys.dont_write_bytecode = True
from short_block import worst


def cell_last(t):
    """Bits of the cell proof's last error, at t positions (Appendix E)."""
    return sum(17 - node.bit_length() for node in range(t, 2 * t)) - t * log2(860 / t)


def key_last(t, a_star):
    return t * log2(256 * t / (a_star - 1))


# For each set, the cell proof and the key proof:
# (columns, bits of the four round errors, grinding bits, digest bytes).
SETS = {
    100: ((65536, (143.6, 117.2, 115.3, cell_last(14)), (16, 16, 16, 20), (47, 47, 47, 46)),
          (5888, (122.7, 119.6, 117.43, key_last(23, 306)), (0, 0, 0, 8), (51, 51, 51, 49))),
    112: ((65536, (143.6, 117.2, 115.3, cell_last(16)), (16, 16, 16, 20), (53, 53, 53, 52)),
          (6400, (145.4, 119.5, 117.37, key_last(25, 307)), (6, 6, 9, 10), (55, 55, 55, 54))),
    120: ((65536, (143.6, 117.2, 115.3, cell_last(17)), (16, 16, 16, 20), (57, 57, 57, 56)),
          (6656, (134.0, 119.5, 117.37, key_last(26, 307)), (6, 6, 8, 10), (59, 59, 59, 58))),
    124: ((65536, (143.6, 117.2, 115.3, cell_last(18)), (19, 17, 17, 21), (59, 59, 59, 59)),
          (6912, (123.0, 119.5, 117.37, key_last(27, 307)), (13, 13, 13, 13), (60, 60, 60, 60))),
}
LOOPS = ((0.1, 812), (0.16, 240))  # delta_0 and M of Lemma 2
ETA = 0.03


def work(size):
    """Work for a collision on this many bytes of h: half the birthday level."""
    return 2.0 ** (min(4 * size, 255.5) - 1)


def kappa_long(T, name):
    return T * 2.0 ** -128 + 4 * T * T * 2.0 ** -256


def kappa_short(T, name):
    """Theorem S of notes/short-proofs/short-block-proof.md, with Q = T and T_1 = 2T."""
    p, W = worst(name), work(64)
    challenges = T * (p["eps"] + p["tags"]) + T * T * p["junk"]
    inner = min(challenges / (1 - th) + 32 * p["S"] * T * T / (th * th * W)
                + 8 * T * (1 + T * (2.0 ** -p["b"] + 2.0 ** (1 - p["b_h"]))) / (th * W)
                for th in (.001, .003, .01, .03, .06, .1, .15, .2, .3, .4, .5, .6))
    return T * p["outer"] + T * T * (4 * 2.0 ** -256 + 1.5 * 2.0 ** -p["node"]) + inner


def bound(T, name, kappa, undo):
    run = 2 * T if kappa is kappa_short else T  # the main run and its reader
    # Oracle names and the order of queries; seeds, salts and nonces of 256 bits; 32-byte values.
    beta = 2.25 * T * T * 2.0 ** -256 + T * run * 2.0 ** -256 + run / work(32)
    luck = rewinding = 0
    for (columns, errors, grinding, digests), (delta, M) in zip(SETS[name], LOOPS):
        beta += run / work(digests[0]) + run / work(digests[3])
        c = ((columns + 1) / delta, 0, 0, 1 / delta + (M + 1) / (1 - ETA) ** 2)
        for i in range(4):
            luck = max(luck, 2.0 ** -(errors[i] + grinding[i]))
            rewinding = max(rewinding, 2.0 ** -grinding[i] * (1 / work(digests[i]) + c[i] / work(64)))
    # Left out, each below 2^-70 at these T: T / W_i, T / W, decoding, H and the PRF term T^2 / 2^513.
    # The largest value of Q^2 / 2 + undo * Q * (T - Q); it is 2 T^2 / 3 when undo = 2.
    return kappa(T, name) + beta + T * luck + undo ** 2 / (4 * undo - 2) * T * T * rewinding


def bits(name, kappa, success=0.5, undo=2):
    lo, hi = 30, 135
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if bound(2.0 ** mid, name, kappa, undo) > success else (mid, hi)
    return floor(10 * lo) / 10


for name, (cell, key) in SETS.items():
    print(f"{name}-bit set: stubs {sum(cell[3]) + 2 * sum(key[3])} bytes; long block proof {bits(name, kappa_long)}; "
          f"short {bits(name, kappa_short)}, or {bits(name, kappa_short, 2 ** -20)} at success 2^-20")
for undo in (3, 8):
    print(f"112-bit set, short block proof, undo cost {undo}: {bits(112, kappa_short, undo=undo)}")
