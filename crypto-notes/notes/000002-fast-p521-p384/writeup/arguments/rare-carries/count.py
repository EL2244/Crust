#!/usr/bin/env python3
"""count.py [LOG2 [PROCESSES]]: runs 2^LOG2 lossy squarings on P-384 (default 38) and counts the lost carries.
A chain of 2^22 squarings from a random element is compared with the exact power."""
import ctypes, multiprocessing, os, random, sys
from steps import P384, load
CHAIN, p = 22, P384.p
EXPONENT = pow(2, 2**CHAIN, p - 1)
pair = load("-march=native").pair384


def wrong(seed):
    rng = random.Random(seed)
    a = [rng.getrandbits(384) for _ in range(2)]
    m = ctypes.create_string_buffer(b"".join(x.to_bytes(48, "little") for x in a))
    pair(m, ctypes.c_long(2**CHAIN))
    return sum(int.from_bytes(m.raw[48 * i:48 * i + 48], "little") % p != pow(x, EXPONENT, p) for i, x in enumerate(a))


if __name__ == "__main__":
    log2, processes = (list(map(int, sys.argv[1:])) + [38, os.cpu_count()][len(sys.argv) - 1:])[:2]
    with multiprocessing.get_context("fork").Pool(processes) as pool:
        lost = sum(pool.imap_unordered(wrong, range(2**(log2 - CHAIN - 1)), 16))
    predicted = 5 / 6 * 2**(log2 - 32)
    print(f"2^{log2} squarings, {lost} lost carries; 5/6 2^-32 a squaring predicts {predicted:.1f}")
    assert abs(lost - predicted) < 4 * predicted**.5 + 1
