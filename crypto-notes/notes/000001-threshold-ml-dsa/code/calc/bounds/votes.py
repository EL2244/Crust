"""Numbers for proofs/lower-bounds/votes.md: votes, certificates and seeds with no group key.

Run: python3 votes.py   (with --controls, a changed constant must fail its check)
"""
import sys
from math import ceil, comb, e, log2

SIG = 3309  # bytes of an ML-DSA-65 signature
NONCE = 25600  # bits of a nonce: 1,280 coefficients of 20 bits


def hop_bits(N, calls=16, attempts=10, x=40, nonce=NONCE, every=False):
    """Largest B such that B bits give 2f - 1 (or N - 2) new signatures with chance at most 2^-x."""
    r = N - 2 if every else 2 * ((N - 1) // 3) - 1
    room = r * (nonce - calls - attempts) - log2(comb(N - 2, r)) - x - 1
    B = int(room)
    while B + log2(comb(B + r, r)) > room:
        B = int(room - log2(comb(B + r, r)))
    return r, B


def cert_bits(lam, g, m, QV):
    return (g + 1) * (lam - log2(8 * m) - log2(e * QV / (g + 1)) - 0.02) - 3


def window(f, size=SIG):
    """Bytes that f - 1 missing votes take, at an error of 2^-64 and 2^64 checks."""
    return (f - 1) * size - ceil((65 + log2(comb(2 * f, f - 1)) + 64 * (f - 1)) / 8)


def stock_window(f, nonce=NONCE):
    """The same for notarize votes that are stock signatures."""
    return int(((f - 1) * (nonce - 26) - 65 - log2(comb(2 * f, f - 1))) / 8)


def lasting(N, seeds=4000):
    f = (N - 1) // 3
    return f * seeds * 32 // 1000, f * seeds * 32 // (f + 1) // 1000  # lower bounds, rounded down


if "--controls" in sys.argv:
    assert hop_bits(100, nonce=NONCE - 16, every=True)[1] // 8 != 313079 and window(33, SIG - 1) != 105616
    assert ceil(cert_bits(192, 33, 34, 25000) / 8) != 713
    assert stock_window(33, NONCE - 8) != 102280 and lasting(25, 3000) != (1024, 113)
    assert hop_bits(100, nonce=NONCE - 8)[1] // 8 != 207642 and cert_bits(191, 33, 34, 25000) < 734 * 8
    print("controls fail as they should")
    sys.exit()

print("N: signatures, bytes at least, bytes of the plain votes, log2 of the union factor")
for N in (25, 37, 64, 100):
    r, B = hop_bits(N)
    assert B < 8 * r * SIG
    print(f"{N}: {r}, {B // 8}, {r * SIG}, {log2(comb(N - 2, r - 1)):.1f}")
assert [hop_bits(N)[1] // 8 for N in (25, 37, 64, 100)] == [47914, 73470, 130972, 207642]
print("with any f peers silent, N: signatures, bytes at least, bytes of the plain votes")
for N in (25, 37, 64, 100):
    r, B = hop_bits(N, every=True)
    print(f"{N}: {r}, {B // 8}, {r * SIG}")
assert [hop_bits(N, every=True)[1] // 8 for N in (25, 37, 64, 100)] == [73474, 111811, 198069, 313079]
print(f"log2 of the chance of 1,024 rejected attempts: {1024 * log2(1 - 1 / 5.1):.0f}")
print(f"bytes a signature: {(NONCE - 26) / 8:.2f}")
print("starved nodes, N: bytes in the window, 2f times that")
for f in (8, 33):
    print(f"{3 * f + 1}: {window(f)}, {2 * f * window(f)}; with stock signatures {stock_window(f)}")
assert (window(8), window(33), stock_window(8), stock_window(33)) == (23097, 105616, 22367, 102280)
print("certificates at lambda = 192, 25,000 calls: N, f + 1 secrets, 2f + 1 secrets (bytes, rounded up)")
for N in (25, 100):
    f = (N - 1) // 3
    print(f"{N}: {ceil(cert_bits(192, f, f + 1, 25000) / 8)}, {ceil(cert_bits(192, 2 * f, 2 * f + 1, 25000) / 8)}")
assert ceil(cert_bits(192, 33, 34, 25000) / 8) == 735 and ceil(cert_bits(192, 66, 67, 25000) / 8) == 1448
static = [ceil((cert_bits(192, f, f + 1, 25000) - (f + 1) * log2(f + 1)) / 8) for f in (8, 33)]
assert static == [191, 713]
print(f"against static corruption, 25 and 100: {static}")
print("lasting public data for 4,000 seeds of 256 bits, N: votes alone, with talk (kB)")
for N in (25, 37, 100):
    print(f"{N}: {lasting(N)[0]}, {lasting(N)[1]}")
assert lasting(25) == (1024, 113)
