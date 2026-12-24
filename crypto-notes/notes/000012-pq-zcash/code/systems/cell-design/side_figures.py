"""Small figures of B.8, B.10, C.5 and C.10: the client's work beside a detection server, the
KEM's self-test on the device, and what three bounds ask at the design's counts.
"""

import re
from math import ceil, log2
from pathlib import Path

HERE = Path(__file__).parent


def read(path, pattern):
    return re.findall(pattern, (HERE / path).read_text(), re.M)


# scan.out lists L34 first, among five KEMs, with AVX2 and then with SSE2.
ROW = r" +median +([\d.]+) us \| keccak-f (\d+) ring (\d+) blake \d+ ntt (\d+) chi (\d+)"
addr, enc, dec = (read("scan.out", "^" + name + ROW) for name in ("Addr", "Enc", r"dtk Dec\+label, filler"))
print("B.8: microseconds a cell under L34, for Addr and Enc, and for Dec")
for name, i in (("AVX2", 0), ("SSE2", 5)):
    print(f"  {name}: {float(addr[i][0]) + float(enc[i][0]):.0f}, {float(dec[i][0]):.0f}")

# Unit costs as in traffic.py. Key draws 768 Gaussian samples from four streams of 864 bytes, and takes three
# transforms. The vector hashes an address key of 1,408 bytes and a ciphertext of 1,488. The matrix is four
# streams of 2,048 bytes, which Addr and Enc can share. A permutation absorbs or gives 136 bytes.
PERM = float(read("../../shared/device-kit/test_shake_ntt.out", r"SHAKE128 (\d+)")[0])
NTT = sum(map(float, read("../../shared/device-kit/test_shake_ntt.out", r"ntt (\d+)"))) / 2
SIGNER = float(
    read(
        "../../signing/one-call-device-signatures/device/cycles.out", r"^standard 24 constant-time .*?\| .*?\| ([\d.]+)"
    )[0]
)
perms = 4 * ceil(864 / 136) + int(addr[0][1]) + int(enc[0][1]) + (1408 + 1488) / 136
products, ntts = int(addr[0][2]) + int(enc[0][2]), 3 + int(addr[0][3]) + int(enc[0][3])
small, gauss = 1024 + 2048 + 2048, 768 + int(addr[0][4])
rest = ntts * NTT + products * 2560 + small * 20 + gauss * 139 * 4 + 2e5
words = 2**32 - 2**15
print(f"B.10: the self-test of L34 on the device, beside the signer's {SIGNER} million cycles")
for name, p in (("matrix expanded once", perms - 4 * ceil(2048 / 136)), ("matrix expanded twice", perms)):
    bulk = 256 * (p * PERM + rest)
    print(
        f"  bulk.256, {name}: {p:.0f} permutations a run, {bulk / 1e9:.2f} billion cycles,"
        f" {bulk / SIGNER / 1e6:.1f} times the signer; {(bulk + words) / 1e9:.1f} billion with the reduction"
    )
print(f"  reduction on {words} words at one cycle each: {words / 1e9:.1f} billion cycles")

print("C.5: log2 of the time for extraction at a merge level, and of the Q at which 10 Q^2 e passes 1")
print(f"  {40 + 34}, {(132 - log2(10)) / 2:.1f}")

print("C.10: log2 of what Theorem D asks of snd, with 2^40 pairs of an address and a payment")
s, depth, time = log2(1.09) + 40, 64, 64 + log2(2**64 + 2**74)
print(f"  classical {-(1 + s):.1f}; quantum, at 2^{depth} rounds, {-(2 + depth + s):.1f} at time {time:.1f}")
for block in (624, 860):
    print(f"  block size {block}: quantum cost {0.265 * block:.1f}, time over cost {time - 0.265 * block:.1f}")


def bits(term):
    """log2 of the T at which the term reaches 1."""
    if term(1.0) >= 1:
        return "vacuous"
    lo, hi = 0.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if term(2**mid) < 1 else (lo, mid)
    return f"{lo:.2f}"


# The leading terms of the table of decryption failures. The quantum ones are those of
# delivery/delivery-kem-quantum/bounds.py, with D = T.
def failure_rows(d):
    yield (lambda T: 2 * (T + 2**40) * 2**70 * d, lambda T: 2 * (2 * T + (2**41 + 2**76) ** 0.5) ** 2 * 2**70 * d)
    yield (lambda T: (T + 2**64) * 2**128 * d, lambda T: (2 * T + (3 * 2**64) ** 0.5) ** 2 * 2**128 * d)
    yield lambda T: T * T * d / 2, lambda T: 2 * (2 * T + 2**10.5) ** 2 * d**0.5
    yield lambda T: T**3 * d / 3, lambda T: 12 * T * T * d ** (1 / 3)


print("C.10: the four rows of failure terms at a rate of 2^a delta, classical; quantum")
for name, rate in (("L34", -278.6), ("L35", -204.3)):
    for a in (0, 40):
        rows = failure_rows(2.0 ** (rate + a))
        print(f"  {name}, a = {a}: " + " | ".join(f"{bits(c)}; {bits(q)}" for c, q in rows))
