"""Values of the bounds in Appendices B and G, and the load of a node that relays (Appendix F)."""

import io
from collections import Counter
from contextlib import redirect_stdout
from math import log2

with redirect_stdout(io.StringIO()):
    from bytes import BLOCK_SECONDS, DAY, body, read

P = 2.0**-256

print("From terms to a random oracle, l = 256 and z = 2^64")
payments = 2**21 // body() * 2**24
print(f"  payments in 2^24 full blocks 2^{log2(payments):.1f}, or 2^{log2(64 * payments):.1f} values at 64 each")
for h, n, m in ((40, 107, 107), (48, 103, 103), (40, 107, 120), (48, 103, 120)):
    H, N, M = 2.0**h, 2.0**n, 2.0**m
    draws, order = M * (M / 2 + N + 2.0**64) * P, H * (N + 1) * (H + N) * P
    print(f"  h = 2^{h}, q = n = 2^{n}, M = 2^{m}: bound {draws + order:.4f}, term in M 2^{log2(draws):.2f}")

print("Spread of ML-KEM-1024")
Q = 3329
merged = Counter((64 * x + Q) // (2 * Q) % 32 for x in range(Q))  # Compress_5 of FIPS 203
print(f"  a message bit adds {(Q + 1) // 2}; compression to 5 bits merges at most {max(merged.values())} residues")

print("Theorem MS at n = R = 2^64 and T = 2^70")
n = R = 2.0**64
T = 2.0**70
prf, mu = 4 + 3 + 4 + 4 + 2, 12 + 3 + 2 + 4 + 5  # hops 2, 4, 6, 7, 8; hops 1, 6, 7, 9, 10
print(f"  n delta 2^{log2(n) - 174.8:.1f}; spread 2^{log2((n + R) ** 2 * 2.0**-255):.1f}")
print(f"  hop 8, index 2^{log2(R) - 120:.1f}; hop 2, last term 2^{log2(R * n) - 192:.1f}")
index, accounts = 2.0**-121, 2.0**30
print(
    f"  hop 1, squares: one account with 2^33 indices 2^{log2(2.0**66 * index):.1f},"
    f" which reaches 1 at 2^{-log2(index) / 2:.1f} indices;"
    f" n plans over 2^30 accounts 2^{log2(accounts * (n / accounts) ** 2 * index):.1f}"
)
print(
    f"  {prf} R PRF: 2^{log2(prf * R * T * P):.1f}, quantum 2^{log2(prf * R * T**2 * P):.1f},"
    f" which reaches 1 at T = 2^{-log2(prf * R * P) / 2:.1f}"
)
print(f"  {mu} mu* at 2^64 keys: 2^{log2(mu * n * T * P):.1f}, quantum 2^{log2(mu * n * T**2 * P):.1f}")
print(
    f"  Coll: 2^{log2(15 * T**2 * P):.1f}, quantum 2^{log2(30 * T**3 * P):.1f},"
    f" which reaches 1 at T = 2^{-log2(30 * P) / 3:.1f}"
)
print(f"  hop 5 reaches 1 at 2^{-log2(2 * n):.0f}")

print("A node that checks every upload, at 500 payments per block")
rate = 500 / BLOCK_SECONDS
cycle = read("recursion/self-verifying-proof-format/levels.out", r"^Pool m .* acc 55 (\d+)")
WALLET = "short-proofs/graded-tower-seal/proofs/wallet.out"
tower = sum(read(WALLET, rf"pay16384 graded tower young 32\n.*\n.* {x} (\d+) bytes") for x in "VS")
# ms, from Appendix F
for name, upload, checks in (("cycle", cycle, (9,)), ("bounded depth", tower, (4.6, 0.6))):
    print(
        f"  {name}: {(upload + body()) * rate * DAY / 1e9:.0f} GB per day;",
        " or ".join(f"{ms * rate:.0f}" for ms in checks),
        "ms of checks per second",
    )
