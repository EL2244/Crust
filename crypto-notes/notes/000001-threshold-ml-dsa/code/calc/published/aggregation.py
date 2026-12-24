"""Numbers of ideas/published/published-aggregation.md that are computed from printed figures.

Run: python3 aggregation.py

1. The hash input w1 that an aggregate keeps if its verifier runs SHAKE itself (FIPS 204, Table 1 and Algorithm 28).
2. Draws and sizes of a compact certificate of ML-DSA-65 signatures. Micali, Reyzin, Vlachos, Wahby and Zeldovich
   (ePrint 2020/1568) prove a weight greater than provenWeight (section III) with
   ceil((k + q) / log2(signedWeight / provenWeight)) draws (Equation (1)), and read 128 bits as k + q = 128 (section VI).
   A revealed entry is a signature, its key and two Merkle paths of 32-byte nodes. Weights are equal. The upper bound
   counts every draw and whole paths. The mean follows the paper, which reveals a signer once (section IV-A, step 6)
   and shares path nodes (section IV-C).
3. Signatures proved for each second of a core or thread, and bytes for each signature. Each time is divided by the
   cores or threads that its source names, so rows from different machines do not compare exactly.
"""
import math

Q, SIG, PK, NODE, BITS = 8380417, 3309, 1952, 32, 128

print("1. Bytes of w1")
for name, k, gamma2 in [("ML-DSA-44", 4, (Q - 1) // 88), ("ML-DSA-65", 6, (Q - 1) // 32), ("ML-DSA-87", 8, (Q - 1) // 32)]:
    bits = ((Q - 1) // (2 * gamma2) - 1).bit_length()
    print(f"   {name}: {k} x 256 x {bits} bits = {k * 256 * bits // 8} B")
print(f"   ML-DSA-65: a signature of {SIG} B against w1 of 768 B gains at most {SIG / 768:.1f} times")


def draws(signed, proven):
    return math.ceil(BITS / math.log2(signed / proven))


def entry(n):
    return SIG + PK + 2 * math.ceil(math.log2(n)) * NODE


def distinct(held, picks):
    return held * (1 - (1 - 1 / held) ** picks)


def shared_nodes(n, held, picks):
    """Mean number of Merkle nodes that open the drawn leaves, with the signers at random places among n leaves.
    The tree is filled from the left, and a node without a sibling takes none."""
    def unread(m):  # chance that no draw falls among m given leaves
        return sum(math.comb(held, h) * math.comb(n - held, m - h) / math.comb(n, m) * (1 - h / held) ** picks
                   for h in range(max(0, m - n + held), min(m, held) + 1))
    total = 0
    for j in range(math.ceil(math.log2(n))):  # a node travels if it is unread and its parent is read
        pairs, rest = divmod(n, 2 ** (j + 1))
        if pairs:
            total += 2 * pairs * (unread(2**j) - unread(2 ** (j + 1)))
        if rest > 2**j:
            total += unread(2**j) + unread(rest - 2**j) - 2 * unread(rest)
    return total


print("2. Compact certificates")
for held, proven, why in [(17, 8, "one honest signer, 17 of 25 in hand"), (17, 16, "a quorum, 17 of 25 in hand"), (25, 16, "a quorum, all 25 in hand")]:
    r = draws(held, proven)
    print(f"   {why}: more than {proven} from {held} takes {r} draws, which reveal {distinct(held, r):.2f} signers on average")
print(f"   all sign, and more than two thirds are proved: {draws(3, 2)} draws")
print(f"   list of 17 signatures: {17 * SIG} B; 17 revealed entries among 25 keys: {17 * entry(25)} B")
r = draws(2, 1)
for n in (1024, 2**20):
    print(f"   {n} sign, more than half are proved: {r} draws, at most {r * entry(n)} B; list {n * SIG} B")
for held, proven in ((683, 341), (1024, 512)):
    k, nodes = distinct(held, draws(held, proven)), shared_nodes(1024, held, draws(held, proven))
    print(f"   {held} of 1024 sign, more than {proven} are proved: {k:.1f} signers and {nodes:.1f} nodes a tree on average, "
          f"{k * (SIG + PK) + (2 * nodes + 1) * NODE:.0f} B; {k * SIG + (nodes + 1) * NODE:.0f} B if the verifier holds the keys")
mean = next(n for n in range(2, 10**4) if distinct(n, r) * (SIG + PK) + (2 * shared_nodes(n, n, r) + 1) * NODE < n * SIG)
worst = next(n for n in range(2, 10**4) if min(n, r) * entry(n) < n * SIG)
print(f"   shorter than the list from {mean} signers on average, and from {worst} at the upper bound")

print("3. Provers: signatures for each core-second, and bytes for each signature")
ROWS = [  # name, signatures, seconds, cores or threads, bytes, source
    ("Aerie, Falcon-512", 32768, 0.65, 16, 1346.4 * 1024, "ePrint 2026/2501, Table 2"),
    ("Zhang and Zhang, ML-DSA-44", 32768, 2.68, 16, 49.2 * 32768, "ePrint 2026/2936, abstract"),
    ("Zhang and Zhang, ML-DSA-87", 32768, 4.13, 16, 82.7 * 32768, "ePrint 2026/2936, abstract"),
    ("leanVM, hash-based signatures", 1000, 2.6, 16, 227 * 1024, "EIP-8292, Aggregation targets"),
    ("Flat Moraine, ML-DSA-65", 683, 1.8314, 8, 101357, "ours, measured"),
    ("Two-layer Moraine, ML-DSA-65", 683, 3.580, 8, 60895, "ours, measured"),
    ("Two-layer Moraine, larger outer proof, ML-DSA-65", 683, 0.9880, 8, 67877, "ours, measured"),
    ("Two-layer Moraine, ML-DSA-65", 10923, 5.6708 + 3 * 1.458, 8, 77872, "ours, measured, four inner proofs in turn"),
    ("lattice aggregate, ML-DSA-65", 43691, 10.132, 8, 67240, "ours, measured, one message"),
]
rate = {}
for name, n, seconds, cores, size, source in ROWS:
    rate[name, n] = n / seconds / cores
    print(f"   {name}, {n} signatures: {rate[name, n]:.0f} a core-second, {size / n:.1f} B a signature ({source})")
zz = rate["Zhang and Zhang, ML-DSA-44", 32768]
for n in (10923, 683):
    print(f"   Zhang and Zhang at ML-DSA-44 against two layers at {n}: {zz / rate['Two-layer Moraine, ML-DSA-65', n]:.1f} times")
print(f"   Zhang and Zhang at ML-DSA-87 against two layers at 10923: {rate['Zhang and Zhang, ML-DSA-87', 32768] / rate['Two-layer Moraine, ML-DSA-65', 10923]:.1f} times")
print(f"   Geode, ML-DSA-87: at most {65536 / (11 * 60):.0f} a second on the whole machine (README, 11 minutes for 65,536)")
for cycles in (5625411, 1100000):  # the printed total of one profile, and the sum of its rows (580,000 + 200,000 + 320,000)
    print(f"   zkVM: {2e6 / cycles:.1f} to {12.8e6 / cycles:.1f} a second (2 to 12.8 million cycles a second, {cycles} cycles a signature)")
print(f"   bitmap of 2^20 signers: {2**20 // 8} B")
