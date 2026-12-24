"""Bytes, hash calls, errors and the points where the bounds reach 1."""

from math import ceil, log2, sqrt

from circuits import CODES, code_gates, hash_gates, per_note

UNIT = hash_gates("BLAKE3")[0]
PROFILES = {"P1": (256, 64, 1.0), "P2": (384, 128, hash_gates("BLAKE2b")[0] / UNIT)}
SALT, CAP, PAD = 32, 8, 8  # bytes
B, N, L = 64, 2**13, 2**78
PAYMENT_CALLS = 681  # ../../shared/blake3-proof/payment/leaf_counts.out


def calls(profile, digests, data):
    """Calls to hash these fields, with at most two digests in a block."""
    n, block, _ = PROFILES[profile]
    return max(ceil(digests / 2), ceil((digests * n // 8 + data) / block))


def parameters(code, modulus, l, masks):
    """Bits of an element of K, log2 of the error, and the bits that G must supply."""
    if code == "ring":
        k = modulus.bit_length() - 1
        return k, B - 1 - k, k
    if code == "vector":
        k = modulus.bit_length()
        return l * k, l * log2(masks / modulus), l * (k + 32)
    if code == "reciprocal":
        k = modulus.bit_length()
        challenges = modulus - 2 ** (k - 1)
        return k, log2((N + masks - 1) / challenges), challenges.bit_length() + 32
    k = modulus.bit_length() - 1
    return k, log2(L) - (k - 1), k - 1


def tree_calls(m, i, row=0, column=0, size=None):
    """Calls that part i makes to open its pairs in the four-way tree."""
    size = size or 1 << (m - 1).bit_length()
    nonempty = lambda a, b, s: a <= b and b < m and (a < b or s > 1 and a + 1 < m)
    if size == 1 or not (row <= i < row + size or column <= i < column + size):
        return 0
    h = size // 2
    children = [(a, b) for a in (row, row + h) for b in (column, column + h) if nonempty(a, b, h)]
    return ceil(len(children) / 2) * (len(children) > 1) + sum(tree_calls(m, i, a, b, h) for a, b in children)


def pad_calls(m):
    chain = ceil(m * (m - 1) / 4) * (m > 2)
    chain += max(chain - 1, 0) // 16  # BLAKE3's parent calls above 1,024 bytes
    return m - 1 + chain, m - 1 + max(tree_calls(m, i) for i in range(m))


def reaches_one(bound):
    """log2 of the q at which bound(q) = 1."""
    low, high = 0.0, 400.0
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(2.0**mid) < 1 else (low, mid)
    return low


print(f"4097 terms of 51 bits: imbalance below 2^{log2(4097 * (2 ** 51 - 1)):.4f}")
print(f"unit {UNIT:,} AND gates, BLAKE2b call {PROFILES['P2'][2]:.2f} units")
size, units = {}, {}
for profile, codes in CODES.items():
    n, _, call = PROFILES[profile]
    print(f"{profile}: bytes, log2 error, units, bytes from G")
    for name, code, modulus, l, masks in codes:
        bits, error, g = parameters(code, modulus, l, masks)
        many = code in ("reciprocal", "power")
        gates = per_note(code, modulus) if many else code_gates(code, modulus, l, masks)
        size[profile, name], units[profile, name] = ceil(bits / 8), gates[0] / UNIT
        print(
            f"  {name:22}{ceil(bits / 8):3} {error:8.2f} {gates[0] / UNIT:5.1f}"
            f"{' per note' if many else '':9} {ceil(g / 8):3}"
        )
    print(
        "  two masks, birthday search for an equal coordinate:",
        *[f"{name} 2^{log2(modulus / l) / 2:.1f};" for name, _, modulus, l, masks in codes if masks == 2],
    )
    print(
        "  two masks, quantum search for an equal coordinate:",
        *[f"{name} 2^{log2(modulus / l) / 3:.1f};" for name, _, modulus, l, masks in codes if masks == 2],
    )
    print("  a part with two inputs, two outputs and a fee cap")
    bare = calls(profile, 4, SALT + CAP)
    print(f"    descriptor without a mask: {bare} calls, {bare * call:.1f} units")
    for name, _, _, _, masks in codes[:4]:
        z, a = size[profile, name], units[profile, name]
        whole, statement = calls(profile, 4, SALT + CAP + masks * z), calls(profile, 2, 2 * z + 3)
        print(
            f"    {name:22}descriptor {whole} calls; check {a:.1f} to {a + 2 * call:.1f} units;"
            f" with the descriptor {a + whole * call:.1f}, and {statement} calls for the statement"
        )

print("bytes for one asset, P1 / P2")
for m in (2, 3, 4, 5, 16):
    cells = []
    for profile, (n, _, _) in PROFILES.items():
        d, low, high = n // 8, size[profile, "Vector"], size[profile, "Ring"]
        cells.append(
            (
                m * (m - 1) // 2 * d + PAD * (m - 1),
                d + PAD * (m - 1),
                d * (m - 1),
                f"{low * (m - 1)}-{high * (m - 1)}",
                f"{low * (m - 1) + d * m}-{high * (m - 1) + d * m}",
            )
        )
    names = "listed", "one digest", "star", "masked sum", "with descriptors"
    print(f"  m = {m}:", *[f"{name} {a} / {b};" for name, a, b in zip(names, *cells)])

print("calls for committed pads at P1: m, chain, tree")
print(" ", *[f"{m}: %d, %d;" % pad_calls(m) for m in (2, 3, 4, 5, 6, 7, 8, 16, 32)])
print(
    f"share of a {PAYMENT_CALLS}-call payment: one mask, with descriptor and statement, at most"
    f" {(units['P1', 'Ring'] + 5) / PAYMENT_CALLS:.1%}, pads at m = 16 {pad_calls(16)[1] / PAYMENT_CALLS:.1%}"
)
print(
    "traffic: ML-KEM-768 ciphertexts",
    *[f"m = {m}: {1088 * m * (m - 1):,};" for m in (4, 16)],
    "shares",
    *[f"m = {m}: {32 * m * (m - 1):,};" for m in (2, 16)],
)
print(
    "traffic: ML-KEM-1024 ciphertexts",
    *[f"m = {m}: {1568 * m * (m - 1):,};" for m in (4, 16)],
    f"list of committed pads at m = 16 and P1: {16 * 15 // 2 * 32:,}",
)
print(f"the option bus: error 2^{log2(2 ** 13 * 2 ** 51 / (2 ** 192 - 2 ** 64)):.1f}")


def quantum(e, n):
    return lambda q: (q * sqrt(10 * max(e, 4 * q / 2**n)) + sqrt(2**20 * e / 2**n)) ** 2


print("log2 of the queries at which each bound reaches 1")
for profile, (n, _, _) in PROFILES.items():
    e = 2.0 ** (128 - n)  # 2^-128 at P1 and 2^-256 at P2
    bounds = {
        "(b)": lambda q: q * e + 4 * q * q / 2**n,
        "(b), second summand": lambda q: 4 * q * q / 2**n,
        "(c)": quantum(e, n),
        "(c), challenge term": lambda q: 10 * q * q * e,
        "(c), digest term": lambda q: 40 * q**3 / 2**n,
        "(d)": lambda q: q * e + sqrt(q * (2 * q) ** 2 / 2 ** (n + 1)),
        "collisions, classical": lambda q: q * q / 2 ** (n + 1),
        "collisions, quantum": lambda q: 10 * q**3 / 2**n,
        "collisions, quantum attack": lambda q: q**3 / 2**n,
    }
    print(f"  {profile}:", *[f"{name} {reaches_one(f):.1f};" for name, f in bounds.items()])
print(
    "(c) reaches 1 at",
    *[
        f"2^{reaches_one(quantum(2.0 ** -e, n)):.2f} for error 2^-{e} and n = {n};"
        for e, n in ((260, 390), (259, 390), (260, 389))
    ],
)
print(
    "P1, if reruns square the work:",
    f"(d) {reaches_one(lambda q: q * q * 2.0 ** -128 + sqrt(q * q * (2 * q * q) ** 2 / 2 ** 257)):.1f};",
    f"collisions, classical {reaches_one(lambda q: q ** 4 / 2 ** 257):.1f}",
)
print(
    "salted hiding, quantum, reaches 1 at",
    *[
        f"2^{reaches_one(lambda q: 2 * q * sqrt(2 ** (k - bits))):.1f} for 2^{k} salts of {bits} bits;"
        for k, bits in ((0, 256), (40, 256), (40, 384))
    ],
)
print(
    "calls at P2 with salts of 256 and 384 bits:",
    *[
        f"descriptor, {name} {calls('P2', 4, SALT + CAP + z)} and {calls('P2', 4, 48 + CAP + z)};"
        for name, z in ((name, masks * size["P2", name]) for name, _, _, _, masks in CODES["P2"][:4])
    ],
    f"pad {calls('P2', 0, SALT + PAD)} and {calls('P2', 0, 48 + PAD)}",
)
print(
    "preimage of one of 2^40 descriptors, quantum, reaches 1 at",
    *[
        f"2^{reaches_one(lambda q: (2 * q + 1) ** 2 * 2.0 ** (40 - n)):.1f} at {p};"
        for p, (n, _, _) in PROFILES.items()
    ],
)
