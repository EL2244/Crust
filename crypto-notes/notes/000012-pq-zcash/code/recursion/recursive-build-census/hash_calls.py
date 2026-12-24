"""Count the hash steps and BLAKE3 compressions of the four shapes, and the
compressions that a recursive step on two Pool proofs needs. Lengths are in
64-bit words, from sections 2 to 7 of self-verifying-proof-format.md."""

# b, rows R, hiding, wide, levels (kappa, d, t, g), k, r, log2 mu
SHAPES = {
    "Pool": (12, 52, 1, 0, [(6, 13, 48, 21), (5, 13, 16, 16)], 496, 101, 4),
    "Seal": (11, 52, 0, 0, [(6, 14, 36, 21), (4, 14, 14, 20)], 496, 112, 4),
    "Big": (17, 106, 0, 1, [(7, 11, 237, 16), (4, 10, 91, 14), (4, 9, 32, 14)], 960, 97, 5),
    "Mid": (14, 106, 0, 1, [(7, 12, 63, 17), (5, 11, 21, 16)], 640, 98, 5),
}


def up(a, b):
    return -(-a // b)


def keyed_hash(words, more_output=0):
    """Return (compressions, those that start from the key) for one message."""
    blocks, chunks = up(words, 8), up(words, 128)
    parents = chunks - 1
    # Each further block of output repeats the last compression.
    last_is_keyed = blocks == 1 or parents > 0
    return (blocks + parents + more_output, chunks + parents + more_output * last_is_keyed)


def more_blocks(words):
    """Challenges read the four words of the state, then whole blocks."""
    return up(max(words - 4, 0), 8)


def transcript(messages):
    """A hash step takes the state and up to 124 words."""
    steps = []
    for words, more in messages:
        full = (words - 1) // 124
        steps += full * [keyed_hash(128)] + [keyed_hash(4 + words - 124 * full, more)]
    return steps


def messages(b, R, hiding, wide, levels, k, r, lmu):
    """The prover's messages: words sent, further blocks of output read."""
    test = [more_blocks(up(g + t * d, 64) + 3) for _, d, t, g in levels]
    J, mu = len(levels) - 1, 1 << lmu
    m = [(8, 0), (4 + hiding * (R + 10), 3 * wide)]  # statement, first root
    if wide:  # W1 to W5
        m += (b + 5) * [(6, 0)] + [(21, 0), (3 * 765, 0)] + (b + 4) * [(9, 0)] + [(21, 0)]
    else:  # N1 to N4
        m += [(189, 0)] + (b + 8 + hiding) * [(6, 0)] + [(18, 0)]
    m += 8 * [(6, 0)] + hiding * [(3, 0)] + [(192, 1)] + (levels[0][0] + hiding) * [(6, 0)]
    for l in range(J):  # the steps O_l
        if l + 1 < J:
            m += [(4, 0), (3 + 1, test[l])]
        else:
            m += [(4, more_blocks(2 * (r + 1))), (k + r + 1, test[l])]
        m += levels[l + 1][0] * [(6, 0)]
    w, k2 = 3 << levels[J][0], k + 3 * mu - 1
    top = (max(k + r, k2) - 1).bit_length()
    m += lmu * [(6, 0)] + [(3 * k // mu, 0), (k2 + 1, test[J])]  # P1, P2
    return m + ((w - 1).bit_length() + top - lmu) * [(6, 0)]  # P3


def trees(b, R, hiding, wide, levels, *_):
    calls = []
    for l, (kappa, d, t, _) in enumerate(levels):
        column = R + 11 * hiding if l == 0 else 3 << kappa
        calls += t * ([keyed_hash(column + 1)] + (d - 1) * [keyed_hash(8)])
        calls.append(keyed_hash(8 * t))
    return calls


def room(b, R, hiding, wide, levels, k, *_):
    """Blocks below position k_0, less the mask zone and the block of the statement."""
    k0 = k << sum(x[0] for x in levels[1:])
    return (k0 >> (8 - levels[0][0])) - 64 * hiding - 1


total = lambda hashes: sum(c for c, _ in hashes)
verify = {}
for name, s in SHAPES.items():
    steps = transcript(messages(*s))
    parts = {"key derivation": [(1, 0)], "transcript": steps, "Merkle trees": trees(*s)}
    parts["total"] = sum(parts.values(), [])
    verify[name] = total(parts["total"])
    print(f"{name}: steps {len(steps)}, room for {room(*s)} calls")
    for part, hashes in parts.items():
        calls, keyed = map(sum, zip(*hashes))
        print(f"  {part}: calls {calls}, with a hash key as chaining value {keyed}")

# Clauses (B1) to (B3) and the trapdoor, for each circuit with slots:
# shape, index bits of its accumulator, children, their shape and index bits.
STEPS = {
    "up": ("Pool", 42, 2, "Pool", 42),
    "bd": ("Pool", 42, 1, "Pool", 42),
    "val": ("Pool", 54, 1, "Pool", 42),
    "sgx, rl, mv": ("Pool", 54, 1, "Pool", 54),
    "mg": ("Pool", 54, 2, "Pool", 54),
    "wr": ("Big", 54, 64, "Pool", 54),
    "wc": ("Big", 54, 8, "Big", 54),
    "dn": ("Mid", 54, 1, "Big", 54),
    "imp": ("Pool", 54, 1, "Mid", 54),
    "seal": ("Seal", 54, 1, "Pool", 54),
}
header = lambda m: keyed_hash(10 + 3 * (m + 1))[0]
used = {}
print("Calls for the children, the header, the fold, and the pads and trapdoor:")
for name, (shape, m, n, kid, mk) in STEPS.items():
    hiding = SHAPES[shape][2]
    fold = 1 + total(transcript([(11 * n + 19 * hiding, 0)] + m * [(6, 0)]))
    mask = hiding * (keyed_hash(3 * m)[0] + keyed_hash(12)[0] + 1)
    used[name] = n * (verify[kid] + header(mk)) + header(m) + fold + mask
    print(
        f"  {name}: {n} x ({verify[kid]} + {header(mk)}) + {header(m)} + {fold} + {mask}"
        f" = {used[name]}, left for the application {room(*SHAPES[shape]) - used[name]}"
    )
print("A second Pool child adds", used["mg"] - used["sgx, rl, mv"])
# The ledger's hash starts with a constant block, so two 32-byte words take one call.
print(
    "The application of mg: two outputs opened, two lifts, the anchor, a join, the output:", 2 * 1 + 2 * 14 + 2 + 1 + 1
)
