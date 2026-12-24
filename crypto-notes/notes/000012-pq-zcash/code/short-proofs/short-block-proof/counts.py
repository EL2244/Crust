"""Counts for Sections A.2, A.3 and B.1: slot-local rounds, the outer table, the open form, a layer."""

from shapes import RATE, SETS, TARGETS, calls, full_shape, package, proofs, tree

ROUNDS = 12  # of Keccak


def entries(name):
    """(products, weighted entries) of a package: the lengths of the two slot-local sumchecks."""
    products = weights = 0
    for (t, depths, rows, k, r, m, z, ports), gates, packs, read, per, bits, copies in zip(
        proofs(name), (26, 10), (2, 1), (26, 10), (2, 1), (6 * 512, 4), (1, 2)
    ):
        # the four identities and positions; coefficients of a component
        columns, length = t * (rows + 2) + z, z // per
        closing = (read + 2) * length + 2 * m - 1 + bits
        products += copies * gates
        weights += copies * (columns + closing + 3 * sum(depths) + 1)
    # digests and T1, three links, the constant, the mask
    return products, weights + 6


def rounds(n):
    return (n - 1).bit_length()


def slot_words(name):
    """Elements per slot in each hidden word: products, their two ends, then the weighted entries."""
    products, weights = entries(name)
    return [3] + [2] * (rounds(products) - 1) + [2] + [2] * rounds(weights)


def cut_calls(name, n):
    return sum(calls(16 * n * w) for w in slot_words(name)) + n // 8 + n // 8 - 1


def outer(target, n):
    """Calls in the outer table: (level 0, upper levels, layers, keel, cuts)."""
    s, name = full_shape(target, n), TARGETS[target][5]
    layer = sum(calls(16 * w) for w in (254, 381, 64, 64, 59, 65))
    return (
        tree(s['n0'], s['t0'], calls(800), s['t0'])[0],
        sum(u[4] for u in s['upper']),
        ROUNDS * layer,
        s['calls'],
        cut_calls(name, n),
    )


def layer_bytes(cubic):
    """Bytes of a layer with this many cubic rounds over the tiles: six digests and the messages in the clear."""
    return 6 * 64 + 16 * (1 + 7 + 3 * (cubic - 6) + 2)


def long_layer_bytes(cubic):
    """The same in the long proof, which has six more cubic rounds, 25 folded lanes and a 4-byte nonce for each challenge."""
    return 16 * (254 + 7 + 381 + 3 * (cubic + 6) + 25) + 4 * (cubic + 6 + 4)


def transcript(target, n):
    """Bytes of the inner proof's transcript with cuts, leaving out nonces and the keel's messages."""
    s, name = full_shape(target, n), TARGETS[target][5]
    tile_bits = rounds(s['ch'])
    front = 32 + 64 * len(slot_words(name)) + 48 * rounds(n) + 16 * 6
    layer = layer_bytes(rounds(n) - 3 + tile_bits)
    opening = 16 * (31 + 2 * 8) + sum(64 + 32 * u[0] + (64 if u[5] else 0) for u in s['upper']) + 64
    return 64 + front + 32 * (6 + tile_bits) + 16 + ROUNDS * layer + opening


for name in SETS:
    print(
        f"{name}-bit set: products {entries(name)[0]}, weighted entries before padding {entries(name)[1]}, "
        f"hidden words {len(slot_words(name))} with {sum(slot_words(name))} elements per slot, "
        f"outer calls per slot {cut_calls(name, 1024) / 1024:.2f}"
    )
print("Outer table at n = 1024: level 0, upper levels, layers, keel, cuts; total without and with cuts")
for target in TARGETS:
    parts = outer(target, 1024)
    print(f"  target {target}: {', '.join(map(str, parts))}; {sum(parts[:4])}, {sum(parts)}")
print("Open form at n = 1024, with cuts: transcript in kB; table in MB, as rate lanes and as whole states")
for target in TARGETS:
    n = sum(outer(target, 1024))
    print(f"  target {target}: {transcript(target, 1024) / 1000:.1f}; {n * RATE / 1e6:.1f}, {n * 200 / 1e6:.1f}")
print(f"A layer over 2^10 tiles (Section B.1), in bytes: {layer_bytes(10)}; in the long proof {long_layer_bytes(10)}")
