"""The cost model of the tower theorem: what a simulated query, one extraction and one wallet proof take.

Time is counted in bit operations, and reported in compressions. The shapes, the verifiers' counts and the
sizes of the matrices are read from registry.out.
"""
from math import ceil, isqrt, log2
from pathlib import Path

# A compression: 56 quarter-rounds of six 32-bit additions and four XORs, then 8 XORs.
COMPRESSION = 56 * (6 * 154 + 4 * 32) + 8 * 32
PRODUCT, REDUCE = 64**2 + 63**2, 270  # a carry-less product of two words; its reduction
MUL_K = PRODUCT + REDUCE + 2 * 64  # with two additions, as in a butterfly
MUL_F = 6 * PRODUCT + 6 * 64 + 11 * 127 + 3 * REDUCE + 192  # Karatsuba, with one addition
# An access to memory costs the bits of its address and data.
INPUT, DIGEST, TWEAK = 58 + 256 + 512, 256, 58
LOOKUP = TWEAK + DIGEST + 1 + 768  # from a tweak and a digest to the key and block
QUERY = (INPUT + 1 + DIGEST) + DIGEST + (INPUT + 1 + DIGEST) + (TWEAK + DIGEST + 1) + LOOKUP
GAMMA = QUERY / COMPRESSION  # look up, sample, file by input, test for a collision, file by digest


class Circuit:
    def __init__(self, line):
        self.id, self.kind, children, shape, calls, muls, entries = line.split()
        self.children, self.calls, self.muls, self.entries = map(int, (children, calls, muls, entries))
        if shape != "-":
            self.shape, a = shape, list(map(int, shape.split(",")))
            self.nb, self.rows, self.hiding, self.salt, n_fin = a[0], a[1], a[3], a[4], a[6]
            self.levels = [a[i : i + 4] for i in range(7, len(a), 4)]  # (k, d, t, g)
            m = [self.nb + 8 - sum(v[0] for v in self.levels[: l + 1]) for l in range(len(self.levels))]
            self.dims = [n_fin << x - m[-1] for x in m]
            self.lengths = [t << d for _, d, t, _ in self.levels]
            self.words = [self.rows + self.hiding * (3 + self.salt)] + [3 << v[0] for v in self.levels[1:]]


def registry():
    lines = (Path(__file__).parent / "registry.out").read_text().splitlines()[1:]
    return [Circuit(x) for x in lines]


def fft(bits):
    return bits << bits - 1


def block_bits(n, dim):
    """An aligned block of this many bits holds dim of any isqrt(n (dim - 1)) + 1 positions."""
    agree, bits = isqrt(n * (dim - 1)) + 1, (dim - 1).bit_length()
    while ceil(agree / ceil(n / 2**bits)) < dim:
        bits += 1
    return bits


def interpolate(n, dim, rows):
    """Word multiplications to recover rows of a code from their common agreement set (see decode.py)."""
    m, b = (dim - 1).bit_length(), block_bits(n, dim)
    locator = sum((3 * fft(j + 2) + (4 << j)) << b - j - 1 for j in range(b))
    shared = locator + 2 * fft(b) + (3 << m) + 126
    return shared + rows * ((1 << b) + 2 * fft(b) + (1 << m) + fft(m))


def read_proof(c):
    """(lookups, multiplications in K, multiplications in F) to get the trace from the table of queries."""
    lookups, k_mul, f_mul = c.calls, 1 << c.nb + 8, c.muls  # the verifier; one pass of the decoder
    for l, (n, dim, words) in enumerate(zip(c.lengths, c.dims, c.words)):
        k, m = c.levels[l][0], (dim - 1).bit_length()
        lookups += n * (ceil(words / 8) + 1)  # a leaf's chain, and at most one node per leaf
        k_mul += 3 * ceil(n / 2**m) * fft(m)  # encode the folded message
        f_mul += 1 << k  # the weights of the fold
        if l == 0:  # remove the salts, fold the symbols, recover the rows of the witness
            k_mul += n * (c.hiding * (c.rows + 3) * c.salt + 3 * c.rows) + interpolate(n, dim, c.rows)
            f_mul += n * c.hiding
        else:
            k_mul += interpolate(n, dim, words)
            f_mul += n << k
    return lookups, k_mul, f_mul


def evaluate(entries):
    """Multiplications in F for one claim: three tables of weights, two products per entry, one per slot."""
    return 2**17 + 2**23 + 2 * 2**13 + 2 * entries


def extraction(c, table, all_entries=None):
    """(lookups, hash calls, multiplications in K, multiplications in F) for one item with circuit c."""
    lookups, k_mul, f_mul = read_proof(c)
    # The verifier's queries. Then three chains of H_agg (22 calls each), a statement twice (33 calls each at most)
    # and a tree of at most 15 nodes.
    hashes = c.calls + 2**8
    if c.children:  # the child's transcript, its two hints and its accumulator
        largest = max(x.entries for x in table)
        hashes += max(x.calls for x in table)
        f_mul += max(x.muls for x in table) + evaluate(table[0].entries) + evaluate(largest)
        f_mul += evaluate(all_entries or sum(x.entries for x in table))
    return lookups, hashes, k_mul, f_mul


def compressions(lookups, hashes, k_mul, f_mul):
    return hashes + (lookups * LOOKUP + k_mul * MUL_K + f_mul * MUL_F) / COMPRESSION


def nodes(d):
    """Calls for a tree of 2^d leaves: four for every three index bits, and leftover bits at the top."""
    return 4 * (8 ** (d // 3) - 1) // 7 * 2 ** (d % 3) + 2 ** (d % 3) - 1


def prover_calls(c, capped=False):
    """Calls of one attempt at a wallet proof: leaves, nodes, grinding, transcript and the final check."""
    calls = 2 * c.calls
    for (_, d, t, g), words in zip(c.levels, c.words):
        calls += t * (ceil((words - 4) / 8) * 2**d + nodes(d)) + 2 ** (g + 8 * capped)
    return calls


def layout_c(c):
    """Calls to absorb one child: alpha, rho, z, two points of nb + 8, r', two hints and any accumulator."""
    return ceil((1 + 3 * (3 + 2 * (c.nb + 8) + 14 + 2 + 54 * (c.children > 0))) / 8)


if __name__ == "__main__":
    table = registry()
    shapes = list({c.shape: c for c in table[1:]}.values())
    print(f"Bit operations: compression {COMPRESSION}, product in K {MUL_K}, product in F {MUL_F}, lookup {LOOKUP}")
    print(f"gamma = {QUERY} / {COMPRESSION} = 1 / {1 / GAMMA:.1f}")
    print(f"{len(table) - 1} circuits, {sum(c.entries for c in table)} entries of M, at most"
          f" {max(c.entries for c in table)} in one; k_V at most {max(c.calls for c in table)}")

    print("\nOne extraction, log2 of each count")
    print("kind    lookups  hashes  products in K  in F   t_X    shape")
    for c in shapes:
        n = extraction(c, table)
        print(f"{c.kind:6s}  {log2(n[0]):7.1f}  {log2(n[1]):6.1f}  {log2(n[2]):13.1f}  {log2(n[3]):4.1f}"
              f"  {log2(compressions(*n)):5.2f}  {c.shape}")
    full = table[0].entries + 255 * max(c.entries for c in table)
    worst = max(compressions(*extraction(c, table, full)) for c in shapes)
    print(f"With 255 circuits as large as the largest: log2 t_X = {log2(worst):.2f}")

    print("\nOne attempt at a wallet proof, log2 of the hash calls")
    for c in shapes:
        if not c.children:
            print(f"nb = {c.nb}: mean {log2(prover_calls(c)):.1f}, at most {log2(prover_calls(c, True)):.1f}")

    print("\nLayout C: calls per child, and what they add to verifying it, beyond the 1.375 of layout S")
    for c in shapes:
        print(f"{c.kind:6s} nb = {c.nb}: {layout_c(c)} calls, {100 * (layout_c(c) - 1.375) / c.calls:.1f}% of {c.calls}")
