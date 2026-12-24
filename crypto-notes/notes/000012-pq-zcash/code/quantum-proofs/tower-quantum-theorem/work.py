"""The classical work in the tower: honest proving (hon) and extraction (t_X), in units of 2^13 gates or one call."""
import sys
from math import ceil, log2
from pathlib import Path

sys.dont_write_bytecode = True
CODE = Path(__file__).resolve().parents[2]
sys.path += [str(CODE / "quantum-proofs/one-layer-fold-quantum"), str(CODE / "recursion/tower-theorem")]
import costs
from rounds import WIDE
from shapes import P1, P2, REGISTRY, merge_cost

UNIT = 2**13


def carryless(bits):
    """Gates of a product of polynomials over GF(2): Karatsuba down to 8 bits."""
    return bits**2 + (bits - 1)**2 if bits == 8 else 3 * carryless(bits // 2) + 4 * bits - 4


# A product of words, with its reduction, two additions and five accesses to memory at 64-bit addresses.
WORD = carryless(64) + costs.REDUCE + 2 * 64 + 5 * 128


def units(calls, words, elements, e, gates=0):
    """A product in the field of challenges is charged as e^2 products of words."""
    return calls + (WORD * (words + e * e * elements) + gates) / UNIT


class Table:
    """Nonzero entries of the matrices M. At P1 they are those of the circuits that recursion/tower-theorem/costs.py lists. At the other
    profiles we scale them by the constraints of the largest merge and by the words of a field element."""

    def __init__(s, shapes):
        listed, f = costs.registry(), shapes[0].f
        s.scale = 1
        if f.e > 3:
            top = max(listed, key=lambda c: c.entries)
            wallet = max(c.muls for c in listed if c.kind == "wallet")
            s.scale = merge_cost([shapes[0]] * 16, 59)[1] / (top.children * wallet) * f.e / 3
        s.block, s.largest, s.all = (s.scale * x for x in (
            listed[0].entries, max(c.entries for c in listed), sum(c.entries for c in listed)))
        nb = max(x.nb for x in shapes)
        s.weights = 2**(nb + f.w - 6) + 2**(nb + f.w) + 2**14  # tables for rows, columns and selectors

    def evaluate(s, entries):
        return s.weights + 2 * entries


def dims(s):
    return [s.nfin << m - s.m[-1] for m in s.m]


def read_proof(s):
    """costs.read_proof, for any format."""
    e, lookups, words, elements = s.f.e, s.calls(), 2**(s.nb + s.f.w), 2**16
    for l, ((k, d, t, _), dim) in enumerate(zip(s.levels, dims(s))):
        n, m = t << d, (dim - 1).bit_length()
        lookups += n * (ceil(s.leaf_words(l) / s.f.step) + 1)
        words += e * ceil(n / 2**m) * costs.fft(m)
        if l == 0:
            words += n * (s.hiding * (s.rows + e) * s.f.salt + e * s.rows) + costs.interpolate(n, dim, s.rows)
            elements += n * s.hiding
        else:
            words += costs.interpolate(n, dim, s.leaf_words(l))
            elements += n << k
    return lookups, words, elements


def extraction(s, table):
    """One item: its proof, 2^14 calls for verifiers, statements and paths, and the claims of one child."""
    lookups, words, elements = read_proof(s)
    if not s.hiding:
        elements += 2**16 + sum(map(table.evaluate, (table.block, table.largest, table.all)))
    return units(lookups + 2**14, words, elements, s.f.e)


def proving(s, table, accumulators=0):
    """One run of the prover, by the steps of the proof system, with its final check."""
    f, e, z = s.f, s.f.e, s.hiding
    n0, dim = s.levels[0][2] << s.levels[0][1], dims(s)
    trace = dim[0] << s.levels[0][0]  # words of the trace
    calls = s.prover_calls() + s.calls() + s.room()
    calls += z * (f.salt * n0 + e * dim[0] + 2**f.zone * s.rows) / 4  # randomness, four words to a call
    words = z * n0 * (s.rows + e) * f.salt  # coset coding
    elements = table.evaluate(table.block) + table.evaluate(table.largest)
    for l, (_, d, t, _) in enumerate(s.levels):
        rows = s.rows + z * e if l == 0 else s.leaf_words(l)
        words += rows * (t << d) * s.m[l] / 2 + (1 + e) * t * dim[l]  # encoding; the weights of the queries
        elements += 6 * dim[l]  # the weight of zeta, and the rounds that follow
    # For each word of the trace. An addition of a field element under a bit takes 256 e gates with its accesses.
    gates = 3 * 64 * 512 + 64 * 2**8 + UNIT  # step 1: three tables at 64 more points of GF(2^8), and products
    gates += 256 * e * (512 + 3 * 64 + 2 * 64)  # steps 1, 2, 4 and 7: weighted sums of bits
    gates += 2 * (64 * e)**2  # step 7: one linear map over GF(2)
    elements += trace * (2 + 9 + 2 + 4)  # tables of eq; step 2 and its lanes; step 8
    if not z:  # the fold: one pass over M for each accumulator, and three more
        elements += (accumulators + 3) * table.evaluate(table.all)
    return units(calls, words, elements, e, trace * gates)


if __name__ == "__main__":
    print(f"Gates: product of words {WORD}, unit {UNIT}")
    for c in costs.registry()[1:]:  # the count for any format agrees with costs.py at P1
        s = next(s for s in REGISTRY if (s.nb, s.nfin, [list(v) for v in s.levels]) == (c.nb, c.dims[-1], c.levels))
        assert read_proof(s)[:2] == costs.read_proof(c)[:2] and read_proof(s)[2] >= costs.read_proof(c)[2]
    dearest = lambda f: max(REGISTRY, key=lambda s: s.hiding * f(s, Table(P1)))
    assert dearest(proving) in P1 and dearest(extraction) in P1  # no other wallet shape costs more
    for shapes in (P1, P2, WIDE):
        table = Table(shapes)
        print(f"\n{shapes[0].f.name}: 2^{log2(table.all):.1f} entries of M; log2 of the units to prove, and to extract")
        prove = {s.name: proving(s, table, 8 if "merge" in s.name else 2) for s in shapes}
        for s in shapes:
            print(f"  {s.name:14} {log2(prove[s.name]):5.1f} {log2(extraction(s, table)):5.1f}")
        wallet = max(v for k, v in prove.items() if "wallet" in k)
        merge = max(v for k, v in prove.items() if "merge" in k)
        # Merges of 16 and then of 8, or of 8 throughout if the largest wallet proof needs that.
        share = merge / (7 if shapes is P2 else 14)
        # A century of blocks, each with 2^8 pairs and four proofs of the dearest kind.
        blocks = 2**25.4 * (2**8 * prove["pair"] + 4 * max(prove.values()))
        print(f"  per part: wallet proof {log2(wallet):.1f}, merges {log2(share):.1f},"
              f" blocks {log2(blocks / 2**40):.1f}, in all {log2(wallet + share + blocks / 2**40):.1f}")
