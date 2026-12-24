"""Products, levels and bytes of the seedless form at 25 parties with eight corrupt, beside the signer on checked seeds (proofs/stateless-dealing.md, "What they cost").

Run:  python3 stateless_dealing_costs.py

Each step runs in the clear, is compared with its plain result, and counts its products. The text fixes the parts of a slot and not their wiring, so two wirings run, with rippling adders
and with prefix adders after the tree of full adders. Comparisons are those of specs/exact-circuit.md, and two of them share only the products of neighbouring bits. Neither count is a least one.
Bytes are those that one party sends for dealings, openings, tests and checks, at 23 bits an element and the pass rate of each form. Headers are left out, and tags are given apart.
The script also gives the share of stock signatures in the narrowed box, and the distance of rounded uniform residues from uniform values.
"""
from scipy.stats import binom

from _dealing_costs import *

P, BETA, BOX, TRIALS = (Q - 1) // 8, 196, 523579, 20000
G1, G2, rng = 2 ** 19, (Q - 1) // 32, np.random.default_rng(1)


def add(box, bits):
    """The sum bit and the carry of up to three bits."""
    if len(bits) < 2:
        return bits[0], None
    ab = box.mul(*bits[:2])
    t = bits[0] + bits[1] - 2 * ab
    if len(bits) == 2:
        return t, ab
    tc = box.mul(t, bits[2])
    return t + bits[2] - 2 * tc, ab + tc


def ripple(box, columns, width, total):
    """The bits of a number below 2^width. The top bit is linear in the others and the number."""
    out, carry = [], None
    for c in columns[:width - 1]:
        bit, carry = add(box, c + [carry] * (carry is not None))
        out.append(bit)
    return out + [(total - number(out)) * pow(2, 1 - width, Q)]


def prefix(box, columns, width, total):
    """The same, with carries from a tree of pairs (generate, propagate). None stands for a public zero."""
    columns = columns[:width - 1]
    p, g = map(list, zip(*(add(box, c) for c in columns)))
    first, d = p[:], 1
    while d < len(columns) - 1:
        for i in reversed(range(len(columns) - 1)):
            j = i // d * d - 1
            if i // d % 2:
                if g[j] is not None:
                    g[i] = box.mul(p[i], g[j]) + (g[i] or 0)
                if i >= 2 * d:
                    p[i] = box.mul(p[i], p[j])
        d *= 2
    out = first[:1] + [add(box, [x] + [c] * (c is not None))[0] for x, c in zip(first[1:], g)]
    return out + [(total - number(out)) * pow(2, 1 - width, Q)]


def slot(box, dealt, adder, top=9):
    """The sum of nine dealt numbers of 23 bits modulo q, its bits, the products of neighbouring bits, and the products of each part."""
    columns, marks = [[V(x >> i & 1) for x in dealt] for i in range(23)], [box.products]
    total = sum(number(bits) for bits in zip(*columns))
    while max(map(len, columns)) > 2:
        new = [[] for _ in range(len(columns) + 1)]
        for i, c in enumerate(columns):
            for j in range(0, len(c) - 2, 3):
                bit, carry = add(box, c[j:j + 3])
                new[i].append(bit), new[i + 1].append(carry)
            new[i] += c[len(c) // 3 * 3:]
        columns = [c for c in new if c]
    marks.append(box.products)
    wide = adder(box, columns, 27, total)
    marks.append(box.products)
    pairs = box.pairs(wide)
    above = [1] + [box.compare(wide, pairs, k * Q) for k in range(1, top + 1)] + [0]
    marks.append(box.products)
    less = [[k for k in range(1, top + 1) if -k * Q >> i & 1] for i in range(22)]      # the bits of -kq, which are linear in the comparisons
    bits = adder(box, [[wide[i]] + [sum(above[k] - above[k + 1] for k in ks)] * bool(ks) for i, ks in enumerate(less)], 23, total)
    marks.append(box.products)
    return total, bits, box.pairs(bits), np.diff(marks)


def dealing(n=TRIALS):
    """One honest value below q and eight of any 23 bits. The first trials take the largest values, zeros, and sums next to each multiple of q."""
    x = np.vstack([rng.integers(0, Q, n), rng.integers(0, 2 ** 23, (8, n))])
    x[:, 0], x[:, 1], x[0, 0] = 2 ** 23 - 1, 0, Q - 1
    for j, want in enumerate(k * Q + d for k in range(1, 10) for d in (-1, 0, 1)):
        x[:, 2 + j] = want // 9
        x[1, 2 + j] += want % 9
        x[1:, 2 + j] += (x[0, 2 + j] - (Q - 1) + 7).clip(0) // 8      # the honest value stays below q
        x[0, 2 + j] = want - x[1:, 2 + j].sum()
    return x


def nonce(box, zeta, R, b, pairs, zero=True):
    z1 = V(zeta - 1)
    D = (z1 - R).v
    carry, b0 = box.compare(b, pairs, Q - 1 - D, equal=True)
    x, y, w = box.mul(b[0], b[2]), box.mul(b[1], b[2]), box.mul(pairs[0], b[2])
    low, high = [1 - b[0] - b[1] + pairs[0], b[0] - pairs[0], b[1] - pairs[0], pairs[0]], [b[2] - x - y + w, x - w, y - w, w]
    one = [u - v for u, v in zip(low, high)] + high
    g0, g1 = (sum(u * ((D + v - c) % 8) for v, u in enumerate(one)) for c in (0, 1))
    return (z1 - g0 - box.mul(carry, g1 - g0) + b0 * zero) * pow(8, -1, Q)


def rounding(box, s, R, b, pairs, borrow=16):
    D = (V(s) - R).v
    wrap = box.compare(b, pairs, Q - D)
    E = number(b[:4]) - wrap + borrow * box.mul(wrap, box.mul(1 - b[0] - b[1] + pairs[0], 1 - b[2] - b[3] + pairs[1]))
    return E + D % 16


def arcs(box, v, R, b, pairs, ends, shift=0):
    """[x <= v < y] for neighbouring ends, by the rule of Table C."""
    th = [(x - (V(v) - R).v + shift) % Q for x in ends]
    ge = [box.compare(b, pairs, t) for t in th]
    return sum((ge[i] - ge[i + 1] + 1 * (th[i] > th[i + 1])) * (i + 1) for i in range(len(ends) - 1))


def run(adder, step, value, plain, *args, **fault):
    """Products with the slot, levels, and the trials on which the step misses its plain result."""
    box = Box()
    R, b, pairs, _ = slot(box, dealing(), adder)
    got = step(box, value, R, b, pairs, *args, **fault)
    return box.products, got.level, int((plain(got.v) != plain(value, True)).sum())


edge = lambda *v: np.append(np.resize(np.array(v) % Q, 2000), rng.integers(0, Q, TRIALS - 2000))
a, z, lo, hi, g = 16 * (BETA + 1), Q - 16 * (BETA + 1), 8 * (P // 2 - BOX) + 1, 8 * (P // 2 + BOX) + 9, rng.integers(16 * (BETA + 1), 40000, TRIALS)
where = lambda *ends: lambda v, plain=False: sum((x <= v) * (v < y) * (i + 1) for i, (x, y) in enumerate(zip(ends, ends[1:]))) if plain else v
steps = (("nonce", L, nonce, edge(0, 1, 8, 9, -1), lambda v, plain=False: P * v // Q if plain else v, (), dict(zero=False)),
         ("rounding", K, rounding, edge(0, 15, 16, -1), lambda v, plain=False: v % 16, (), dict(borrow=0)),
         ("low part", K, arcs, edge(a - 1, a, z - 1, z), where(a, g, z), ([a, g, z],), dict(shift=1)),
         ("arc", L, arcs, edge(lo - 1, lo, hi - 1, hi), where(lo, hi), ([lo, hi],), dict(shift=1)))
x, form = dealing(), {}
for adder in (ripple, prefix):
    print(f"Adders: {adder.__name__}")
    wrong = lambda top: sum(int((b.v != (x.sum(0) % Q >> i & 1)).sum()) for i, b in enumerate(slot(Box(), x, adder, top)[1]))
    check(f"a slot gives the bits of the sum modulo q on {TRIALS:,} dealings", wrong(9) == 0 and x[0].max() < Q and x.max() < 2 ** 23, wrong(8) == 0)
    _, bits, _, parts = slot(Box(), x, adder)
    print(f"a slot: {parts[0] // 2} full adders ({parts[0]} products), final adder {parts[1]}, comparisons {parts[2]}, subtraction {parts[3]}; {parts.sum()} products in {max(b.level for b in bits)} levels")
    count = {}
    for name, n, step, value, plain, args, fault in steps:
        products, levels, missed = run(adder, step, value, plain, *args)
        check(f"{name}: {products - parts.sum()} products beside the slot, {levels} levels with it, {missed} of {TRIALS:,} results wrong", missed == 0, run(adder, step, value, plain, *args, **fault)[2] == 0)
        count[name] = n, products, levels
    slots, products = sum(n for n, _, _ in count.values()), sum(n * p for n, p, _ in count.values())
    levels = count["nonce"][2] + count["rounding"][2] + max(count["low part"][2], count["arc"][2])
    rounds = 3 * 2 + 2 * levels + 4 * 2 + 3      # Table 1: dealings of slots, levels, checks, and E, verdicts and z
    form[adder.__name__] = products, levels, rounds
    print(f"an attempt: {slots:,} slots, {slots * 9 * 23:,} dealt bits, {products:,} products ({products / GYRE['total']:.0f} times the Gyre circuit; the full adders alone {slots * parts[0] / GYRE['total']:.0f} times), "
          f"{levels} levels, {rounds} rounds\n")

arc, low, stock = (8 * (2 * BOX + 1) / Q) ** L, (16 * (2 * (G2 - BETA) - 1) / Q) ** K, ((2 * BOX + 1) / (2 * (G1 - BETA) - 1)) ** L
rate = arc * low * (1 - HINTS)
print(f"an attempt passes with chance {arc:.4f} x {low:.4f} x {1 - HINTS:.4f} = {rate:.4f}; {100 * stock:.1f}% of stock signatures lie in the box, so {1 / stock:.2f} calls give one")


def apart(queries):
    """The other values are equally likely on both sides, so the count of the lowest value gives the whole distance. A query gives 256 values."""
    k = np.arange(512 * queries // P + 1000)
    return abs(binom.pmf(k, 256 * queries, 9 / Q) - binom.pmf(k, 256 * queries, 1 / P)).sum() / 2


print("rounded uniform residues lie " + ", ".join(f"{apart(2 ** e):.2f}" for e in (16, 19, 22)) + " from uniform values on 2^16, 2^19 and 2^22 queries"
      f" (the lowest value comes {2 ** 27 * 9 / Q:.0f} times in place of {2 ** 27 / P:.0f} on 2^19)")

measured = next(r["value"] for r in map(json.loads, (HERE / "../../../benchmarks/rows/gyre.jsonl").read_text().splitlines())
                if r["what"] == "bytes-attempt" and r["setting"] == {"t": 17, "n": 25, "f": 8, "batch": 32, "at once": 1})
ahead = lambda mask: (GYRE["total"] * (mask + PART) + K * PLAIN) * 23 / 8
check(f"these unit costs give majority Gyre {ahead(MASK) / 1e3:.0f} kB for an attempt, within 1% of its row ({measured / 1e3:.0f} kB); the control deals with no streams", abs(ahead(MASK) / measured - 1) < 0.01,
      abs(ahead((N - 1) / (N - F)) / measured - 1) < 0.01)
print(f"checked seeds: {SEEDED * 23 / 8 / 1e3:.0f} kB for an attempt, or {(SEEDED + K - 308) * 23 / 8 / 1e3:.0f} with one digit of E to an element")
dealt, plain = slots * 9 * 23, slots - (-K // 14) - (-L // 22)
rest = dealt * CHOSEN + plain * PLAIN + 308 + 3 * (LEVEL + CHECK / 2) + 4 * CHECK      # a dealing of slots has a test of degrees and a test of bits
print(HEAD)
row("checked seeds", SEEDED, 640, GYRE["accept"])
for name, (products, levels, rounds) in form.items():
    row(f"seedless form, {name} adders", products * (MASK + PART) + levels * LEVEL + rest, L, rate)
    row("  tags, beside these", 0, 0, rate, (rounds - 2) * (N - 1) * 32)      # verdicts and z carry none
row("dealt bits and the tree of full adders alone", dealt * CHOSEN + slots * parts[0] * (MASK + PART), 0, rate)
sys.exit(bool(bad))
