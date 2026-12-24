"""Silent squares: bytes of the set-up, of helpers from transfers and of a signature, and the statistical terms.

Run: python3 silent_squares_costs.py

MB = 10^6 bytes, sent by one party, as a mean over both directions of a pair. Seeds have 256 bits, and a correlated transfer
costs 32 bits. A tree for one digit of 8 bits takes eight words and eight transfers. Steps are those of silent squares, and the
long prime is that of ideas/test-hidden/joined-scalar-test.md. Part 5 runs the gates of the Gyre circuit (specs/gyre.md, A.3 to A.7) on the gadgets of step 5
and counts lanes and openings. Its first two forms change two gadgets to suit the engine and compute the same values. The test of a slot multiplies its
two sums first and then the square of the scale. The rounding takes the digit as the low bits of R plus fresh bits modulo 2, and runs the comparison and
the borrow as chains of products of bits. The first form also takes masks of plain bits. It is a count on a sketch: no layout of rows and columns is drawn.
"""
import re
from math import ceil, comb, log2, sqrt
from pathlib import Path

import numpy as np

q = 8380417
FIELDS = {"q": dict(p=q, bits=23, t=33, leaf=8, tag=6, final=7, seed=12, test=10, plans=(126976, 380928, 1396736)),
          "P": dict(p=15 * 2**17 * q + 1, bits=44, t=32, leaf=4, tag=3, final=4, seed=6, test=5, plans=(122880, 327680, 983040)),
          "long": dict(p=105 * 2**17 * q + 1, bits=47, t=32, leaf=4, tag=3, final=4, seed=6, test=5, plans=(105 * 2**16,))}
WORD, TRANSFER, BASE_TRANSFERS, COLUMNS = 256, 32, 0.8, 283
TREE = 8 * (WORD + TRANSFER) / 8
failed = []


def check(what, ok):
    print(("pass  " if ok else "FAIL  ") + what)
    if not ok:
        failed.append(what)


def shown(x):
    return f"{x:.1f}" if x < 9.95 else f"{x:.0f}"


digits = lambda f, values: ceil((values * log2(f["p"]) + 256) / 8)
mask = lambda f: f["tag"] * ceil(f["bits"] / 8) * f["bits"] / 8  # one correction for each digit of the verifier's key


def products(f, values, vector, pads=1, tagged=True):
    """Bytes of a pair for one encoding of some values against one vector: trees, corrections, pads and the opened values."""
    pad = pads * f["final"]
    return digits(f, values) * (TREE + (vector + pad) * f["bits"] / 8) + pad * (mask(f) * tagged + f["bits"] / 8) + values * f["bits"] / 8 + 96


tree_levels = lambda n, leaf: ceil(log2(2 * n / leaf))  # a point function on 2n places, with leaf places at each leaf


def point_function(f, n):
    """Bits for one point function of the light set-up, with its payload product on plain digits."""
    b, leaf, g = f["bits"], f["leaf"], ceil(log2(n))
    levels = tree_levels(n, leaf)
    return (levels + 2) * WORD + levels + 2 + (3 * leaf - 1) * b + ceil(b / 8) * b / 2 + 3 * g + (levels + int(log2(leaf)) + 1 + g) * TRANSFER


def light(f, n):
    """MB for each partner in the light set-up: point functions, trees for the digits of payloads, and trees for tags."""
    w, g = 4 * f["t"], ceil(log2(n))
    return (w * w * point_function(f, n) / 8 + w * ceil(f["bits"] / 8) * TREE / 2 + 3 * w * (g * (WORD + TRANSFER) / 8 + 3 * f["tag"] * f["bits"] / 8 + mask(f))) / 1e6


def places(f, joint=True, pads=1):
    """MB more for each partner in the set-up that leaks places alone, by step."""
    w, leaf, b = 4 * f["t"], f["leaf"], f["bits"]
    plain = w * ceil(b / 8) * (w * b / 8 + TREE) / 2
    return {"check lane": w * w * (log2(leaf) + 2) * leaf * b / 8e6,
            "step 2": ((products(f, w, w) if joint else w * products(f, 1, w)) / 2 - plain) / 1e6,
            "step 5": 3 * w * leaf * (mask(f) + b / 8) / 1e6,
            "step 6": (leaf * products(f, leaf, w * leaf, pads) + 2 * products(f, leaf, w * leaf, pads, False) + 2 * w * (leaf + 1) * leaf * b / 8) / 1e6}


def helpers(f, s, columns=None, form="whole"):
    """MB for each partner for the helpers of one point test over a field of degree s."""
    t = columns or f["t"]
    if form == "residues":  # 2s - 1 helpers in F_p for each column and those of the key test, one product for each point
        m = t * (2 * s - 1) + 2 * (2 * f["tag"] - 1) + f["seed"]
        return (2 * m - 1) * digits(f, 1) * (TREE + 4 * f["bits"] / 8) / 2e6
    made = products(f, (t + 1) * s, (t + 1) * s) if form == "whole" else (2 * t + 1) * products(f, s, s)
    return (made / 2 + (3 * t + 2) * s * mask(f)) / 1e6


def proof(f, n):
    """MB for the hash form, and the symbols of a row: opened columns with salts and ten nodes each, two rows and two values."""
    s, b = f["final"], f["bits"]
    run = round(sqrt(COLUMNS * 3 * n * s / (s + f["test"])))
    rows = ceil(3 * n / run) * s + s + f["test"]
    return (COLUMNS * (rows * b + 11 * 512) + ((run + COLUMNS) * (s + f["test"]) + 2 * s) * b) / 8e6, run + COLUMNS


L, K, SPARE = 1280, 1536, 14
GYRE = (Path(__file__).resolve().parent.parent / "gyre" / "circuit.out").read_text()
listed = lambda name: float(re.search('"%s": ([0-9.]+)' % name, GYRE).group(1))
COLUMNS_RUN, HALF = 2**14, (q + 1) // 2


class Value:
    """A shared value on many columns, with the squares of lanes that it holds."""

    def __init__(x, v, squares=()):
        x.v, x.squares = v % q, frozenset(squares)

    def __add__(x, y):
        return Value(x.v + y.v, x.squares | y.squares) if isinstance(y, Value) else Value(x.v + y, x.squares)

    def __mul__(x, public):
        return Value(x.v * (public % q), x.squares)

    __radd__, __rmul__, __array_ufunc__ = __add__, __mul__, None
    __sub__, __rsub__ = lambda x, y: x + y * -1, lambda x, y: x * -1 + y


class Box:
    """The gadgets of step 5. An opening may hold one square, or the difference of two from a product of values, and tags then cover it.
    Each further one is first bound under a mask, at one more opening."""

    def __init__(box, size=COLUMNS_RUN):
        box.size, box.rng, box.lanes, box.opens, box.made, box.covered = size, np.random.default_rng(1), 0, 0, 0, set()

    def lane(box):
        box.lanes += 1
        return box.rng.integers(1, q, box.size)

    def square_in(box, v):
        box.made += 1
        return Value(v, [box.made])

    def open(box, x):
        loose = x.squares - box.covered
        box.opens, box.covered = box.opens + max(1, len(loose)), box.covered | loose
        return x.v

    def bit(box):
        box.lane()
        box.opens += 1
        return Value(box.rng.integers(0, 2, box.size))

    def scale(box):
        a = box.lane()
        return Value(a), box.square_in(a * a)

    def of_bits(box, x, y):
        nu = box.lane()
        d = box.open(x + y - nu)
        return box.square_in((d * d + 2 * d * nu + nu * nu - d - nu) % q * HALF)

    def square(box, x):
        nu = box.lane()
        d = box.open(x - nu)
        return box.square_in(d * d + 2 * d * nu + nu * nu)

    def of_values(box, x, y):
        nu, mu = box.lane(), box.lane()
        s, t = box.open(x - nu - mu), box.open(y - nu + mu)      # the sum and the difference of the two openings of step 5
        d, e = (s + t) * HALF % q, (s - t) % q * HALF % q
        return box.square_in(d * d + 2 * d * nu + nu * nu - e * e - 2 * e * mu - mu * mu)


number = lambda bits: sum(x * 2**i for i, x in enumerate(bits))


def power(x, e):
    out = np.ones_like(x)
    for bit in bin(e)[2:]:
        out = out * out % q * (x if bit == "1" else 1) % q
    return out


def slot(box, written, first=296):
    """The bits of a slot, and whether its test keeps exactly the numbers under q."""
    b = [box.bit() for _ in range(23)]
    high = sum(b[13:])
    sums = first + high, 941781 + high + 13 - sum(b[:13])
    a, a2 = box.scale()
    shown = box.open(box.of_values(box.of_values(a, sums[0]), box.of_values(a, sums[1])) if written else box.of_values(a2, box.of_values(*sums)))
    below = sum(x.v << i for i, x in enumerate(b)) < q
    return b, bool(((power(shown, q // 2) == q - 1) == below).all() and not below.all()), below


def trit(box):
    box.open(box.of_values(*box.scale()))


def rounding(box, b, written, start=0):
    """Whether the digit E is that of A.6 on each column, for the slot b. It opens D, and binds x and E under stored tags."""
    if written:
        u = [box.bit() for _ in range(4)]
        same = [None] + [1 - u[i] - b[i] + 2 * box.of_bits(u[i], b[i]) for i in (1, 2, 3)]
        pairs = [box.of_bits(b[2 * j + 10], b[2 * j + 9]) for j in range(7)]
    else:
        r = [box.bit() for _ in range(4)]
        both = [box.of_bits(r[i], b[i]) for i in range(4)]
        u = [b[i] + r[i] - 2 * both[i] for i in range(4)]
    x = 16 * Value(box.rng.integers(0, q, box.size)) + number(u)
    theta = (q - box.open(x - number(b))) >> 8
    if written:
        def test(j, holds):      # linear in 1, the two bits and their product
            f = [holds(e, theta >> 2 * j + 1 & 3).astype(np.int64) for e in range(4)]
            return f[0] + b[2 * j + 9] * (f[1] - f[0]) + b[2 * j + 10] * (f[2] - f[0]) + pairs[j] * (f[3] - f[2] - f[1] + f[0])
        gt, eq = [test(j, np.greater) for j in range(7)], [test(j, np.equal) for j in range(7)]
        wrap = gt[0] + box.of_bits(eq[0], b[8] * (theta & 1) + (1 - (theta & 1)))
        joined = [(gt[j] + box.of_bits(eq[j], gt[j - 1]), box.of_bits(eq[j], eq[j - 1])) for j in (4, 6)]
        for above, equal in [(gt[1], eq[1]), (gt[2], eq[2])] + joined:
            wrap = above + box.of_bits(equal, wrap)
        sign = b[0] - u[0]
        for i in (1, 2, 3):
            sign = b[i] - u[i] + box.of_values(same[i], sign)
        s2 = box.square(sign)
        carry = (s2 + sign) * 8 + 16 * box.of_bits(1 - s2, 1 - wrap)
    else:
        wrap = b[8 + start] * (theta >> start & 1) + (1 - (theta >> start & 1))
        for i in range(start + 1, 15):
            one, product = theta >> i & 1, box.of_bits(b[8 + i], wrap)
            wrap = product * one + (b[8 + i] + wrap - product) * (1 - one)
        borrow = 1 - wrap
        for i in range(4):
            borrow = both[i] + box.of_bits(1 - r[i], borrow)
        carry = 16 * borrow
    digit, _ = box.open(number(u) - number(b[:4]) + wrap + carry), box.open(x)
    big = sum(v.v << i for i, v in enumerate(b))
    return digit == (number(u).v - big % 16 + (big >= theta << 8) - 1) % 16 + 1


def cost(run):
    box = Box(1)
    run(box)
    return np.array([box.lanes, box.opens])


def form(written, bits, trits, window):
    """Lanes and openings of an attempt, by part. The nonce holds its slots, the binding of xi and all spare values."""
    one, each = cost(lambda box: slot(box, written)), cost(trit) * trits
    parts = {"nonce": (L + SPARE) * one + [3, 3 + L] + 3 * cost(trit) * (trits > 0), "masks": L * (bits[0] + each) + K * (bits[1] + each),
             "rounding": K * cost(lambda box: rounding(box, slot(box, written)[0], written))}
    lanes, opens = map(int, sum(parts.values()))
    return dict(parts=parts, lanes=lanes, opens=opens, **{"pass": (1 - 16 * 196 / q) ** L * (16 * window / q) ** K * listed("hints")})


MASKS = {"masks of 9 and 4 bits": form(False, (9, 4), 0, 261684 + 261682 + 1), "masks from trits": form(False, (6, 1), 2, 261683 + 261682 + 1),
         "masks from trits, A.3 and A.6 as written": form(True, (6, 1), 2, 261683 + 261682 + 1)}
# Step 7, once a batch: 512 products in the field of tags, each at 11 points on two lanes; they are bound, and the three loads open.
LOAD = 512 * 11 * 2, 512 * 11 * 2 + 512 * 6 + (L + K) + 6 + 512 * 6


def batch(n, T, heavy=True, masks="masks of 9 and 4 bits"):
    """MB for a later signature, for the part of it after the message, and for a first signature, the signatures of a batch, and the bytes of a lane before openings."""
    c, f = MASKS[masks], FIELDS["q"]
    b, t = f["bits"], f["t"]
    kept = t * (2 * f["final"] - 1) + (0 if heavy else t * (2 * f["seed"] - 1)) + 2 * (2 * f["tag"] - 1)
    room = n * t - kept - LOAD[0]
    attempts = room // c["lanes"]
    seeds = light(f, n) + (sum(places(f).values()) if heavy else (t + 2) * f["seed"] * mask(f) / 1e6)  # the light set-up takes masks for its seed check
    whole = (attempts * c["opens"] + LOAD[1] + room % c["lanes"] + 3 * kept) * b / 8e6 + proof(f, n)[0] + (T - 1) * seeds
    start = BASE_TRANSFERS + helpers(f, f["final"]) + (0 if heavy else helpers(f, f["seed"]))
    online = (((308 + L + K) * b / 8 + 2 * 48 * (T - 1)) / c["pass"] + 640 * b / 8) / 1e6  # E, psi and psi' with a hash of tags for each partner, then m
    return whole / attempts / c["pass"] + online, online, whole + (T - 1) * start + online, attempts * c["pass"], (1e6 * whole / attempts - c["opens"] * b / 8) / c["lanes"]


print("1. Control on a published figure: the passive set-up of Boyle et al. (ePrint 2022/1035, Table 3) at weight 64, four polynomials and length 2^20")
published = lambda extra: 64 * 64 * (2 * 16 + 259 * (tree_levels(2**20 // 16, 1) + extra) + 7 * 128) / 8e6
check(f"a recount by hand on this script's number of levels gives {published(1):.2f} MB, as printed there, and misses it with one level fewer", abs(published(1) - 2.86) < 0.005 < 0.1 < abs(published(0) - 2.86))

print("\n2. The ties of step 6")
for name, f in FIELDS.items():
    w, leaf, tag = 4 * f["t"], f["leaf"], f["final"]
    rows, size = 16 * tag, round(w / leaf)
    search = log2(comb(w, rows - 1)) - log2(comb(w - size, rows - 1 - size))
    one, each = (places(f, pads=k)["step 6"] - places(f, pads=0)["step 6"] for k in (1, leaf))
    print(f"   {name}: under a weight for each point the sum has {leaf * tag} coordinates and one pad hides {tag}; {ceil(w / tag)} partners solve by linear algebra,"
          f" 16 by 2^{search:.0f} solves if one list of weights serves all k")
    print(f"      pads take {1e3 * one:.0f} kB under a weight for each coordinate, or {1e3 * each:.0f} kB with a pad for each coordinate;"
          f" the masks of step 5 take {1e3 * places(f)['step 5']:.0f} kB, in each plan")

print("\n3. The set-up that leaks places alone, MB more for each partner")
for name, f in FIELDS.items():
    parts = places(f)
    print(f"   {name}: " + ", ".join(f"{k} {v:.2f}" for k, v in parts.items()) + f"; in all {sum(parts.values()):.2f};"
          f" step 2 has {digits(f, 4 * f['t'])} digits, and takes {places(f, joint=False)['step 2']:.2f} with an encoding for each point")
    print("      seeds by plan, light and with this set-up: " + "; ".join(f"{light(f, n):.1f}, {light(f, n) + sum(parts.values()):.1f}" for n in f["plans"]))

print("\n4. Helpers from transfers, MB for each partner")
for name, f in FIELDS.items():
    print(f"   {name}: final check {helpers(f, f['final']):.2f} ({digits(f, (f['t'] + 1) * f['final'])} digits), seed check {helpers(f, f['seed']):.2f};"
          f" final check with one product for each point {helpers(f, f['final'], form='point'):.2f}, on helpers in F_p {helpers(f, f['final'], form='residues'):.2f}")
print(f"   P with a seed check of degree 7: {helpers(FIELDS['P'], 7):.2f}")
spare = lambda f, s, encoded: 8 * digits(f, encoded) - (f["t"] + 1) * s * log2(f["p"])
cases = [(name, s) for name in ("q", "P") for s in (FIELDS[name]["final"], FIELDS[name]["seed"])] + [("P", 7)]
short = [spare(FIELDS[name], s, 4 * FIELDS[name]["t"]) for name, s in cases]
print("   spare bits on the length that serves the payloads: " + ", ".join(f"{name}, degree {s}: {x:.0f}" for (name, s), x in zip(cases, short)))
fix = [ceil(1 / (1 - 8 * digits(FIELDS["q"], 132) / (34 * s * log2(q)))) for s in (7, 12)]
print(f"   on that length the corrections toward {fix[0]} partners fix the values for q ({fix[1]} at degree 12), by a count of bits")
check("a length for all coordinates leaves 256 spare bits, as digits() is defined; control: the length for the payloads leaves under 128 in each case",
      all(spare(FIELDS[name], s, (FIELDS[name]["t"] + 1) * s) >= 256 for name, s in cases) and max(short) < 128)
long = FIELDS["long"]
print(f"   on the long prime, 16 partners: {16 * helpers(long, 4):.1f} MB for 32 columns, {16 * helpers(long, 4, 16):.1f} for 16 and {16 * helpers(long, 4, 8):.1f} for eight")
check("whole helpers take under half a megabyte for the final check, and helpers in F_p over five times as much",
      all(5 * helpers(f, f["final"]) < helpers(f, f["final"], form="residues") and helpers(f, f["final"]) < 0.5 for f in FIELDS.values()))

print("\n5. The Gyre circuit: MB for a later signature at T = 2, 3, 5, 7, 17, 67, and for a first one")
check(f"both tests of a slot keep exactly the numbers under q, on {COLUMNS_RUN:,} columns; control: another constant does not",
      all(slot(Box(), written)[1] for written in (False, True)) and not slot(Box(), False, 297)[1])


def right(written, start=0):
    box = Box()
    b, _, below = slot(box, written)
    return rounding(box, b, written, start)[below].all()


check("both roundings give the digit E of A.6 on each kept column; control: a chain that starts one bit higher does not", right(False) and right(True) and not right(False, 1))
written = MASKS["masks from trits, A.3 and A.6 as written"]["lanes"]
check(f"the {written:,} lanes as written are the {listed('total'):,.0f} values of ../gyre/circuit.out, four more for each slot, one for each trit and three for each digit;"
      " control: the form with chains misses it", written == listed("total") + 4 * (L + K + SPARE) + 2 * (L + K) + 3 + 3 * K != MASKS["masks from trits"]["lanes"])
check("the pass rate on masks from trits is that of ../gyre/circuit.out; control: the windows alone miss it",
      abs(MASKS["masks from trits"]["pass"] - listed("accept")) < 1e-4 < abs(listed("windows") - listed("accept")))
TS = (2, 3, 5, 7, 17, 67)
for masks, c in MASKS.items():
    print(f"   {masks}: {c['lanes']:,} lanes and {c['opens']:,} openings an attempt, pass rate {c['pass']:.4f}; openings alone take {c['opens'] * 23 / 8e6 / c['pass']:.2f} MB a signature")
    for n, label in ((1396736, "long"), (126976, "short")):
        for heavy in (True, False):
            print(f"      {label} batch{'' if heavy else ', light set-up'}, {shown(batch(n, 3, heavy, masks)[3])} signatures: " + ", ".join(f"{batch(n, T, heavy, masks)[0]:.2f}" for T in TS))
    print("      of these after the message: " + ", ".join(f"{batch(1396736, T, masks=masks)[1]:.3f}" for T in TS))
    for T in (3, 17):
        lane = batch(1396736, T, masks=masks)[4]
        print(f"      kB an attempt in the long batch at T = {T}: " + ", ".join(f"{part} {(x[0] * lane + x[1] * 23 / 8) / 1e3:.0f}" for part, x in c["parts"].items())
              + f"; a lane with one opening takes {lane + 23 / 8:.2f} bytes")
    for n, label in ((126976, "short"), (1396736, "long")):
        print(f"      first signature, {label} batch: " + ", ".join(f"{batch(n, T, masks=masks)[2]:.0f}" for T in TS))
print(f"   trits take {100 * (MASKS['masks from trits']['lanes'] / MASKS['masks of 9 and 4 bits']['lanes'] - 1):.1f}% more lanes; the load takes {LOAD[0]:,} lanes and {LOAD[1]:,} openings a batch")
for name, f in FIELDS.items():
    leaves = lambda n: (4 * f["t"]) ** 2 * 2 ** tree_levels(n, f["leaf"]) / (n * f["t"])
    print(f"   {name}: leaves of trees for products that a party expands for each lane and partner, by plan: " + ", ".join(f"{leaves(n):.0f}" for n in f["plans"]))

print("\n6. The hash form")
add = lambda *e: log2(sum(2.0 ** x for x in e))
miss = COLUMNS * log2(5 / 8)
gap = lambda f, n: log2(4 * proof(f, n)[1]) - f["test"] * log2(f["p"])
for name, f in FIELDS.items():
    k = [proof(f, n)[1] for n in f["plans"]]
    print(f"   {name}: MB " + ", ".join(f"{proof(f, n)[0]:.2f}" for n in f["plans"]) + f"; rows of {k} symbols; proximity gap {gap(f, f['plans'][-1]):.1f}")
check(f"(5/8)^283 is 2^{miss:.2f}, each gap lies under 2^-200, and the sum under 2^-191; control: 281 columns miss this",
      all(gap(f, n) < -200 and add(miss, gap(f, n)) < -191.8 for f in FIELDS.values() for n in f["plans"]) and 281 * log2(5 / 8) > -191)

print("\n7. Statistical terms for one batch at 100 signers, as powers of two")
encodings = lambda count: 0.5 * log2(count / 2) - 128
sums = {}
for name, f in FIELDS.items():
    lg, n, w, t = log2(f["p"]), f["plans"][-1], 4 * f["t"], f["t"]
    tied = digits(f, w) + (f["leaf"] + 2) * digits(f, f["leaf"]) + digits(f, (t + 1) * f["final"]) + digits(f, (t + 1) * f["seed"])
    ties, guess = log2(255 * 99 * tied) - f["final"] * lg, log2(2 * t) - f["final"] * lg
    final = add(log2(4 * n + 4 + proof(f, n)[1]) - f["final"] * lg, log2(10) - f["tag"] * lg, -191)
    vole = log2(99 * (255 * 18) ** 2 / 2) - f["final"] * lg  # one call toward each partner, on a key of 18 digits
    anchor = log2(99 * (w * n * n + w * w * n / 2)) - f["leaf"] * lg
    trees = log2(3 * w * 99 * n * n) - f["leaf"] * lg
    free = log2(99 * (255 * digits(f, f["leaf"])) ** 2) - f["final"] * lg  # two ties with no tags for each partner
    four = add(encodings(99 * (f["leaf"] + 4)), ties, free, guess, final, vole, trees, anchor, -135)
    seed = lambda s: 1 + (log2(4 * n + 2) - s * lg) / 2
    first = lambda s: add(seed(s), final, vole, encodings(99 * 2), ties, guess)
    print(f"   {name}: encodings {encodings(99 * (f['leaf'] + 4)):.1f}, ties {ties:.1f}, ties with no tags {free:.1f}, check of the helpers {guess:.1f}, trees for tags {trees:.1f},")
    print(f"      one list on the check lane {anchor:.1f} (a union over all pairs of candidates {log2(99 * (w * n) ** 2 / 2) - f['leaf'] * lg:.1f}),"
          f" check of the VOLE {vole:.1f}, final check and tags {final:.1f}; sum {four:.1f}")
    print(f"      light set-up {add(seed(f['seed']), final, vole):.1f}, with helpers from transfers {first(f['seed']):.2f}" + (f", and {first(7):.1f} at degree 7" if name == "P" else ""))
    more = (final + log2(100), ties + log2(100), guess + log2(100), vole + log2(100))
    parts = add(seed(f["seed"]), encodings(99 * 101), *more), add(trees, anchor, free, -135, encodings(99 * (f["leaf"] + 103)), *more)
    print(f"      the same in 100 parts {parts[0]:.1f}, and with the set-up that leaks places alone {parts[1]:.1f}")
    if name != "long":
        s = 7 if name == "P" else f["seed"]
        print(f"      2^60 batches on the light set-up with a seed check of degree {s}: {60 + first(s):.1f}, and {60 + add(seed(s), encodings(99 * 101), *more):.1f} in 100 parts")
    sums[name] = four, first(f["seed"]), ties, free, parts, vole, anchor
    print(f"      with helpers in F_p: a guess {-lg:.1f}, and the key after 2^{log2(1280) + 2 * lg:.0f} failed batches")
check("the sums stay under 2^-119 with the set-up that leaks places alone, and under 2^-124 and 2^-118 with the light set-up, first batches included",
      all(s[0] < -119 and s[2] < -134 and s[3] < -126 for s in sums.values()) and sums["q"][1] < -124 and sums["P"][1] < -118)
check("in 100 parts they stay under 2^-119, 2^-121 and 2^-118", all(s[4][1] < -119 for s in sums.values()) and sums["q"][4][0] < -121 and sums["P"][4][0] < -118)
check("the check of the VOLE stays under 2^-131 (2^-145 for P), and one list under 2^-129 (2^-122)",
      sums["q"][5] < -131 and sums["P"][5] < -145 and sums["q"][6] < -129 and sums["P"][6] < -122)
check("control: a union over all pairs of candidates on the check lane would break 2^-119 for P", log2(99 * (128 * 983040) ** 2 / 2) - 4 * log2(FIELDS["P"]["p"]) > -119)
check("control: ties on weights in the field of tags would break 2^-119 under this count", log2(255 * 99 * 1679) - 6 * log2(q) > -119)
print("\nall checks pass" if not failed else f"\n{len(failed)} checks FAIL")
raise SystemExit(bool(failed))
