"""Numbers for proofs/generic.md, section 5, and the estimates of the map: what the whole signer under threshold FHE sends if one answer holds many bits,
and what a bound of 8 corrupt parties among 25 changes.

Run:  python3 generic-answers.py              prints the figures and checks each printed one
      python3 generic-answers.py --controls   changes the model; each check must then fail

Symbols and formats are those of proofs/generic.md, sections 2 and 5, and section 1 repeats its 148 and 7 bits as the case
of one bit in a value. Section 2 runs a small GSW scheme with real NAND gates, far too small to be secure. Sections 3
and 4 count sets of answers and seeds, and run shared noise on seven parties. Section 5 lets fewer answers serve a value, or
one answer serve several values, and runs the second form at full size on values with planted noise. Nothing here is measured.
"""
import random
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, factorial, log2

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    return float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")


# ---- 1. Bits and bytes of a rounded answer that holds k output bits in each value ----
PARTIES, OUT_BITS = 25, 8 * 3309 + 1  # a signature and a failure flag
FLOOD = 160 if CONTROLS else 192
SLACK = 5 if CONTROLS else 1  # a step of P / 2^k must exceed twice the noise
BOUND = (2 * PARTIES) ** PARTIES  # the bound on N! times a Lagrange coefficient


def value_bits(k, named):
    """P / (2 B_sm) values remain after rounding."""
    return ceil(log2(2 ** (k + SLACK) * (PARTIES * (1 if named else BOUND) + 1)))


def answer_bytes(k, named):
    return ceil(OUT_BITS / k) * value_bits(k, named) / 8


def ratio_bits(k, named):
    """Bits of P / B' at the specification's B_sm, where ceil(L / k) values each move by at most k B'."""
    positions = ceil(OUT_BITS / k) * k
    if named:
        return ceil(log2(2 ** (k + 1) * (k + PARTIES * 2 * 2 ** FLOOD * PARTIES * positions)))
    return ceil(log2(2 ** (k + 1) * (factorial(PARTIES) ** 2 * k + PARTIES * BOUND * 2 * 2 ** FLOOD * PARTIES * positions * BOUND)))


print("1. A rounded answer at N = 25, by the bits k in one value")
for k in (1, 16, 64, 256, 1024):
    print(f"   k = {k}: any set {value_bits(k, False)} bits a value, {answer_bytes(k, False) / 1e3:.1f} kB, P/B' {ratio_bits(k, False)} bits; "
          f"named set {value_bits(k, True)} bits, {answer_bytes(k, True) / 1e3:.2f} kB, P/B' {ratio_bits(k, True)} bits")
check("one bit a value: 148 and 7 bits, 490 and 23 kB, as in the proof file",
      (value_bits(1, False), value_bits(1, True)) == (148, 7) and near(answer_bytes(1, False), 490e3, 2) and near(answer_bytes(1, True), 23e3, 2))
check("64 bits a value: 10.9 and 3.6 kB", near(answer_bytes(64, False), 10.9e3, 3) and near(answer_bytes(64, True), 3.6e3, 2))
check("256 bits a value: 5.24 and 3.41 kB", near(answer_bytes(256, False), 5.24e3, 3) and near(answer_bytes(256, True), 3.41e3, 3))
check("P/B' of 502, 565 and 757 bits for any set, and 219, 282 and 474 for a named one",
      [ratio_bits(k, False) for k in (1, 64, 256)] == [502, 565, 757] and [ratio_bits(k, True) for k in (1, 64, 256)] == [219, 282, 474])


# ---- 2. A toy run: eight NAND gates under GSW, packed into one value and decrypted by 3 of 5 ----
def coefficient(nodes, i, x):
    """The Lagrange coefficient of the node i at the point x."""
    v = Fraction(1)
    for j in nodes:
        if j != i:
            v *= Fraction(x - j, i - j)
    return v


def is_prime(p):
    return p % 2 == 1 and all(pow(a, p - 1, p) == 1 for a in (2, 3, 5, 7, 11, 13, 17, 19, 23))


def toy(named, parties=5, threshold=3, k=8, error=3, rows=3):
    """Gives the count of wrong decodings over all signer sets, and whether the simulator's shift stays within its bound."""
    rng, clear, bound = random.Random(7), factorial(parties), (2 * parties) ** parties
    factor, length = (1 if named else clear * clear), 100
    for _ in range(5):  # the noise bound reads the length of the modulus, and the modulus reads the bound
        evaluated = length * (rows * length + 1) * error
        flood = 2 ** 10 * k * evaluated * (1 if named else bound)
        need = 2 ** (k + 1) * (factor * k * evaluated + parties * (1 if named else bound) * 2 * flood + 1)
        length = need.bit_length() + 1
    p = need // ((16 if named else 10 ** 4) if CONTROLS else 1) + 1
    while not is_prime(p):
        p += 1
    key = [rng.randrange(p) for _ in range(rows - 1)] + [1]
    gadget = [[2 ** (c % length) % p if c // length == r else 0 for c in range(rows * length)] for r in range(rows)]

    def digits(column):
        return [x >> j & 1 for x in column for j in range(length)]

    def apply(matrix, column):
        bits = digits(column)
        return [sum(x for x, bit in zip(row, bits) if bit) % p for row in matrix]

    def encrypt(bit):
        top = [[rng.randrange(p) for _ in range(rows * length)] for _ in range(rows - 1)]
        last = [factor * rng.randint(-error, error) - sum(s * row[c] for s, row in zip(key, top)) for c in range(rows * length)]
        return [[(x + bit * g) % p for x, g in zip(row, grow)] for row, grow in zip(top + [last], gadget)]

    def nand(first, second):
        columns = [apply(first, [row[c] for row in second]) for c in range(rows * length)]
        return [[(g - column[r]) % p for g, column in zip(gadget[r], columns)] for r in range(rows)]

    def centred(x):
        return (x + p // 2) % p - p // 2

    step, wrong, within = p >> k, 0, True
    for _ in range(3):
        inputs = [(rng.randrange(2), rng.randrange(2)) for _ in range(k)]
        word = sum((1 - a * b) << i for i, (a, b) in enumerate(inputs))
        parts = [apply(nand(encrypt(a), encrypt(b)), [0] * (rows - 1) + [(step << i) % p]) for i, (a, b) in enumerate(inputs)]
        packed = [sum(column) % p for column in zip(*parts)]
        polys = [[s] + [rng.randrange(p) for _ in range(threshold - 1)] for s in key]
        value = {i: sum(x * sum(c * i ** d for d, c in enumerate(poly)) for x, poly in zip(packed, polys)) % p for i in range(1, parties + 1)}
        for signers in combinations(range(1, parties + 1), threshold):
            weight = {i: coefficient(signers, i, 0) for i in signers}
            weight = {i: w.numerator * pow(w.denominator, -1, p) % p for i, w in weight.items()}
            masks = [rng.randrange(p) for _ in signers[1:]]
            masks.append(-sum(masks))
            for sign in (-1, 1):  # the widest noise, with the sign of each weight
                total = 0
                for i, mask in zip(signers, masks):
                    noise = sign * flood * (1 if named or coefficient(signers, i, 0) > 0 else -1)
                    x = (weight[i] * value[i] + mask if named else value[i] * pow(clear, -1, p)) + noise
                    sent = (x % p + flood) // (2 * flood) * (2 * flood)
                    total += sent if named else weight[i] * clear * sent
                wrong += (total + step // 2) % p // step != word
            # The simulator knows two shares and the word, and interpolates the third answer from them.
            last, nodes = signers[-1], (0,) + signers[:-1]
            at = {0: word * step, **{i: value[i] for i in signers[:-1]}}
            guess = sum(coefficient(nodes, j, last).numerator * pow(coefficient(nodes, j, last).denominator, -1, p) * at[j] for j in nodes)
            if named:
                shift, limit = centred(weight[last] * (value[last] - guess)), k * evaluated
            else:
                shift, limit = centred((value[last] - guess) * pow(clear, -1, p)), bound * k * evaluated
            within &= 0 < abs(shift) <= (limit >> 24 if CONTROLS else limit)
    return wrong, within


print("\n2. Eight bits in one value at 3 of 5, under a small GSW scheme")
for named in (False, True):
    wrong, within = toy(named)
    name = "a named set" if named else "any set"
    check(f"{name}: every set decodes all eight bits under the widest noise", wrong == 0)
    check(f"{name}: the simulator's shift is at most k times the bound for one bit", within)

# ---- 3. Local noise beside false answers: try sets of answers on the stock verifier ----
print("\n3. Sets of answers to try, beside eight false ones")
CORRUPT = 7 if CONTROLS else 8
honest = PARTIES - CORRUPT
mean_low = comb(PARTIES, CORRUPT + 1) / comb(honest, CORRUPT + 1)  # independent uniform sets among 25 answers
most_low = comb(2 * CORRUPT + 1, CORRUPT + 1)  # among 2f + 1 answers one set is clean
most_high = comb(PARTIES, 17) // comb(honest, 17)
print(f"   degree 8: {mean_low:.0f} in the mean from 25 answers, at most {most_low:,} from 17; degree 16: one set in {most_high:,}")
check("84 in the mean", round(mean_low) == 84)
check("24,310 at most from 17 answers", most_low == 24310)
check("1.08 million at degree 16", near(most_high, 1.08e6, 3))

# ---- 4. Noise from seeds: one seed for each set of f parties, held by all others ----
print("\n4. Noise from replicated seeds at degree 8")
seeds, held = comb(PARTIES, CORRUPT), comb(PARTIES - 1, CORRUPT)


def seeded_bits(k):
    """Bits of P / B'. All seeds add noise, one is hidden, no factorial is needed, and answers cannot be rounded."""
    return ceil(log2(2 ** (k + 1) * (k + seeds * 2 ** FLOOD * ceil(OUT_BITS / k) * k)))


sizes = {k: ceil(OUT_BITS / k) * seeded_bits(k) / 8 for k in (1, 256)}
print(f"   {seeds:,} seeds, {held:,} at each party ({held * 32 / 1e6:.0f} MB); P/B' {seeded_bits(1)} bits, {sizes[1] / 1e6:.2f} MB or more; "
      f"packed by 256: {seeded_bits(256)} bits, {sizes[256] / 1e3:.1f} kB or more")
check("735,471 seeds, 24 MB", held == 735471 and round(held * 32 / 1e6) == 24)
check("0.76 MB or more, and 6.3 kB or more if packed", near(sizes[1], 0.76e6, 2) and near(sizes[256], 6.3e3, 2))


def decodes(parties=7, degree=2, p=2 ** 61 - 1, flood=2 ** 30):
    """Points of seven parties, two of them false, under noise from seeds (the control: a draw of each party's own)."""
    rng, good = random.Random(3), True
    for bit in (0, 1) * 10:
        poly = [bit * (p // 2) + rng.randint(-99, 99)] + [rng.randrange(p) for _ in range(degree)]
        points = {i: sum(c * i ** d for d, c in enumerate(poly)) for i in range(1, parties + 1)}
        for missing in combinations(points, degree):
            draw = rng.randint(-flood, flood)
            for i in points:
                weight = coefficient((0,) + missing, 0, i)  # 1 at the node 0, and 0 at the parties that lack the seed
                points[i] += rng.randint(-flood, flood) if CONTROLS else draw * weight.numerator * pow(weight.denominator, -1, p)
        for i in rng.sample(sorted(points), degree):
            points[i] += rng.randrange(p)
        found = set()
        for nodes in combinations(points, degree + 1):
            def at(x):
                return sum(coefficient(nodes, j, x).numerator * pow(coefficient(nodes, j, x).denominator, -1, p) * points[j] for j in nodes) % p
            if sum(at(i) == points[i] % p for i in points) >= 2 * degree + 1:
                found.add(p // 4 < at(0) < 3 * p // 4)
        good &= found == {bool(bit)}
    return good


check("five of seven points lie on one polynomial, which gives the bit", decodes())


# ---- 5. More parties than a value needs ----
def shared_out(present, needed, k):
    """Each value is answered by a named set of the needed size under pairwise masks, and the parties take turns."""
    return ceil(ceil(OUT_BITS / k) * needed / present) * ceil(log2(2 ** (k + SLACK) * (needed + 1))) / 8


def stacked(corrupt, width, k):
    """One answer holds the given number of values, at as many secret points. Gives bytes, bits of a value and of P / B'."""
    answers, nodes = corrupt + width, PARTIES + width - 1
    bound = (2 * nodes) ** nodes
    bits = (2 ** (k + SLACK) * (answers * bound + 1)).bit_length()
    ratio = (2 ** (k + 1) * (factorial(nodes) ** 2 * k + answers * bound * 2 * 2 ** FLOOD * PARTIES * OUT_BITS * bound)).bit_length()
    return ceil(ceil(OUT_BITS / k) / width) * bits / 8, bits, ratio


print("\n5. More parties than a value needs, with one bit and with 256 bits in a value")
rows = {"nine answers a value, 17 signers": [shared_out(17, 9, k) for k in (1, 256)],
        "two values an answer, 8 corrupt": [stacked(8, 2, k)[0] for k in (1, 256)],
        "nine values an answer, 8 corrupt": [stacked(8, 9, k)[0] for k in (1, 256)],
        "13 named signers": [shared_out(13, 13, k) for k in (1, 256)],
        "13 answers a value, 25 holders": [shared_out(25, 13, k) for k in (1, 256)],
        "13 values an answer, 12 corrupt": [stacked(12, 13, k)[0] for k in (1, 256)]}
for name, (plain, packed) in rows.items():
    print(f"   {name}: {plain / 1e3:.1f} kB, packed {packed / 1e3:.2f} kB")
printed = ((10.5, 1.8), (255, 2.7), (76, 0.69), (20, 3.4), (10.3, 1.8), (60, 0.49))
for (name, found), (plain, packed) in zip(rows.items(), printed):
    check(f"{name}: {plain} and {packed} kB", near(found[0], plain * 1e3, len(str(plain).replace(".", ""))) and near(found[1], packed * 1e3, 2))
tries = comb(PARTIES, CORRUPT + 2) / comb(honest, CORRUPT + 2)
print(f"   nine values: {stacked(8, 9, 256)[1]} bits a value, P/B' {stacked(8, 9, 256)[2]} bits; two values: {tries:.0f} sets of ten in the mean; "
      f"the bound over nine honest signers: {3159 / (17 - CORRUPT):.0f} B; tags to 16 signers: {16 * 32} B")
check("168 sets in the mean, 873 bits, and 351 B", round(tries) == 168 and stacked(8, 9, 256)[2] == 873 and round(3159 / (17 - CORRUPT)) == 351)


def stacked_toy(corrupt, width, k=256, noise=2 ** 20, length=3):
    """Sharing j has the key at the secret point j and zero at the others. Gives wrong decodings, and the simulator's shift."""
    rng, answers, nodes = random.Random(5), corrupt + width, PARTIES + width - 1
    clear, bound = factorial(nodes), (2 * nodes) ** nodes
    flood = 2 ** 40 * width * bound * k * noise
    p = (2 ** (k + 1) * (clear * clear * k * noise + answers * bound * 2 * flood) + 2 ** k) // (2 ** 120 if CONTROLS else 1) | 1
    while not (all(p % small for small in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)) and pow(2, p - 1, p) == 1 and is_prime(p)):
        p += 2
    step, secret, parties = p >> k, list(range(width)), list(range(width, width + PARTIES))
    key = [rng.randrange(p) for _ in range(length - 1)] + [1]

    def residue(x):
        return x.numerator * pow(x.denominator, -1, p) % p

    base = secret + parties[:corrupt]
    weight = {(s, i): residue(coefficient(base, s, i)) for s in base for i in parties}
    share = {}
    for j in secret:
        at = {s: key if s == j else [0] * length for s in secret}
        at.update({s: [rng.randrange(p) for _ in range(length)] for s in parties[:corrupt]})
        for i in parties:
            share[j, i] = [sum(weight[s, i] * at[s][d] for s in base) % p for d in range(length)]
    words = [rng.randrange(2 ** k) for _ in secret]
    texts = []
    for word in words:
        front = [rng.randrange(p) for _ in range(length - 1)]
        error = clear * clear * rng.choice((-1, 1)) * k * noise
        texts.append(front + [(word * step + error - sum(x * y for x, y in zip(front, key))) % p])
    value = {i: sum(x * y for j in secret for x, y in zip(texts[j], share[j, i])) % p for i in parties}
    over, wrong, within = pow(clear, -1, p), 0, True
    for _ in range(4):
        signers = sorted(rng.sample(parties, answers))
        for target in secret:
            total = 0
            for i in signers:
                w = coefficient(signers, i, target)
                x = (value[i] * over + (flood if w > 0 else -flood)) % p  # the widest noise toward this point
                total += int(w * clear) * ((x + flood) // (2 * flood) * (2 * flood))
            wrong += (total + step // 2) % p // step != words[target]
        known = sorted(rng.sample(parties, corrupt))  # the simulator knows these values and the words
        at = {**{j: words[j] * step for j in secret}, **{i: value[i] for i in known}}
        for i in set(parties) - set(known):
            guess = sum(residue(coefficient(list(at), s, i)) * at[s] for s in at)
            shift = ((value[i] - guess) * over + p // 2) % p - p // 2
            within &= 0 < abs(shift) <= width * (1 if CONTROLS else bound) * k * noise
    return wrong, within


for corrupt, width in ((8, 9), (12, 13)):
    wrong, within = stacked_toy(corrupt, width)
    check(f"{width} values an answer: each tried set decodes all values under the widest noise", wrong == 0)
    check(f"{width} values an answer: the simulator's shift stays within its bound", within)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
