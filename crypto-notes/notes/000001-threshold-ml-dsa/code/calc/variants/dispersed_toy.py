"""A toy of proofs/generic-dispersed.md that signs for a stock ML-DSA-65 verifier.

Run:  python3 dispersed_toy.py

Real: the ML-DSA-65 signer and the stock verifier, and shares, flooding by 2^192, rounding, windows, tokens and the wrap, as in the proof file and at full size.
Ideal: the circuit runs in the clear, and a stand-in turns its output into vectors with errors at the bound, in a dimension far too
small to be secure. SHAKE256 stands for each PRF, and keys come from a dealer. An attack reads answers, tokens and what its corrupt parties hold.
Parts 1 and 2 play the simpler forms of section 7 of the proof file, and part 5 runs the last gate under a small GSW scheme.
Each control must fail, and each attack must work without its rule.
"""
import random
import sys
from itertools import combinations
from math import gcd, prod

from sympy import Matrix, nextprime, primerange

import _dispersed
from _dispersed import EXP, LOG, H, Key, verify, window, xor

failed, rng = [], random.Random(11)
W17, W10, W13 = 10874292, 81435601130, 21543438836  # the widest windows of 9, 9 and 13 nodes that skip 8, 15 and 8 (dispersed_costs.py)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def run(key, msg, answerers, givers, vectors, S=None):
    out = key.words({i: key.lift(key.answer(i, msg, vectors, S)) for i in answerers})
    return verify(key.pk, msg, key.unwrap(msg, out, {i: key.token(i, msg, S) for i in givers}))


def edge(key, vectors, order, r, b):
    """Values moved by the largest flooding and rounding errors, each with the sign of its weight in window r."""
    w = dict(zip(order[r:], window([key.node[i] for i in order[r:r + key.m + 1]])[1]))
    most = key.flood + (key.P >> b + 1) + 1
    return {i: [(v + (most if w.get(i, 1) > 0 else -most)) % key.P for v in key.value(i, vectors)] for i in order}


every = list(range(1, 26))
print("1. Any 17 of 25, eight corrupt, nine values on a polynomial")
key = Key(25, 8, 17, 9, "any", W17)
msg = b"first message"
vectors, clean = key.evaluate(msg)
sent = (key.polys * key.b + 7) // 8 + 32
print(f"   {key.polys} values of {key.b} bits and a token: {sent} B; P/B' has {(key.P // key.noise).bit_length()} bits")
check("20 random sets of answers and of tokens sign", all(run(key, msg, rng.sample(every, 17), rng.sample(every, 17), vectors) for _ in range(20)))
hard = sorted([1 + x for x in (0, 1, 4, 6, 7, 8, 11, 14, 16)] + every[17:])
check("this set holds the widest window", sum(map(abs, window([key.node[i] for i in hard[:9]])[1])) == W17)
true = key.circuit(msg)
check("it decodes with all errors at their bounds", all(key.words(edge(key, vectors, hard, r, key.b)) == true for r in range(9)))
check("control: one bit less in a value fails there", key.words(edge(key, vectors, hard, 0, key.b - 1)) != true)
check("control: tokens for another message do not sign",
      not verify(key.pk, msg, key.unwrap(msg, true, {i: key.token(i, b"other") for i in every[:17]})))
worst, largest = 0, key.gamma * key.k * key.noise
for _ in range(30):
    C = rng.sample(every, 8)
    for i in rng.sample([p for p in every if p not in C], 3):
        worst = max(worst, *(min((u - v) % key.P, (v - u) % key.P) for u, v in zip(key.value(i, vectors), key.simulate(C, i, vectors, clean))))
print(f"   the simulator's largest shift has {worst.bit_length()} bits, the bound {largest.bit_length()}, the flooding {key.flood.bit_length()}")
check("the shift is an integer within the bound, with no factor on the errors", 0 < worst <= largest)
P, apart = key.P, random.Random(13)


def through(points, x):
    return sum(y * prod(x - o for o in points if o != a) * pow(prod(a - o for o in points if o != a), -1, P) for a, y in points.items()) % P


def at_point(C, i, x0=40):
    """A sharing of degree 8 with the key at the point x0: the true value of party i on one vector, less the one that a simulator forms from C and the word."""
    free = {key.node[j]: [apart.randrange(P) for _ in key.key] for j in every[:8]}
    value = lambda j: sum(u * through({x0: s} | {a: r[d] for a, r in free.items()}, key.node[j]) for d, (u, s) in enumerate(zip(vectors[0], key.key))) % P
    gap = (value(i) - through({x0: clean[0]} | {key.node[c]: value(c) for c in C}, key.node[i])) % P
    return min(gap, P - gap)


gaps = [at_point(A[:8], A[8]) for A in (apart.sample(every, 9) for _ in range(30))]
print(f"   with the key at a point the least shift on 30 sets has {min(gaps).bit_length()} bits, and P has {P.bit_length()}")
check("control: with the secret at a point the shift is as wide as P", min(gaps) > P >> 12)


def theta(A):
    """The determinant of the matrix of Lemma 1(2) over the integers."""
    a = [key.node[i] for i in sorted(A)]
    return int(Matrix([[sum(w * x ** (8 + j) for w, x in zip(window(a[r:r + 9])[1], a[r:r + 9])) for j in range(9)] for r in range(9)]).det())


dets = [theta(apart.sample(every, 17)) for _ in range(10)]
check("the matrix of the windows is invertible modulo the prime p0, on 10 sets", all(gcd(d, key.p0) == 1 for d in dets))
check("control: its determinant is even on these sets, and each prime under 25 divides it on one set",
      all(d % 2 == 0 for d in dets) and all(theta(every[:8] + every[16:]) % p == 0 for p in primerange(25)))
even = Key(25, 8, 17, 9, "any", W17, p0=2 ** 244)
try:
    signs = run(even, msg, every[:17], every[:17], even.evaluate(msg)[0])
except ValueError:      # Combine meets a number with no inverse
    signs = False
check("control: with the plaintext modulus 2^244 true answers do not sign", not signs)

print("\n2. Approvals")
known = rng.sample(every, 16)
first = {i: key.token(i, msg) for i in every[:17]}
free = next(i for i in every if i not in known)
unit = lambda i: bytes(n == i for n in range(1, 33))


def forms():
    """The key of the wrap and the eight corrections as linear forms in the tokens: the circuit runs on unit vectors, one place per byte."""
    seen, stream = [], _dispersed.stream
    key.token, _dispersed.stream = lambda i, m, S=None: unit(i), lambda kappa, mu: seen.append(kappa) or stream(kappa, mu)
    out = key.circuit(msg)[3309:]
    del key.token
    _dispersed.stream = stream
    return seen[0], {i: out[32 * (i - 18):32 * (i - 17)] for i in every[17:]}


def spans(rows, target):
    """True if the target is a combination of the rows over GF(2^8)."""
    basis = []
    for row in [*rows, target]:
        row = list(row)
        for place, b in basis:
            if row[place]:
                e = (LOG[row[place]] - LOG[b[place]]) % 255
                row = [x ^ (EXP[LOG[y] + e] if y else 0) for x, y in zip(row, b)]
        if any(row):
            basis.append((next(k for k, x in enumerate(row) if x), row))
    return not any(row)


wrap, corrections = forms()
more = random.Random(12)
sets = lambda n: [every[:n], every[-n:]] + [more.sample(every, n) for _ in range(200)]
check("16 tokens and the eight corrections leave the key of the wrap free, on 202 sets", not any(spans([*map(unit, A), *corrections.values()], wrap) for A in sets(16)))
check("control: 17 tokens fix it, on 202 sets", all(spans([*map(unit, A), *corrections.values()], wrap) for A in sets(17)))
check("control: with points in place of corrections nine tokens fix it", spans([*map(unit, every[:9]), *(xor(v, unit(i)) for i, v in corrections.items())], wrap))
guess = {**{i: key.token(i, msg) for i in known}, free: rng.randbytes(32)}
check("all answers, 16 tokens and a guessed one give no signature", not verify(key.pk, msg, key.unwrap(msg, true, guess)))
bare = Key(25, 8, 17, 1, "open", W10)
v1, _ = bare.evaluate(msg)
check("attack: with no wrap, eight corrupt parties and one honest answer sign", run(bare, msg, every[:9], [], v1))
wrapped = Key(25, 8, 17, 1, "any", W10)
shown = wrapped.words({i: wrapped.lift(wrapped.answer(i, msg, v)) for v in [wrapped.evaluate(msg)[0]] for i in every[:9]})
nine = {i: wrapped.token(i, msg) if i <= 9 else apart.randbytes(32) for i in every[:17]}
check("        and under the wrap these nine decode the output, and with their nine tokens and eight guesses do not sign",
      shown == wrapped.circuit(msg) and not verify(wrapped.pk, msg, shown[:3309]) and not verify(wrapped.pk, msg, wrapped.unwrap(msg, shown, nine)))


def solve(rows, P):
    for c in range(len(rows)):
        rows[c] = [x * pow(rows[c][c], -1, P) % P for x in rows[c]]
        rows = [r if n == c else [(x - r[c] * y) % P for x, y in zip(r, rows[c])] for n, r in enumerate(rows)]
    return [r[-1] for r in rows]


def read_share(fresh):
    """Five unrounded values of one party; differences cancel a repeated noise."""
    e = [rng.randint(-bare.flood, bare.flood) for _ in range(5)]
    p = [v + e[n if fresh else 0] for n, v in enumerate(bare.value(9, v1)[:5])]
    return solve([[a - b for a, b in zip(v1[n], v1[4])] + [p[n] - p[4]] for n in range(4)], bare.P) == bare.share[9][0]


check("attack: one noise on several vectors gives the share, before rounding", read_share(False))
check("        and fresh noise does not", not read_share(True))
named = Key(25, 8, 17, 9, "named", W17)
S = sorted(rng.sample(every, 17))
vs, _ = named.evaluate(msg, S)
print(f"   named form: {(named.polys * named.b + 7) // 8 + 32} B")
check("a named set signs, with answers from other parties", run(named, msg, rng.sample(every, 17), S, vs, S))
other = sorted(set(S[1:]) | {next(i for i in every if i not in S)})
mixed = {i: named.token(i, msg, S if i == S[0] else other) for i in S}
check("control: tokens for two sets do not combine", not verify(named.pk, msg, named.unwrap(msg, named.circuit(msg, S), mixed)))
def harvest(key):
    """Outputs for a set of 18 and for each set with one party less: the differences give tokens that do not name the set."""
    shown = lambda A: key.words({i: key.lift(key.answer(i, msg, v, A)) for v in [key.evaluate(msg, A)[0]] for i in every[:17]})
    whole = shown(every[:18])
    found = {i: xor(whole[3309:], shown([j for j in every[:18] if j != i])[3309:]) for i in every[:18]}
    return verify(key.pk, msg, key.unwrap(msg, whole, found))


loose = Key(25, 8, 17, 9, "named", W17)
loose.token = lambda i, m, S=None: Key.token(loose, i, m)
check("attack: tokens that do not name the set show in differences, and anyone signs", harvest(loose))
check("        and tokens that name it do not", not harvest(named))
for name, bad in (("a set of corrupt parties", every[:8]), ("a list with each member twice", sorted(every[8:17] * 2))):
    vb, _ = named.evaluate(msg, bad)
    out = named.words({i: named.lift(named.answer(i, msg, vb, bad, check=False)) for i in every[:17]})
    tokens = {i: named.token(i, msg, bad) for i in set(bad)} if len(set(bad)) == len(bad) else {0: bytes(32)}
    check(f"attack: holders that answer for {name} sign with no approval", verify(named.pk, msg, named.unwrap(msg, out, tokens)))
    check("        and under the check on the set all 17 honest holders refuse", all(named.answer(i, msg, vb, bad) is None for i in every[8:]))

turned = Key(25, 8, 17, 1, "open", 9)
vt = turned.evaluate(msg)[0]
pair = {p: apart.randbytes(32) for p in combinations(every, 2)}
places = lambda S, n: sorted(S[(n + t) % 17] for t in range(9))
print(f"   no wrap, {turned.polys} values shared out among 17 named signers, nine to a value, under pairwise masks")


def turn(i, n, S, A, cyclic):
    """The answer of party i on value n for the named set S: its value over pi_i, the masks of its pairs in the subset and its noise. Under the cyclic rule it forms the subset."""
    A, Q = places(S, n) if cyclic else A, turned.P
    if i not in A or len(set(S)) != 17 or len(set(A)) != 9 or not set(A) <= set(S):
        return 0
    draw = lambda k: random.Random(H(k, msg, bytes(S), bytes(A), bytes([n])))
    v = turned.product(i, vt[n], 0) * pow(prod(turned.node[i] - turned.node[j] for j in A if j != i), -1, Q)
    v += sum((1 if i < j else -1) * draw(pair[min(i, j), max(i, j)]).randrange(Q) for j in A if j != i) + draw(turned.noise_key[i]).randint(-turned.flood, turned.flood)
    return turned.lift([(2 ** (turned.b + 1) * (v % Q) + Q) // (2 * Q) % 2 ** turned.b])[0]


def shared_out(plan, willing, cyclic):
    """plan gives the set and the subset that the coordinator names for each value. Corrupt parties and honest ones that approve are willing, and no other party answers."""
    out, Q, p0 = 0, turned.P, turned.p0
    for n in range(turned.polys):
        S, A = plan(n)
        total = sum(turn(i, n, S, A, cyclic) for i in A if i in willing) % Q
        out |= (2 * p0 * total + Q) // (2 * Q) % p0 % 2 ** turned.k << n * turned.k
    return verify(turned.pk, msg, (out % 2 ** turned.bits).to_bytes(3309, "little"))


def fill(X, p):
    """A sorted set of 17 whose nine cyclic places from p on lie in X, if there is one."""
    if p <= 8:
        w = [x for x in X if x > p][:9]
        return every[:p] + w + every[17 + p:] if len(w) == 9 and w[-1] <= 17 + p else None
    low, top = X[:p - 8], X[p - 17:]
    return low + every[low[-1]:low[-1] + 8] + top if top[0] - low[-1] > 8 else None


X = [2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 20, 22, 24]      # the first eight are corrupt
over_sets = lambda n: (fill(X, n % 17), places(fill(X, n % 17), n))
check("17 approving signers sign under the cyclic rule", shared_out(lambda n: (every[:17], places(every[:17], n)), every[:17], True))
check("attack: a coordinator that names the subsets signs with eight corrupt parties and one approval", shared_out(lambda n: (every[:17], every[:9]), every[:9], False))
check("        and not if the cyclic rule fixes them", not shared_out(lambda n: (every[:17], every[:9]), every[:9], True))
check("attack: under the cyclic rule eight corrupt parties and five approvals sign, over several sets", shared_out(over_sets, X, True))
check("        and with four of these approvals some place has no set, and the sums do not sign",
      all(None in [fill([x for x in X if x != h], p) for p in range(17)] and not shared_out(over_sets, set(X) - {h}, True) for h in X[8:]))

print("\n3. Twelve corrupt, 13 approve, all 25 answer")
helped = Key(25, 12, 13, 13, "any", 2 ** 12)
vh, _ = helped.evaluate(msg)
print(f"   {(helped.polys * helped.b + 7) // 8 + 32} B")
check("any 13 tokens sign", all(run(helped, msg, every, rng.sample(every, 13), vh) for _ in range(5)))
twelve = {**{i: helped.token(i, msg) for i in every[:12]}, 20: rng.randbytes(32)}
check("control: 12 tokens and a guessed one do not", not verify(helped.pk, msg, helped.unwrap(msg, helped.circuit(msg), twelve)))

print("\n4. Further sharings, fewer sharings and false answers")
def extend(key, dealers, liar=None):
    offsets = {}
    for j in range(1, key.l):
        total = {i: [0] * key.dim for i in key.node}
        for d in dealers:
            weight = pow(prod(key.node[d] - key.node[o] for o in dealers if o != d), -1, key.P)
            deal = key.deal([x * weight % key.P for x in key.share[d][0]], j)
            for i in total:
                extra = [rng.randrange(key.P) if d == liar else 0 for _ in range(key.dim)]
                offsets[i, j] = [a + b for a, b in zip(offsets.get((i, j), [0] * key.dim), extra)]
                total[i] = [(a + b) % key.P for a, b in zip(total[i], deal[i])]
        for i in total:
            key.share[i][j] = total[i]
    return offsets


extend(key, every[5:14])
check("shares dealt by nine parties in one round sign", run(key, msg, rng.sample(every, 17), every[:17], vectors))
offsets = extend(key, every[5:14], liar=6)
C, h = every[5:13], 20
proper = key.simulate(C, h, vectors, clean)
known_shift = [sum(u * v for j in range(1, 9) for u, v in zip(vectors[n * 9 + j], offsets[h, j])) for n in range(key.polys)]
for i in key.node:
    key.share[i] = [key.share[i][0]] + [[(a + b) % P for a, b in zip(key.share[i][j], offsets[i, j])] for j in range(1, 9)]
check("false deals spoil the output", not run(key, msg, every[:17], every[:17], vectors))
check("and move an honest value by a known amount, up to the bound",
      all(min((u - v - s) % P, (v + s - u) % P) <= largest for u, v, s in zip(key.value(h, vectors), proper, known_shift)))
a, C = key.node, [i for i in every if key.node[i] in (-11, -7, -5, -1, 1, 5, 7, 11)]
lone = prod(a[13] - a[c] for c in C) * pow(prod(a[1] - a[o] for o in every[1:9]), -1, P) * (key.noise + 1) % P
check("control: if the network stands in for eight dealers, the shift is a fraction, as wide as P", min(lone, P - lone) > key.flood)
one = Key(25, 8, 17, 5, "any", W13, serve=5)
vo, co = one.evaluate(msg)
print(f"   one stored share for five values: {(one.polys * one.b + 7) // 8 + 32} B")
check("one share serves five values among any 17", all(run(one, msg, rng.sample(every, 17), rng.sample(every, 17), vo) for _ in range(10)))
far = sorted([1 + x for x in (0, 2, 5, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20)] + every[21:])
check("its widest window decodes at the bounds", all(one.words(edge(one, vo, far, r, one.b)) == one.circuit(msg) for r in range(5)))
check("control: one bit less fails there", one.words(edge(one, vo, far, 0, one.b - 1)) != one.circuit(msg))
shifts = [min((u - v) % one.P, (v - u) % one.P) for C in (rng.sample(every[1:], 8) for _ in range(20)) for u, v in zip(one.value(1, vo), one.simulate(C, 1, vo, co))]
check("and the simulator's shift stays within its bound", 0 < max(shifts) <= one.gamma * one.k * one.noise)
small = Key(10, 3, 7, 4, "any", 50)
vm, _ = small.evaluate(msg)
said = {i: (small.lift(small.answer(i, msg, vm)), small.token(i, msg)) for i in range(1, 11)}
said[2][0][0] += rng.randrange(small.P)
said[5] = (said[5][0], rng.randbytes(32))
said[7][0][-1] += rng.randrange(small.P)
good = [A for A in combinations(said, 7) if verify(small.pk, msg, small.unwrap(msg, small.words({i: said[i][0] for i in A}), {i: said[i][1] for i in A}))]
check("7 of 10 beside three cheaters: of 120 sets the honest one signs, with no check values", (1, 3, 4, 6, 8, 9, 10) in good and len(good) < 5)
robust = Key(25, 8, 17, 2, "checked", W10)
vr, _ = robust.evaluate(msg)
liars = set(rng.sample(every, 8))
answers = {i: robust.lift(robust.answer(i, msg, vr)) for i in every}
tokens = {i: robust.token(i, msg) for i in every}
for i in liars:
    answers[i][rng.randrange(50)] += rng.randrange(robust.P)
    tokens[i] = rng.randbytes(32)
tries = []
for _ in range(40):
    n = 1
    while not verify(robust.pk, msg, robust.unwrap(msg, robust.words({i: answers[i] for i in rng.sample(every, 10)}), tokens)):
        n += 1
    tries.append(n)
print(f"   {(robust.polys * robust.b + 7) // 8 + 32} B; beside eight false answers and tokens, {sum(tries) / len(tries):.0f} sets of ten in the mean of 40 runs")
check("each run signs, near the 168 sets that counting gives", 110 < sum(tries) / len(tries) < 240)
check("control: without check values a false token spoils the key", not verify(key.pk, msg, key.unwrap(msg, true, {**first, 3: bytes(32)})))

print("\n5. The last gate under a small GSW scheme: 3 of 5, one corrupt, two words of four bits")
def gsw(factor=1):
    rows, k, p0, err = 3, 4, 17, 3
    length = 80
    bound = length * (err + err + 2 * (rows * length + 1) * err)  # the error of a + b - 2ab, read out at a scale
    flood = 2 ** 30 * 12 * k * bound
    p = nextprime(2 * p0 * 2 * flood * 18 // factor)
    assert p.bit_length() <= length
    secret = [rng.randrange(p) for _ in range(rows - 1)] + [1]
    gadget = [[2 ** (c % length) % p if c // length == r else 0 for c in range(rows * length)] for r in range(rows)]
    apply = lambda m, col: [sum(x for x, bit in zip(row, [y >> j & 1 for y in col for j in range(length)]) if bit) % p for row in m]

    def encrypt(bit):
        top = [[rng.randrange(p) for _ in range(rows * length)] for _ in range(rows - 1)]
        last = [rng.randint(-err, err) - sum(s * row[c] for s, row in zip(secret, top)) for c in range(rows * length)]
        return [[(x + bit * g) % p for x, g in zip(row, grow)] for row, grow in zip(top + [last], gadget)]

    def gate(a, b):
        columns = [apply(a, [row[c] for row in b]) for c in range(rows * length)]
        return [[(a[r][c] + b[r][c] - 2 * columns[c][r]) % p for c in range(rows * length)] for r in range(rows)]

    sig, pad = rng.randrange(256), rng.randrange(256)
    parts = [apply(gate(encrypt(sig >> n & 1), encrypt(pad >> n & 1)), [0, 0, (2 ** (n % k + 1) * p + p0) // (2 * p0)]) for n in range(8)]
    packed = [[sum(col) % p for col in zip(*parts[j * k:j * k + k])] for j in range(2)]
    low = [[rng.randrange(p) for _ in secret] for _ in range(2)]
    value = {a: sum(u * (s * a ** (1 + j) + r) for j in range(2) for u, s, r in zip(packed[j], secret, low[j])) % p for a in range(-2, 3)}
    good = True
    for a, b, c in ((-2, -1, 0), (-2, 0, 2), (-1, 1, 2), (-2, 1, 2)):
        d = [(2 * p0 * ((value[y] - value[x] + 2 * flood) % p) + p) // (2 * p) * pow(y - x, -1, p0) % p0 for x, y in ((a, b), (b, c))]
        high = (d[1] - d[0]) * pow(c - a, -1, p0) % p0
        good &= ((d[0] - high * (a + b)) % p0 | high << k) ^ pad == sig
    return good


check("four sets decode eight gates a + b - 2ab under the widest flooding", gsw())
check("control: a modulus 32 times smaller fails", not gsw(32))
print(f"\n{len(failed)} checks failed")
sys.exit(1 if failed else 0)
