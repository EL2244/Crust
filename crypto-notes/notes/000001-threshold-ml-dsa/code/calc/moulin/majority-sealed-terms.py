#!/usr/bin/env python3
"""Terms of Lean's bounds for majority Moulin under the sealed layer, static corruption, and the work of their solvers.

Run: python3 majority-sealed-terms.py
It serves proofs/moulin-majority.md (section 9, the sealed layer), security/ladder-hidden.md and lean/GUIDE-moulin.md.
The formulas are those of the statements under lean/MoulinMajority/Sealed and lean/ties/Refine/MoulinSealedBound, which each section
names, over the gains of lean/Common/Hops/Gains.lean. A number term is a term that is no advantage against ML-DSA-65 or ML-KEM-1024.
No theorem bounds an advantage. Here it gets the linear rule of security/margins.md at the stored prices of margins/tables.out, or the
price of a generic search, W c / 2^256 at classical work W on c ciphertexts to one key and 4 D W c / 2^256 at quantum work W in depth D.
Rough: the work of a solver is the bytes that its private oracles give for the calls of the adversary, with indexed tables and a block of
output as one call. Its depth is that of the adversary, unless a line says otherwise, and section 6 prices the depth of the solvers. Each line on independent functions names its price
of a product. Terms under 2^-1000 are left out. Section 7 takes the relay as its definitions evaluate, for both designs, and counts
no other work of the solvers but their tables, so its figures are the best that this relay leaves.
"""
import random
import re
from math import comb, log2, pi, sqrt
from pathlib import Path

from _majority_model import P, Q

CALC = Path(__file__).resolve().parent.parent
TABLE = (CALC / "margins/tables.out").read_text().splitlines()
stored = lambda name: [float(x) for x in next(l for l in TABLE if l.startswith("| %s, MLWE |" % name)).split("|")[7:9]]
(DSA, DSA_Q), (KEM, KEM_Q) = stored("ML-DSA-65"), stored("ML-KEM-1024")  # the columns Gates and Quantum sieve
CALL, CALL_Q = 2 ** 18, 2 ** 21          # gates for a call (security/margins.md, Table 1)
FAIL, SPREAD = 2 ** -174.8, 2.0 ** -255  # FIPS 203, Table 1; the premise on the largest chance of one ciphertext
CHALLENGES = comb(256, 49) * 2 ** 49     # FIPS 204, ML-DSA-65
KEYS, STEPS, CALLS, LAYERS = 2 ** 23, 2 ** 59, 2.0 ** 128, 2.0 ** 32  # Room and Clean.Sizes allow 2^64 / 32 steps
two = lambda e: 2.0 ** e
power = lambda x: "2^%.1f" % log2(x)
total = lambda x: "void" if x >= 1 else power(x)


def reaches(f, hi=260.0):
    """The least x at which f(2^x) reaches 1."""
    lo = 0.0
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(two(mid)) >= 1 else (mid, hi)
    return "2^%.1f" % hi if hi > 1e-3 else "no call"


class Gains:
    """Gains.quantum q d h, under a layer that adds more private calls to each call and makes own calls. The statements read it at k = 1."""

    def __init__(self, q, d, h, more=0, own=0):
        self.q, self.d, self.h, self.k, self.own = q, d, h, 1 + more, own

    def classical(self, n): return n + self.own + self.k * self.h
    def hide_x(self, mu): return 2 * sqrt(self.k * self.d * self.q * mu)
    def hide_e(self, n, mu): return self.classical(n) * mu
    def search(self, n, mu): return (sqrt(self.hide_e(n, mu)) + self.hide_x(mu)) ** 2
    def fresh_e(self, n, m, mu): return (self.k * self.q + self.classical(n)) * m * mu
    def fresh_x(self, n, m, mu): return sqrt(self.fresh_e(n, m, mu))
    def factor(self, n, bits): return pi ** 2 * (2 * self.k * self.q + self.classical(n)) ** 3 / 3 * two(-bits)

    def collide(self, n, mu):
        i, n = 2 * self.k - 1, n + self.own
        c = i * self.q + self.k * self.h
        return (2 * sqrt(2 * (i * self.d + self.k * self.h) * c) + n) ** 2 * ((c + n) * mu)


def loss(adv, runs=0):
    """loss of lean/MoulinMajority/Statement.lean over 2^23 keys."""
    return runs * two(-329) + KEYS * (1.07 * adv ** (511 / 512) + two(-133))


near = lambda p, x, e: (sqrt(p + e) + x) ** 2  # Near
secrets = lambda n, m, last: (n * n + 2 ** 9 * n + last) * (m + 1)
slips = lambda n, m, starts, last, fail, spread: 2 ** 8 * starts * n * (2 * fail + 3 * secrets(n, m, last) * spread)  # in kemTerm
repeats = lambda n, m, last, rate: slips(n, m, STEPS, last, 0, rate)


def batches(q, d, h, forgery=True, n=128, M=STEPS, parts=False):
    """BytesUnforgeableQuantum and BytesSecretQuantum of Sealed/OnBytes/Statement.lean, with a set-up that makes no call."""
    v, c, s, K = Gains(q, d, h, 1, 4 * M), (2 ** 8 * n + 2 ** 17) * (M + 2), (n * n + 64 * n + 64) * (M + 1), 2 ** 11 * M + 4
    root = 6 * v.hide_x(s * two(-512)) + v.fresh_x(c, M, two(-384)) + v.hide_x(two(-384))
    added = (6 * v.hide_e(c, s * two(-512)) + v.fresh_e(c, M, two(-384)) + v.hide_e(c, two(-384)) + 6 * s * s * two(-513)
             + v.collide(c, two(-512)) + M * n * two(-256))
    if parts:
        return root, added
    return near(loss(v.search(c + 4096 * K, two(-512)), n * M) + forgery * v.collide(c + 1024 * K, two(-512)), root, added)


def key_runs(form, q, d, h, forgery=True, n=256, M=STEPS - 512):
    """UnforgeableHereQuantum and SecretQuantum of Sealed/OnBytes/Keys, Moves and ChosenMoves, with their files Terms and RealKem/Statement."""
    more, own, bits = {"keys": (1, 4 * M, 512), "moves": (2, 4 * M + n, 512), "chosen": (3, 5 * M, 496)}[form]
    m, v, bare = M + n, Gains(q, d, h, more, own), Gains(q, d, h)
    c, s, K = (2 ** 11 * n + 2 ** 20) * (m + 2), secrets(n, m, 2 ** 12), 2 ** 12 * m + 4
    root = 9 * v.hide_x(s * two(-512)) + 2 * v.hide_x(two(-256)) + v.fresh_x(c, m, two(-384)) + v.hide_x(two(-384))
    added = (9 * v.hide_e(c, s * two(-512)) + 2 * v.hide_e(c, two(-256)) + v.fresh_e(c, m, two(-384)) + v.hide_e(c, two(-384))
             + 9 * s * s * two(-513) + v.collide(c, two(-bits)) + 2 ** 17 * m * m * two(-256) + m * n * two(-256) + 2 ** 8 * m * m * n * two(-512))
    added += slips(n, m, STEPS, 2 ** 12, FAIL, SPREAD)
    added += {"keys": 0, "moves": bare.factor(4 * M, 496) + n * n * two(-256), "chosen": 2 * bare.factor(8 * M, 496) + n * n * two(-256)}[form]
    first = loss(v.search(c + 4096 * K, two(-512)), 256 * m)
    return near(first + forgery * (v.collide(c + 1024 * K, two(-512)) + 256 * m * two(-329) + KEYS * two(-146)), root, added)


def tie(form, q, d, h, forgery=True, n=256, M=STEPS - 512):
    """Bounded of Moves/Filed/Quantum/Statement.lean and of its twin in ChosenMoves: three bounds on bytes and a collision."""
    h2, M2, own = (h + 6 * M + n, M + n, M + n + 4) if form == "moves" else (h + 7 * M, M, 7 * M + 8)
    return 2 * key_runs(form, q, d, h2, forgery, n, M2) + key_runs(form, q, d, h2, True, n, M2) + Gains(q, d, h2).collide(own, two(-512))


print("prices in gates: ML-DSA-65 2^%.1f, with a quantum sieve 2^%.1f; ML-KEM-1024 2^%.1f and 2^%.1f" % (DSA, DSA_Q, KEM, KEM_Q))
figures = lambda twice: all(two(-e) <= slips(256, 2 ** m, 2 ** s, 2 ** 11, two(-174) * twice / 2, two(-255)) <= x * two(-e)
                            for m, s, e, x in ((54, 31, 126, 1.01), (54, 54, 103, 1.01), (59, 59, 98, 1.1)))
roomy = lambda q: all(two(-e - 2) < x <= two(-e) for x, e in zip(batches(q, LAYERS, two(64), M=2 ** 56, parts=True), (98, 184)))
print("check, Figures of Sealed/Keys/RealKem/Witness.lean, and RoomyQuantum of Sealed/OnBytes/Witness.lean within 2 bits: %s" % ("pass" if figures(2) and roomy(CALLS) else "WRONG"))
print("controls, failures counted once; 2^132 calls: %s" % "; ".join("DID NOT FAIL" if x else "fails, as it must" for x in (figures(1), roomy(two(132)))))
print("\n== 1. Calls from which the number terms of the quantum bounds on forgery reach 1, at 2^59 steps")
print("game | classical calls | calls in superposition, 2^32 layers | as many of each kind | calls in full depth; calls times layers | calls times layers at 2^96 layers")
for name, f in (("batches of one committee, on bytes", batches), ("the same, keys and shares", lambda q, d, h: batches(q, d, h, False)),
                ("key generation", lambda q, d, h: key_runs("keys", q, d, h)), ("resharing, honestly made keys", lambda q, d, h: key_runs("moves", q, d, h)),
                ("resharing, chosen keys", lambda q, d, h: key_runs("chosen", q, d, h)), ("the same among 2^15 machines", lambda q, d, h: key_runs("chosen", q, d, h, True, 2 ** 15, STEPS - 2 ** 15)),
                ("the caller on the code, honestly made keys", lambda q, d, h: tie("moves", q, d, h)), ("the caller on the code, chosen keys", lambda q, d, h: tie("chosen", q, d, h))):
    print("%s | %s | %s | %s | %s; %s | %s" % (name, reaches(lambda x: f(0, 0, x)), reaches(lambda x: f(x, LAYERS, 0)), reaches(lambda x: f(x, LAYERS, x)),
                                              reaches(lambda x: f(x, x, 0)), reaches(lambda x: f(sqrt(x), sqrt(x), 0), 400), reaches(lambda x: f(x / two(96), two(96), 0), 400)))

print("\n== 2. A real KEM: counts, repeats and the search on coins, with a start at each of 2^59 steps")
print("among 256 machines: challenges %s, decapsulations %s (SolverCounted of Sealed/Keys/RealKem/Statement.lean)" % (power(2 ** 8 * STEPS), power(2 ** 3 * STEPS * (256 + 2 ** 8))))
for name, rate in (("a spread of 2^-255", SPREAD), ("the failure rate of FIPS 203 in its place", FAIL)):
    print("repeats at %s: %s among 256 machines, off bytes; on bytes %s, and %s among 2^15"
          % (name, power(repeats(256, STEPS, 2 ** 11, rate)), power(repeats(256, STEPS, 2 ** 12, rate)), power(repeats(2 ** 15, STEPS, 2 ** 12, rate))))
coins = lambda d, w, c=STEPS: 4 * d * w * c * two(-256)
print("each advantage at 2^128 queries, private oracles free: %s in 2^32 layers, %s in 2^64" % (power(coins(LAYERS, CALLS)), power(coins(two(64), CALLS))))
for s in (31, 59):
    print("in full depth at 2^%d starts, one advantage is 1 from %s steps, and the two together from %s" % (s, *(reaches(lambda q: k * coins(q, q, two(s))) for k in (1, 2))))
# A function that is (2 q + n)-wise independent serves q calls in superposition and n classical ones. As a polynomial it takes 2 q + n products
# for a value, and a call in superposition computes the value and clears it.
independent = lambda q, n: (2 * q * (2 * q + n), n * (2 * q + n))
own = 5 + (14 * 256 + 4096) * STEPS  # solverCalls of RealKem/Algorithm/Statement.lean
print("on independent functions, with a product as a step and a value as one layer, the term is 1 from:")
for d in (32, 64):
    print("  up to 2^%d layers: %s queries at 4 q^2 products; %s at the calls and layers of the circuit, two for each, beside its %s own calls"
          % (d, reaches(lambda q: coins(min(two(d), q), independent(q, 0)[0])),
             reaches(lambda q: (sqrt(coins(2 * min(two(d), q), independent(2 * q, own)[0])) + sqrt(independent(2 * q, own)[1] * STEPS * two(-256))) ** 2), power(own)))

# 3. back in Sealed/OnBytes/Relay.lean and in the twins. A call for a stream under a run key reads all streams of the pair and a string of 2^25
# bytes. A call on the spare table, which the games on bytes give and the games on the code do not, reads all streams of the pair twice.
PAIR, STRING = 38 * 2 ** 21 * (P.bit_length() + Q.bit_length()) / 8, 2 ** 25  # PairStreams and Stream, in bytes
UNITS = (("blocks of 256 bytes", 256), ("permutations of SHAKE256, 136 bytes each", 136))
dearest = lambda spare, quantum, unit: (2 * PAIR if spare else PAIR + STRING) * (1 + quantum) / unit  # a circuit runs twice
print("\n== 3. The work of the relay for one call; all streams of a pair have %.0f MB" % (PAIR / 1e6))
print("unit | spare table: classical; in superposition | stream under a run key: classical; in superposition | 2^128 calls on the spare table")
for name, u in UNITS:
    print("%s | %s; %s | %s; %s | %s; %s" % (name, *(power(dearest(s, x, u)) for s in (1, 0) for x in (0, 1)), *(power(CALLS * dearest(1, x, u)) for x in (0, 1))))

lattice = lambda w, quantum, price: w * (CALL_Q if quantum else CALL) / two(price)
key_only = lambda w, quantum: loss(lattice(w, quantum, DSA_Q if quantum else DSA))
print("\n== 4. The key-only term over 2^23 keys, by the linear rule: at 2^128 calls; calls from which it is void")
print("work for a call | on bytes: classical | quantum, depth 2^40 gates | three times, on the code: classical | quantum")
READINGS = [("one call", lambda s, x: 1), ("the dearest of section 3 in blocks, for all calls", lambda s, x: dearest(1, 1, 256))]
READINGS += [("by game and kind of call, in " + name.split()[0], lambda s, x, u=u: dearest(s, x, u)) for name, u in UNITS]
for name, w in READINGS:
    print("%s | %s" % (name, " | ".join("%s; %s" % (total(k * key_only(CALLS * w(s, x), x)), reaches(lambda q: k * key_only(q * w(s, x), x)))
                                        for s, k in ((1, 1), (0, 3)) for x in (0, 1))))
for name, k in (("honestly made keys", 6), ("chosen keys", 8)):
    search = lambda x, among=CHALLENGES: loss(4 * k * k * x / among)
    print("generic search, %s, %d calls in %d layers for each: %s at 2^128 calls in 2^32 layers, void once calls times layers reach %s; among 2^225, %s and %s"
          % (name, k, k, power(search(CALLS * LAYERS)), reaches(search), power(search(CALLS * LAYERS, two(225))), reaches(lambda x: search(x, two(225)))))
print("on the code, on independent functions, among 256 machines (calls of Moves/Algorithm and ChosenMoves/Algorithm, and those of the caller).")
print("From the first call in superposition on, the own calls too take their values from the polynomial.")
print("keys | own calls | products read at | calls from which the sum is void at one gate for a product | gates for a product from which the first call voids it")
stride = 1576 * 256 + 435600 + 4522 * 1926
for name, k, own in (("honestly made keys", 6, 4522 * 3 + 256 + stride * 256 + (12 + stride) * STEPS + 3 * (6 * STEPS + 256)),
                     ("chosen keys", 8, 4522 * 3 + stride * 256 + (20 + stride) * STEPS + 4 * 7 * STEPS)):
    for how, price in (("the quantum price, all", DSA_Q), ("the price of their kind", DSA)):
        at = lambda q, gates: 3 * loss(gates * (independent(k * q, own)[0] / two(DSA_Q) + independent(k * q, own)[1] / two(price)))
        print("%s | %s | %s | %s | %s" % (name, power(own), how, reaches(lambda q: at(q, 1)), reaches(lambda g: at(1, g))))

print("\n== 5. Each KEM term at the work of the solvers, at 2^128 calls, with a start and one challenge to a key at each step")
print("work for a call | classical: lattice; coins | 2^32 layers: coins; lattice; coins at 8 layers for each | at one key of ML-KEM, among 256 and 2^15 machines: classical lattice | 2^32 layers, coins | both terms void in full depth from")
for name, w in READINGS:
    a, b = CALLS * w(1, 0), CALLS * w(1, 1)
    one = [2 ** 8 * STEPS * n for n in (256, 2 ** 15)]  # the factor of RealKem/OneKey: challenges times machines
    print("%s | %s; %s | %s; %s; %s | %s | %s | %s" % (
        name, power(STEPS * lattice(a, 0, KEM)), power(STEPS * a * two(-256)), power(coins(LAYERS, b)), power(STEPS * lattice(b, 1, KEM_Q)), power(coins(8 * LAYERS, b)),
        "; ".join(total(c * lattice(a, 0, KEM)) for c in one), "; ".join(total(coins(LAYERS, b, c)) for c in one),
        reaches(lambda q: 2 * coins(q, q * w(1, 1)))))

# 6. Depth. The circuit of a solver has 2 k layers for each layer of the adversary (Hop.Algorithm in the statements). Stream.fill gives each
# word its rank among the accepted words. A counter that passes over the words in sequence takes at least one gate of depth for a word.
# A tree of adders takes two sweeps, here with ripple adders of depth 2 w + 4 on w bits. The routine runs twice, and a call has depth 2^10.
LEAN = CALC.parent.parent / "lean"
GAMES = [LEAN / d for d in ("MoulinMajority/Sealed/OnBytes", "MoulinHelped/Sealed/OnBytes", "ties/Refine/MoulinSealedBound", "ties/Refine/MoulinHelpedSealed")]
FORMS, NAMES, DEPTH = ("Keys", "Chosen", "Moves", "ChosenMoves"), {4: "four", 6: "six", 8: "eight"}, 2 ** 10
CIRCUIT = re.compile(r"Hop\.Algorithm L\.ν \(fun _ => false\) code side \(2 \* (\d) \* q\) \(2 \* (\d) \* d\)")
layers = {}
for g in GAMES:
    for form in FORMS:
        for f in sorted((g / form).rglob("*Statement.lean")):
            layers.setdefault(form, set()).update(2 * int(d) for _, d in CIRCUIT.findall(f.read_text()))
layers = {form: ks.pop() for form, ks in layers.items() if len(ks) == 1}
kept = {re.search(r"def Stream\.kept .*\n.*List\.range \(2 \^ (\d+) \+ (\d+)\)", (LEAN / d / "Model/Bytes/Encoding.lean").read_text()).groups() for d in ("MoulinMajority", "MoulinHelped")}
WORDS = max(2 ** int(a) + int(b) for a, b in kept)


def ranks(flags, down=True):
    """Exclusive prefix sums by an up-sweep and a down-sweep, and the depth of their adders."""
    a, n, depth, step = list(flags), len(flags), 0, 1
    while step < n:
        for i in range(2 * step - 1, n, 2 * step):
            a[i] += a[i - step]
        depth, step = depth + 2 * step.bit_length() + 4, 2 * step
    a[-1] = 0
    while step > 1 and down:
        step //= 2
        for i in range(2 * step - 1, n, 2 * step):
            a[i - step], a[i] = a[i], a[i] + a[i - step]
        depth += 2 * n.bit_length() + 4
    return a, depth


tree = lambda levels: sum(2 * j + 4 for j in range(1, levels + 1)) + levels * (2 * (levels + 1) + 4)
rng = random.Random(1)
toys = [[rng.random() < 0.9 for _ in range(2 ** e)] for e in (3, 7, 12)]
agrees = lambda down: all(ranks(x, down) == ([sum(x[:i]) for i in range(len(x))], tree(len(x).bit_length() - 1)) for x in toys)
TREE = tree((WORDS - 1).bit_length()) + 2 * P.bit_length() + 4 + 1  # the sweeps, the test of a word and one look-up by index, as one gate
WORK = CALLS * dearest(1, 1, 256)
print("\n== 6. The search on coins at the work and the depth of the solvers, at 2^128 calls in 2^32 layers and one challenge to a key for each start")
print("words that a fill reads: %s; depth of a fill by prefix sums: %d gates; toy against the counter: %s; control, no down-sweep: %s"
      % (power(WORDS), TREE, "pass" if agrees(True) and len(kept) == 1 else "WRONG", "DID NOT FAIL" if agrees(False) else "fails, as it must"))
print("game | depth for each layer | bits | each term at 2^59 starts; at 2^31 | two; four; six terms at 2^59 | two; six void from calls times layers | key-only search among 2^225, once; void from; three times; void from")
for form in ("Keys", "Moves", "ChosenMoves"):
    k = layers[form]
    for name, d in (("the adversary's", 1), ("%d layers" % k, k), ("with prefix sums", k + 2 * TREE / DEPTH), ("with a pass in sequence", k + 2 * WORDS / DEPTH)):
        one, per = coins(d * LAYERS, WORK), WORK / CALLS
        search = lambda x: loss(4 * max(d, k) * x * per / two(225))
        print("%s | %s | %.1f | %s; %s | %s | %s | %s" % (
            form, name, log2(d), total(one), total(coins(d * LAYERS, WORK, 2 ** 31)), "; ".join(total(n * one) for n in (2, 4, 6)),
            "; ".join(reaches(lambda x: n * coins(d, x * per)) for n in (2, 6)),
            "; ".join(y for n in (1, 3) for y in (total(n * search(CALLS * LAYERS)), reaches(lambda x: n * search(x))))))
short = 2 ** 21 * 2 ** P.bit_length() / P  # the words that hold 2^21 values below P
print("on the code, with no spare table, both terms: %s for a pass over all words, %s for one that stops after %s words"
      % (*(total(2 * coins((4 + 2 * w / DEPTH) * LAYERS, CALLS * dearest(0, 1, 256))) for w in (WORDS, short)), power(short)))

one_key = lambda d: "; ".join(power(2 * coins(d * LAYERS, WORK, 2 ** 8 * 2 ** 31 * n)) for n in (256, 2 ** 15))
print("at 2^31 starts and all challenges: both terms at one key among 256 and 2^15 machines, in six layers %s, with the pass %s; six terms with the pass %s"
      % (one_key(6), one_key(6 + 2 * WORDS / DEPTH), power(6 * coins((6 + 2 * WORDS / DEPTH) * LAYERS, WORK, 2 ** 8 * 2 ** 31))))
print("with 2^8 blocks as a step, each term at 2^59 starts: %s; in four layers %s; with the pass %s" % tuple(power(coins(d * LAYERS, WORK / 2 ** 8)) for d in (1, 4, 4 + 2 * WORDS / DEPTH)))
print("on independent functions both terms are void, at four calls for each call and these three depths, from %s calls"
      % "; ".join(reaches(lambda q: 2 * coins(d * LAYERS, 16 * q * q)) for d in (1, 4, 4 + 2 * WORDS / DEPTH)))

# The pages. Each row or header that prints the search on coins in depth at the work of the relay names a fill in sequence, and gives
# the figure in the layers of its own circuits, for the number of terms that it adds.
PRINTS = re.compile(r"depth of the solvers as that of|2\^-(9|10|11|12) at the work (of the solvers|that the relay)|2\^-4[56] (classically )?and 2\^-1[12]|for coins gives 2\^-12")
TERMS = ((r"2\^-12 and 2\^-40|2\^-46 and 2\^-12|for coins gives 2\^-12", 1), (r"2\^-10 at the work of the solvers", 4), (r"2\^-9 at the work of the solvers", 6), ("", 2))
FIGURE = re.compile(r"(?:which become|layer make (?:it|them|the first)) 2\^-([\d.]+)|2\^-([\d.]+) in (?:the|their) layers")
ENDS, SAYS, PASS = re.compile(r"(?:2\^-8,|with a) void from about 2\^(\d+)"), re.compile(r"[Tt]he (\w+) layers of their circuits"), re.compile(r"(?:costs|puts) (\d+) bits")


def priced(text, k):
    n = next(n for pattern, n in TERMS if re.search(pattern, text))
    figures = [float(a or b) for a, b in FIGURE.findall(text)]
    return (bool(re.search(r"(pass|filled) in sequence", text)) and all(w == NAMES[k] for w in SAYS.findall(text))
            and len(figures) > 0 and all(abs(x + log2(n * coins(k * LAYERS, WORK))) <= 0.5 for x in figures)
            and all(int(v) == round(160 - log2(2 * coins(k * LAYERS, WORK))) for v in ENDS.findall(text))
            and all(int(b) == round(log2(k + 2 * WORDS / DEPTH)) for b in PASS.findall(text)))


pages = [(layers[form], " ".join(x.split())) for g in GAMES for form in FORMS for f in sorted((g / form).rglob("*")) if f.name == "TOPS.txt" or f.name.endswith("Statement.lean")
         for x in (f.read_text().splitlines() if f.suffix == ".txt" else [f.read_text().split("-/")[0]])]
pages = [(k, x) for k, x in pages if PRINTS.search(x)]
lower = lambda m: m.group(0).replace(m.group(1) or m.group(2), "%g" % (float(m.group(1) or m.group(2)) + 2))
print("layers in the statements: %s" % ", ".join("%s %d" % (form, layers[form]) for form in FORMS))
print("rows and headers that print such a figure price the depth: %s" % ("pass" if len(pages) >= 60 and all(priced(x, k) for k, x in pages) else "FAILED"))
print("controls, on some page: each figure 2 bits smaller; the figure in layers left out; the pass at 11 bits: %s" % "; ".join(
    "DID NOT FAIL" if x else "fails, as it must" for x in (any(priced(FIGURE.sub(lower, x), k) for k, x in pages), any(priced(FIGURE.sub("", x), k) for k, x in pages),
                                                   not any("13 bits" in x for k, x in pages) or any(priced(x.replace("13 bits", "11 bits"), k) for k, x in pages if "13 bits" in x))))


# 7. Each solver of IND-CCA2 on bytes runs behind the relay, which answers a call on a stream by Stream.fill. For each byte, this lists the
# accepted words again and finds the place of the word. security/resets-moulin-majority-work.py counts the tests and checks the count on toys.
BEHIND = re.compile(r"\(relay T K G α\)\.comp \(\(RealKem\.solver K named ")
fills = lambda relay, base: "Stream.fill" in relay or ("OnBytes.back" in relay and "Stream.fill" in base)
print("\n== 7. The two KEM terms together at the relay as written, for calls that read a whole stream, with a start and one challenge to a key at each step")
for design in ("MoulinMajority", "MoulinHelped"):
    base = (LEAN / design / "Sealed/OnBytes/Relay.lean").read_text()
    for game in sorted(f.parent.parent for f in (LEAN / design / "Sealed/OnBytes").glob("*/RealKem/Reduction.lean")):
        relay, named = (game / "Relay.lean").read_text(), (game / "Algorithm/Statement.lean").read_text()
        print("%s, the solvers run behind a relay that fills streams: %s" % (game.relative_to(LEAN), "pass" if BEHIND.search(named) and fills(relay, base) else "WRONG"))
print("controls, solvers with no relay; a relay that fills nothing: %s" % "; ".join("DID NOT FAIL" if x else "fails, as it must" for x in (
    BEHIND.search(named.replace("(relay T K G α).comp ", "")), fills(relay.replace("Stream.fill", ""), ""))))
counted = next(l for l in (CALC / "security/resets-moulin-majority-work.out").read_text().splitlines() if l.startswith("P | "))
TESTS = two(float(counted.split("|")[2].split("2^")[2]))
assert STRING * WORDS < TESTS  # the filter of Stream.kept alone, for each byte
CORE, CORE_Q = (float(x) for x in next(l for l in TABLE if l.startswith("| ML-KEM-1024, MLWE |")).split("|")[4:6])
indexed = dearest(1, 1, 256)
print("tests for a call: %s; the blocks of section 3: %s" % (power(TESTS), power(indexed)))
print("a test costs | blocks for a call: classical; in superposition | bits lost | coins at 2^128 calls; void from | in 2^32 layers; void from calls times layers | lattice price | classical; void from | quantum; void from")
for name, gates, prices in (("nothing (indexed tables)", 0, 0), ("nothing (indexed tables)", 0, 1), ("one gate", 1, 0), ("one block", 2, 1)):
    w = [(indexed, dearest(0, x, 256) + (1 + x) * TESTS / (CALL, CALL_Q)[x], dearest(0, x, 256) + (1 + x) * TESTS)[gates] for x in (0, 1)]
    solve = lambda q, x: 2 * STEPS * (q * w[x] / two((CORE, CORE_Q)[x]) if prices else lattice(q * w[x], x, (KEM, KEM_Q)[x]))
    print("%s | %s; %s | %.1f; %.1f | %s; %s | %s; %s | %s | %s; %s | %s; %s" % (
        name, *map(power, w), *(log2(x / indexed) for x in w),
        total(2 * STEPS * CALLS * w[0] * two(-256)), reaches(lambda q: 2 * STEPS * q * w[0] * two(-256)),
        total(2 * coins(LAYERS, CALLS * w[1])), reaches(lambda q: 2 * coins(1, q * w[1])),
        "core-SVP, a block as one unit" if prices else "gates", total(solve(CALLS, 0)), reaches(lambda q: solve(q, 0)), total(solve(CALLS, 1)), reaches(lambda q: solve(q, 1))))
tables = lambda n, price: (price - log2(n * STEPS / 2)) / 2  # n terms, each at q (q - 1) / 2 tests for q new points
print("the tables of private oracles as updated functions, classical calls that void two; four; six terms: %s"
      % ", ".join("%s at %.1f bits" % ("; ".join("2^%.1f" % tables(n, p) for n in (2, 4, 6)), p) for p in (CORE, CORE_Q, KEM, KEM_Q)))

# The pages. Each row or header that prints the search on coins at the work of the solvers gives the bits that the relay as written takes,
# and the calls from which the tables void its terms. The two pages give the voids at the core-SVP prices.
SHOWN = re.compile(r"2\^-(4[3-6]|9|1[012]) (at the|and ends it at about 2\^17)|2\^-4[4-6] (classically )?and|for coins gives 2\^-12")
LOST = re.compile(r"whole stream, about (\d+) more bits (?:classically and (\d+) )?.*? and (\d+) (?:and (\d+) )?at one block")
VOID = re.compile(r"void these terms at 2\^59 starts from about 2\^(\d+) classical calls(?: at new points)? at the (quantum )?core-SVP estimate(?:,? and (?:from )?2\^(\d+))?")
THEN = re.compile(r"then gives (each advantage )?2\^-(\d+) and 2\^-(\d+), or 2\^-(\d+) and a void(?: from about 2\^(\d+))?")
work = lambda x, unit: dearest(0, x, 256) + (1 + x) * TESTS / (1 if unit else (CALL, CALL_Q)[x])
bits = lambda x: tuple(round(log2(work(x, u) / indexed)) for u in (0, 1))
rows = [((6 if "ties" in g.parts else 4) if "Filed" in f.parts else 2, " ".join(x.split()))
        for g in GAMES for form in FORMS for f in sorted((g / form).rglob("*")) if f.name == "TOPS.txt" or f.name.endswith("Statement.lean")
        for x in (f.read_text().splitlines() if f.suffix == ".txt" else [f.read_text().split("-/")[0]])]
rows = [(n, x) for n, x in rows if LOST.search(x) or ("coins" in x and SHOWN.search(x))]


def told(n, text):
    m, v, t, quantum = LOST.search(text), VOID.search(text), THEN.search(text), "uantum" in text.split()[0]
    if not (m and v):
        return False
    ok = ((int(m[1]), int(m[3])), (int(m[2]), int(m[4]))) == (bits(0), bits(1)) if m[2] else (int(m[1]), int(m[3])) == bits(quantum)
    ok = ok and int(v[1]) == round(tables(n, CORE_Q if v[2] else CORE)) and (int(v[3]) == round(tables(n, CORE_Q)) if v[3] else bool(v[2]) == quantum)
    if t:
        k = 1 if t[1] else 2
        plain = lambda u: k * STEPS * CALLS * work(0, u) * two(-256)
        ok = ok and [int(t[i]) for i in (2, 3, 4)] == [round(-log2(y)) for y in (plain(0), k * coins(LAYERS, CALLS * work(1, 0)), plain(1))]
        ok = ok and coins(LAYERS, CALLS * work(1, 1)) >= 1 and (not t[5] or int(t[5]) == round(-log2(2 * coins(1, work(1, 1)))))
    return ok


swap = lambda *pairs: lambda x: re.sub("|".join(re.escape(a) for a, _ in pairs), lambda m: dict(pairs)[m[0]], x)
edits = (lambda x: LOST.sub("", x), swap((" and 24 ", " and 23 "), (" and 25 ", " and 26 ")), swap(("about 6 more", "about 5 more"), ("about 4 more", "about 3 more")),
         lambda x: VOID.sub(lambda m: m[0].replace(m[1], str(int(m[1]) + 1), 1), x))
print("%d rows and headers print such a figure, and each gives these figures: %s" % (len(rows), "pass" if all(told(*r) for r in rows) else "FAILED"))
print("controls, on some page: the clause left out; the bits at one block moved; the bits at one gate moved; the void by tables moved; a figure of the search moved: %s" % "; ".join(
    "DID NOT FAIL" if y else "fails, as it must" for y in [any(told(n, f(x)) for n, x in rows) for f in edits] + [any(told(n, x.replace("or 2^-2", "or 2^-3")) for n, x in rows if THEN.search(x)) or not any(THEN.search(x) for n, x in rows)]))
ends = [int(price - log2(2 * STEPS * w) + half) for price, w, half in ((CORE, work(0, 1), 0.5), (CORE_Q, work(1, 1), 0), (CORE, indexed, 0.5), (CORE_Q, indexed, 0.5))] + [round(tables(2, CORE))]
cites = lambda text, want: all("2^{%d}" % e in text for e in want)
lines = [next(l for l in (CALC.parent.parent / f).read_text().splitlines() if "core-SVP prices" in l and "majority-sealed-terms.py" in l) for f in ("proofs/resets-moulin-majority.md", "code/moulin/helped/README.md")]
print("the two pages give these voids: %s; control, one moved: %s" % ("pass" if cites(lines[0], ends) and cites(lines[1], ends[:2] + ends[4:]) else "FAILED",
                                                                     "DID NOT FAIL" if cites(lines[0].replace("2^{145}", "2^{147}"), ends) else "fails, as it must"))
deep = [round((256 - log2(8 * STEPS * w)) / 2) for w in (indexed, work(1, 0), work(1, 1))]  # two terms 4 d q w STEPS / 2^256 at d = q
lines = [l for f in ("lean/GUIDE-moulin.md", "ideas/methods/formal-methods.md") for l in (CALC.parent.parent / f).read_text().splitlines() if "at one block for a test" in l]
print("in full depth both terms are void from 2^%d calls on indexed tables, 2^%d at one gate a test and 2^%d at one block; %d lines give these: %s; control, one moved: %s" % (
    *deep, len(lines), "pass" if lines and all(cites(l, deep) for l in lines) else "FAILED", "DID NOT FAIL" if any(cites(l.replace("2^{73}", "2^{75}"), deep) for l in lines) else "fails, as it must"))
