#!/usr/bin/env python3
"""Work of the Lean solvers for majority Moulin under the sealed layer, on bytes and with falls, as their definitions evaluate.

Run: python3 resets-moulin-majority-work.py
It serves proofs/resets-moulin-majority.md (adaptive corruption, what is checked), proofs/moulin-majority.md (section 9),
security/ladder-hidden.md, ideas/methods/formal-methods.md and ideas/test-hidden/moulin-helped.md. Section 4 reads that the other sealed games,
those of helped Moulin among them, have the definitions that sections 1 and 2 count. Section 6 counts calls times steps, and calls times calls.
The definitions are those of lean/MoulinMajority/Sealed/Adaptive/OnBytes (Reduction, Process, Relay), of Sealed/Adaptive/Party.lean and of
Stream.fill in lean/MoulinMajority/Model/Bytes/Game.lean. A step is one test on an entry of a list or on the argument of an updated
function. Arguments are evaluated before a call and a function at each read, and tests on the bounds of arrays do not count.
A call of a private oracle is free, but for the last lines of section 6.
Toys keep the data as these definitions do, and each counts the tests of one strategy of the adversary that keeps the budget. The first
has no fall and labels in place of hashes, starts from a ready batch, and counts the scans of one list alone. So the counts are lower
bounds on the work, and no earlier void is excluded.
The prices of ML-DSA-65 are the stored core-SVP ones of margins/tables.out, with a step read as one unit. At the quantum price the steps
of the solver count as classical, and a circuit for a call runs twice.
"""
import random
import re
from bisect import bisect_left
from fractions import Fraction
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CLASSICAL, QUANTUM = float(row[4]), float(row[5])  # the columns Core and Core, quantum
Q = 8380417
P = 240 * Q * 2 ** 13 + 1  # lean/Moulin/Statement/Field.lean
verdict = lambda b: "pass" if b else "WRONG"
control = lambda b: "DID NOT FAIL" if b else "fails, as it must"


def void(price, keys):
    """log2 of the work at which the sum of the losses (loss in lean/MoulinMajority/Statement.lean) reaches 1."""
    return price + log2((1 / keys - 2.0 ** -133) / 1.07) * 512 / 511


VOIDS = [void(p, k) for k in (2 ** 23, 1) for p in (CLASSICAL, QUANTUM)]
print("prices: 2^%.1f classical, 2^%.1f quantum; work that voids the sum over 2^23 keys: 2^%.2f, 2^%.2f; one key: 2^%.2f, 2^%.2f" % (CLASSICAL, QUANTUM, *VOIDS))


# 1. Nested processes. Each step wraps the processes of its machine in Books.mended, which looks up the list said as it stood at that step.
class Books:
    def __init__(self, strict, index):
        self.strict, self.index, self.tests, self.said, self.places = strict, index, 0, 0, {}
        self.procs = ("update", None, 0, {"th": "ready", "phase": {}, "phases": ("update", None, 0, "load")})

    def lookup(self, key, length):
        """List.lookup in said at this length, newest entry first."""
        at = self.places.get(key, [])
        j = bisect_left(at, length)
        self.tests += 1 if self.index else length - at[j - 1] if j else length

    def mended(self, a, length):
        self.lookup(a["th"], length)
        return dict(a, phases=("told", a["phases"], length, a["phase"]))

    def process(self, node, p):
        wraps = []
        while node and (node[0] == "wrap" or node[2] != p):
            self.tests += node[0] == "update"
            wraps += [node[2]] if node[0] == "wrap" else []
            node = node[1]
        a = node and node[3]
        for length in reversed(wraps) if a else ():
            a = self.mended(a, length)
        return a

    def phase(self, a, k):
        """memory.phases k. A strict run forms the argument of told also where the phase is absent."""
        node, wraps = a["phases"], []
        while node and (node[0] == "told" or node[2] != k):
            self.tests += 1
            wraps += [node] if node[0] == "told" else []
            node = node[1]
        for w in wraps if k and (node or self.strict) else ():
            self.lookup(w[3].get(k - 1, 0), w[2])
        return node and node[3]

    def copy(self, p, new):  # giving on Order.copy
        d = ("wrap", self.procs, self.said)
        self.procs = ("update", d, new, self.process(d, p)) if self.process(d, new) is None else d

    def request(self, p, k, attempts):  # stepping on Feed.sign, for an approved request
        self.mended(self.process(self.procs, p), self.said)  # Proc.reads
        d = after = ("wrap", self.procs, self.said)
        a, th = self.process(d, p), ("opening", attempts)    # Desk.give
        self.phase(a, 0)                                     # ready in Proc.take
        self.phase(a, k + 1)                                 # faceOf in Proc.inner
        self.phase(a, 0)                                     # step
        sent = self.phase(a, k + 1) is None and attempts != ()  # sign
        b = dict(a, phases=("update", ("update", a["phases"], 0, "load"), k + 1, "run"), phase={**a["phase"], k: th}) if sent else a
        self.phase(b, k + 1)                                 # faceOf after the inner step
        if sent:
            after = ("update", d, p, b)
        self.procs = after
        self.process(d, p)                                   # the match in giving
        b = self.process(after, p)
        if sent:                                             # truly and tagged
            self.phase(b, k + 1)
            self.places.setdefault(th, []).append(self.said)
            self.said += 1
        self.phase(self.process(self.procs, p), k + 1)       # Desk.face
        return sent


def play(copies, refused, strict=True, index=False):
    """Copies of the ready batch with 32 requests each, and then requests for no attempt to the first process, which it refuses."""
    b = Books(strict, index)
    for c in range(1, copies + 1):
        b.copy(0, c)
        assert all([b.request(c, k, (k,)) for k in range(32)])
    assert not any([b.request(0, 0, ()) for _ in range(refused)])
    return b.tests


def cubic(num, den, **how):
    """The share num / den of the steps fills the list. The count is a cubic in the steps. It is fitted on four sizes and must meet a fifth."""
    y = [play(num * j, 33 * (den - num) * j, **how) for j in range(1, 6)]
    for _ in range(3):
        y = [v - u for u, v in zip(y, y[1:])]
    return Fraction(y[0], 6 * (33 * den) ** 3), y[0] == y[1]


def formula(x, fill, reads):
    """The list grows by r = 32/33 entries a step over x M steps. A read of an old process or of its phases scans it once for each step so far."""
    r = Fraction(32, 33)
    return r * x ** 3 / 6 * (fill * r + 1 - r) + reads * r * x * (1 - x) / 2


print("\n== 1. Nested processes: c M^3 tests for M steps")
print("evaluation | share of the steps that fills the list | c | the toy is cubic and meets the formula | tests at 2^59 steps | steps that void the sum, and one key: classical; quantum")
for name, strict, fill, reads in (("strict", True, 2, 9), ("told formed only where the phase exists", False, 0, 5)):
    for num, den in ((1, 2), (4, 7)):
        c, fits = cubic(num, den, strict=strict)
        at = [(v - log2(c)) / 3 for v in VOIDS]
        print("%s | %d/%d | %.4f | %s | 2^%.1f | 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f"
              % (name, num, den, c, verdict(fits and c == formula(Fraction(num, den), fill, reads)), log2(c) + 177, *at))
print("control, the list under an index: %s" % control(cubic(1, 2, index=True)[0] == formula(Fraction(1, 2), 2, 9)))
print("the caps allow 2^59 steps")


# 2. The relay answers a call for a stream under a run key by Stream.fill. For each byte it lists the accepted words again and finds the place of the word.
def toy_fill(m, words, length, seed, kept_once=False):
    rng, bits = random.Random(seed), m.bit_length()
    w = (bits + 7) // 8
    u = [rng.randrange(256) for _ in range(max(length, w * words))]
    tests, kept = 0, None
    for p in range(length):
        if kept is None or not kept_once:
            kept = [i for i in range(words) if int.from_bytes(bytes(u[w * i:w * i + w]), "little") % 2 ** bits < m]
            tests += words
        tests += kept.index(p // w) + 1 if p // w in kept else len(kept)
    return tests


def fill(m, words, length):
    """The tests of the filter, and the mean of those of idxOf."""
    bits = m.bit_length()
    w, rate = (bits + 7) // 8, m / 2 ** bits
    inside = min(words, length / w)
    found = rate * (rate * (inside - 1) / 2 + 1) + (1 - rate) * rate * (words - 1)
    return length * words, w * inside * found + (length - w * inside) * rate * words


sizes = ((59, 200, 300), (251, 300, 900), (3329, 256, 768), (61001, 256, 400), (7681, 128, 1024))
meets = lambda once: all(abs(sum(toy_fill(*s, seed, once) for seed in range(8)) / 8 / sum(fill(*s)) - 1) < 0.01 for s in sizes)
print("\n== 2. The relay, for one call on a stream of 2^25 bytes with 2^22 + 1024 words")
print("toy at %d sizes, mean of 8 streams, within 1%%: %s" % (len(sizes), verdict(meets(False))))
print("control, the accepted words listed once: %s" % control(meets(True)))
print("modulus | tests for a byte, in the mean | for the whole stream: the filter; with idxOf | calls that read the whole stream and void the sum, and one key, with no step: classical; in superposition")
for name, m in (("P", P), ("q", Q)):
    a, b = fill(m, 2 ** 22 + 1024, 2 ** 25)
    print("%s | 2^%.2f | 2^%.2f; 2^%.2f | 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f" % (name, log2(a + b) - 25, log2(a), log2(a + b), *(v - log2(a + b) - i % 2 for i, v in enumerate(VOIDS))))
print("by the filter alone: 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f" % tuple(v - log2(a) - i % 2 for i, v in enumerate(VOIDS)))
print("a whole stream is 2^%.1f permutations of SHAKE256; calls that read its first 136 bytes alone: 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f"
      % (log2(2 ** 25 / 136), *(v - log2(136 * (2 ** 22 + 1024)) - i % 2 for i, v in enumerate(VOIDS))))


# 3. At a fall, Books.settling puts two streams in front of one list and a run key behind another, for each session and standing party.
# Shelf.ask finds the key of a call in the second list and then its streams in the first.
def toy_scan(n, falls, sessions, index=False):
    keys, streams = [], []
    for j in range(falls):
        for rid in range(sessions):
            for k in range(j, n):
                streams[:0] = [(rid, k, j), (rid, j, k)]
                keys.append((rid, j, k))
    return max(2 if index else keys.index(x) + 1 + streams.index(x) + 1 for x in keys)


shown = lambda n, falls, sessions: sessions * (falls * n - falls * (falls - 1) // 2)
meets = lambda index: all(0 <= 2 * shown(*s) - toy_scan(*s, index) <= 1 for s in ((5, 2, 3), (7, 3, 6), (9, 4, 11)))
print("\n== 3. The scan for a call on streams, after sessions of two steps each and then 63 falls among 128 machines")
print("toy at 3 sizes: %s; control, both lists under an index: %s" % (verdict(meets(False)), control(meets(True))))
print("steps | tests for a call under the oldest key | classical calls whose scans void the sum, and one key")
for m in (59, 50, 40):
    scan = log2(2 * shown(128, 63, 2 ** (m - 1)))
    print("2^%d | 2^%.1f | 2^%.1f, and 2^%.1f" % (m, scan, VOIDS[0] - scan, VOIDS[2] - scan))


# 4. The other sealed games. A refused input leaves the wrapped processes in place, so each read of an old process scans the list once for each step so far.
LEAN = CALC.parent.parent / "lean"
WRAP, LOOK = "procs := fun p => (d.procs p).map (b.mended i)", "b.said.lookup ("
KEEP = re.compile(r"← a\.take .* \| pure \((\{\}|\(\.nothing, none\)), d\)$", re.M)  # a refused input returns the desk as it came


def definition(text, name):
    lines = text[text.index("def " + name):].splitlines()
    return "\n".join(lines[:next(i for i, l in enumerate(lines) if i and not l.startswith(" "))])


def nests(reduction, process):
    return WRAP in reduction and LOOK in definition(reduction, "Books.mended") and bool(KEEP.search(process))


print("\n== 4. The same definitions in the other games")
for design in ("MoulinMajority", "MoulinHelped"):
    for r in sorted((LEAN / design / "Sealed").rglob("Reduction.lean")):
        if "def Books.mended" in r.read_text():
            pair = r.read_text(), next(f.read_text() for f in sorted(r.parent.glob("*.lean")) if "def Desk.step" in f.read_text())
            print("%s wraps at each step: %s" % (r.parent.relative_to(LEAN), verdict(nests(*pair))))
print("control, no wrap: %s" % control(nests(pair[0].replace(WRAP, "procs := d.procs"), pair[1])))
same = lambda f, name, edit="": definition((LEAN / "MoulinMajority" / f).read_text(), name) == definition((LEAN / "MoulinHelped" / f).read_text(), name) + edit
print("Stream.fill and Stream.kept of helped Moulin are those of majority Moulin: %s; control, one changed: %s"
      % (verdict(same("Model/Bytes/Game.lean", "Stream.fill") and same("Model/Bytes/Encoding.lean", "Stream.kept")), control(same("Model/Bytes/Game.lean", "Stream.fill", " "))))
least = Fraction(3, 16)  # half of the steps fill the list, and each of the others reads the old process three times (once in the step of the desk, and twice after it)
print("with no copy, three reads for a refused input: 2^%.1f tests at 2^59 steps; steps that void the sum, and one key: 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f"
      % (log2(least) + 177, *((v - log2(least)) / 3 for v in VOIDS)))
a = fill(P, 2 ** 22 + 1024, 2 ** 25)[0]
print("the filter at one gate a test, calls that void the sum: 2^%.1f classical (Gates), 2^%.1f in superposition (quantum sieve)"
      % (void(float(row[7]), 2 ** 23) - log2(a), void(float(row[8]), 2 ** 23) - log2(a) - 1))


# 5. With key generation on the code and no cap in the goal (Keys/Fresh, Keys/Starts, Moves/Fresh and Moves/Starts under
# lean/ties/Refine/MoulinSealedBound), the cap on keys bounds the starts of key generation, and one key takes a start at each honest member.
strict, lazy = (log2(formula(Fraction(1, 2), *how)) for how in ((2, 9), (0, 5)))
steps = lambda price, cap, c: (void(price, cap) - c) / 3
print("\n== 5. The cap on keys as a count of starts of key generation, among 25 members")
print("honest members | bits of the factor 1.07 R for one key | steps that void one key, strict: classical; quantum, and with told formed late | keys in 2^23 starts")
for honest in (17, 25):
    print("%d | %.1f | 2^%.1f; 2^%.1f, and 2^%.1f; 2^%.1f | 2^%.1f"
          % (honest, log2(1.07 * honest), *(steps(p, honest, c) for c in (strict, lazy) for p in (CLASSICAL, QUANTUM)), log2(2 ** 23 // honest)))
print("least R at which 2^59 steps void the sum: %d strict, %d with told formed late"
      % tuple(next(r for r in range(1, 99) if steps(CLASSICAL, r, c) <= 59) for c in (strict, lazy)))
print("control, one start for one key: %s" % control(round(steps(CLASSICAL, 1, strict), 1) == round(steps(CLASSICAL, 17, strict), 1)))


# 6. Calls. On its first reply a rounding party binds one seed for each candidate, and Aid.serve appends an entry to the list sown for each.
# Shelf.seed tests all entries for a call that binds a seed which was never released. No copy, repeated draw or fall is needed.
# A fresh call of H tests the 16 updates that Cover.put makes for each opened attempt of the key (lean/Moulin/Model/Reduction.lean).
def toy_miss(sessions, candidates, once=False):
    """Tests of one call at an unknown seed, for each step, after sessions of a start and a first reply."""
    sown, steps = [], 0
    for s in range(sessions):
        steps += 2
        for _ in range(candidates):                          # dealing asks Aid.bindSeed at each place
            if not once or s not in sown:
                sown = sown + [s]
    return Fraction(sum(1 for x in sown if x is not None), steps)


def toy_table(calls, index=False):
    """keeps in lean/Common/Oracle.lean: a new point is tested against each earlier update."""
    table, tests = None, 0
    for z in range(calls):
        node = None if index else table
        while node:
            tests, node = tests + 1, node[1]
        table = (z, table)
    return tests


BINDS = re.compile(r"\(places \w+\.t i\)\.mapM fun c => \(?aid \(\.bindSeed")
GROWS, SCANS, ASKS = "sown := u.sown ++ [(x, y)]", "u.sown.find? ", "| .bindSeed y n i c => (u.seed y i c).elim"


def sows(r, drop=""):
    """The reduction binds each place, and its shelf, here or in the folder above, appends and scans. The text drop is cut from both files first."""
    text = lambda f: f.read_text().replace(drop, "")
    shelf = next(text(f) for f in (r, r.parent.parent / r.name) if "def Shelf.seed" in f.read_text())
    return bool(BINDS.search(text(r))) and GROWS in shelf and SCANS in definition(shelf, "Shelf.seed") and ASKS in definition(shelf, "Shelf.ask")


games = [r for d in ("MoulinMajority", "MoulinHelped") for r in sorted((LEAN / d / "Sealed").rglob("Reduction.lean")) if "def Books.mended" in r.read_text()]
SIZES = "if t.slots = 0 then t.attempts else max 4 (t.attempts / 4)", "candidates : ℕ := t.attempts + t.audits", "K ≤ 32"
PLACES = "if i ∈ t.rounders then (List.finRange 64).filter (·.1 < t.candidates) else []"
sizes = all(s in (LEAN / d / "Model/Task.lean").read_text() for d in ("MoulinMajority", "MoulinHelped") for s in SIZES) \
    and all(PLACES in (LEAN / d / "Sealed" / f).read_text() for d in ("MoulinMajority", "MoulinHelped") for f in ("Layer.lean", "OnBytes/Process.lean"))
candidates = lambda attempts, slots: attempts + (max(4, attempts // 4) if slots else attempts)
cover = definition((LEAN / "Moulin/Model/Reduction.lean").read_text(), "Cover.put")
print("\n== 6. Calls times steps")
print("the %d sealed reductions append an entry for each seed and scan them for a call: %s; controls, a reduction without the binding, the append, the scan or the call: %s"
      % (len(games), verdict(all(map(sows, games)) and sizes), control(any(sows(r, cut) for r in games for cut in (".mapM", " ++ [(x, y)]", ".find?", "(u.seed y i c)")))))
print("toy at 3 sizes: %s; control, one entry for a session: %s; Cover.put makes 16 updates: %s"
      % (verdict(all(toy_miss(s, 64) == 32 for s in (3, 7, 20))), control(toy_miss(7, 64, True) == 32), verdict("List.finRange 16" in cover and "update T" in cover)))
batch = 8 * 18 + 17 * 21 + 32 * 17 * 7  # steps of an honest packed batch at 17 of 25 (ties/Refine/MoulinSealedBound/WitnessAtSize.lean)
caps = (3 * 2 ** 23, 2 ** 24, 2 ** 23, 17, 3, 2, 1)  # the forms with key files add two bounds on bytes, or three on the code
row6 = lambda cost: "; ".join(", ".join("2^%.1f" % (void(p, k) - cost - i) for k in caps) for i, p in enumerate((CLASSICAL, QUANTUM)))
print("use | tests for a call, for each step | work at 2^59 steps and 2^128 calls | steps that void at 2^128 calls, for 3 * 2^23, 2^24, 2^23, 17, 3, 2 and 1 terms: classical; in superposition")
for name, rate in (("start and first reply, plain batch of 32", toy_miss(5, candidates(32, 0))), ("start and first reply, packed batch of 32", toy_miss(5, candidates(32, 5))),
                   ("honest signing, the seeds of 17 rounding parties", Fraction(17 * candidates(32, 5), batch))):
    print("%s | 2^%.2f | 2^%.1f | %s" % (name, log2(rate), 187 + log2(rate), row6(128 + log2(rate))))
print("honest signing on one key, calls of H: 2^%.2f tests for each step, void from 2^%.1f steps" % (log2(16 * 32 / batch), VOIDS[2] - 128 - log2(16 * 32 / batch)))
print("the relay, calls that read a whole stream and void the same sums with no step: %s" % row6(log2(sum(fill(P, 2 ** 22 + 1024, 2 ** 25)))))
meets = lambda index: all(toy_table(n, index) == n * (n - 1) // 2 for n in (5, 40, 200))
keeps = definition((LEAN / "Common/Oracle.lean").read_text(), "keeps")
print("a private oracle is an updated function: %s; n new points take n (n - 1) / 2 tests: %s; control, under an index: %s"
      % (verdict("update T z (some v)" in keeps), verdict(meets(False)), control(meets(True))))
print("classical calls at new points that void the sum, and one key, with no step: 2^%.1f, and 2^%.1f" % ((VOIDS[0] + 1) / 2, (VOIDS[2] + 1) / 2))
ties = LEAN / "ties/Refine"
started = [l for f in ("MoulinSealedBound/Keys/Fresh", "MoulinSealedBound/Keys/Starts", "MoulinSealedBound/Moves/Fresh", "MoulinSealedBound/Moves/Starts", "MoulinHelpedSealed/ChosenMoves")
           for l in (ties / f / "TOPS.txt").read_text().splitlines() if any(x in l.split()[0] for x in (".Fresh.", ".Starts.", ".Approved."))]
alone = lambda l: any("one key from about 2^%d" % round(steps(p, 1, strict)) in l for p in (CLASSICAL, QUANTUM))
print("no row that counts starts or approvals gives the steps of one start for one key: %s; control, a planted row: %s"
      % (verdict(started and not any(map(alone, started))), control(not alone("the term of one key from about 2^55"))))
