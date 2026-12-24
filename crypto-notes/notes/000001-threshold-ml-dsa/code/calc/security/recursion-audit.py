#!/usr/bin/env python3
"""Counts for the check of the aggregates' transcripts against known counterexamples to Fiat-Shamir.

Use: python3 recursion-audit.py            (prints the figures of security/recursion-fiat-shamir.md)
     python3 recursion-audit.py --spoil    (control: five inputs are changed, and the checks on them must fail)

Parameters are those of the specifications. Counts on the circuits' matrices and on runs of the verifiers are read from
the reports trace-audit-module.out, trace-audit-ring.out and trace-calls.out in experiments/attacks-moraine/variants.
Depth counts layers of AND gates: XOR is free, and a product in GF(2^256) is one layer. The form on cSHAKE256 is a count
alone, at 17 words a call: a round absorbs eight chaining words, the message and one word of framing, and draws nine
words from its last call and 17 from each further one; a row of w words takes w + 1, a node one call, and there is no name.
"""
import hashlib
import re
import struct
import sys
from math import ceil, log2
from pathlib import Path

SPOIL = "--spoil" in sys.argv
failed = []
cdiv = lambda a, b: -(-a // b)
clog = lambda x: (x - 1).bit_length()


def check(name, got, want):
    if got != want:
        failed.append(name)
    print(f"  check, {name}: " + ("holds" if got == want else f"FAILS, {got} against {want}"))


def report(name):
    return (Path(__file__).resolve().parents[2] / "experiments/attacks-moraine/variants" / name).read_text()


# Circuits by build, name and count of proofs below, and verifiers by name.
CIRCUIT, READS = {}, {}
for build in ("module", "ring"):
    text = report(f"trace-audit-{build}.out")
    for name, k, *x in re.findall(r"  (.*), over (\d+): (\d+) units, (\d+) spare, longest chain (\d+); 2\^(\d+) words less (\d+)", text):
        CIRCUIT[build, name, int(k)] = dict(zip(("units", "spare", "chain", "mu", "cut"), map(int, x)))
    for name, *x, runs in re.findall(r"verifier, (.*): (\d+) words absorbed, (\d+) under a path alone, (\d+) neither; (\d+) rounds, (\d+) after "
                                     r"words of the proof; runs not absorbed \[(.*)\]", text):
        READS[name] = dict(zip(("absorbed", "path", "neither", "rounds", "sent"), map(int, x)), runs=[int(y) for y in re.findall(r"\d+", runs)])
CALLS = [tuple(map(int, x)) for x in
         re.findall(r"system (\d+), .*: (\d+) rounds, (\d+) compressions, (\d+) for the name, (\d+) by eights", report("trace-calls.out"))]

print("0. Counts of the reports")
span = lambda xs: f"{min(xs)} to {max(xs)}"
for kind in ("outer", "wrap", "join"):
    some = [c for key, c in CIRCUIT.items() if key[1].startswith(kind)]
    print(f"  {kind}: {len(some)} circuits, {span([c['units'] for c in some])} hash units, {span([c['spare'] for c in some])} spare, "
          f"longest chain {max(c['chain'] for c in some)}")
some = [c["spare"] for key, c in CIRCUIT.items() if key[1].startswith("outer") and "tree" not in key[1]]
print(f"  outer, over inner proofs: {len(some)} circuits, {span(some)} spare")
for kind, names in (("inner", " each | one | any "), ("middle", " middle "), ("fold", " fold ")):
    some = [r for name, r in READS.items() if re.search(names, name)]
    print(f"  {kind}: {len(some)} verifiers, {span([r['rounds'] for r in some])} rounds, {span([r['sent'] for r in some])} of them after words of the proof; "
          f"words outside transcript and paths {sum(r['neither'] for r in some)}")
for name in ("module each 10", "ring middle 10", "ring fold 10"):
    print(f"  {name}: {READS[name]['path']} of {READS[name]['absorbed'] + READS[name]['path']} words are not absorbed")
check("the rounds that Lean counts for 2^8, 2^10 and 2^12 slots (Aggregate/Inner/Proof/GameBase/Shape.lean)",
      [READS[f"module each {nu}"]["rounds"] for nu in (8, 10, 12)], [766, 834, 911])
check("one round of an inner proof or a fold absorbs no word of the proof, and no word escapes transcript and paths",
      {(" middle " in name, r["rounds"] - r["sent"], r["neither"]) for name, r in READS.items()}, {(False, 1, 0), (True, 0, 0)})

# Inner proofs. table: queries to the key table, words of a row, log2 of its cap. g0, g1: row bits and columns of the
# prover's oracles. levels: (fold, rate, queries). signers, bits: slots with a signature, and the digit bits that one
# coefficient of the digest sums in each slot. From the reports: calls of the inner hash in the outer circuit over one
# proof, its spare calls, and the runs of proof words that no call absorbs.
np = lambda nu: 14 + 2 * (2 ** (nu // 2) - 1)
L8, L10, L12 = [(3, 6, 72), (4, 8, 52)], [(4, 6, 72), (4, 8, 52)], [(4, 7, 64), (5, 9, 48)]
INNER = {
    "module, 2^8": dict(nu=8, table=(25, 218 + np(8), 4), g0=(15, [63]), g1=(12, [28, 39]), levels=L8, signers=192, bits=21),
    "module, 2^10": dict(nu=10, table=(34, 218 + np(10), 5), g0=(17, [63]), g1=(13, [56, 39]), levels=L10, signers=960, bits=21),
    "module, 2^12": dict(nu=12, table=(50, 218 + np(12), 5), g0=(19, [63]), g1=(15, [56, 39]), levels=L12, signers=4032, bits=21),
    "ring, 2^8": dict(nu=8, table=(25, 202 + np(8), 4), g0=(15, [63]), g1=(12, [28, 39]), levels=L8, signers=240, bits=113),
    "ring, 2^10": dict(nu=10, table=(34, 202 + np(10), 5), g0=(17, [63]), g1=(13, [56, 39]), levels=L10, signers=1008, bits=113),
    "ring, 2^12": dict(nu=12, table=(50, 202 + np(12), 5), g0=(19, [63]), g1=(15, [56, 39]), levels=L12, signers=4080, bits=113),
    "unregistered, 2^6": dict(nu=6, table=(20, 130 + np(6), 4), g0=(16, [119]), g1=(12, [7, 60]), levels=[(4, 6, 72), (4, 8, 52)], signers=48, bits=113),
    "unregistered, 2^8": dict(nu=8, table=(25, 130 + np(8), 4), g0=(18, [119]), g1=(13, [14, 60]), levels=[(5, 6, 72), (4, 8, 52)], signers=240, bits=113),
    "unregistered, 2^10": dict(nu=10, table=(34, 130 + np(10), 5), g0=(20, [119]), g1=(15, [14, 34]), levels=[(5, 7, 64), (5, 10, 44)], signers=1008, bits=113),
}
for name, p in INNER.items():
    form, nu = name.split(",")[0], p["nu"]
    p["circuit"] = (("ring", f"outer, unregistered keys, 2^{nu} slots") if form == "unregistered" else
                    (form, f"outer, two layers, 2^{14 if nu == 12 else nu} keys, 2^{nu} slots"))
    c, p["reads"] = CIRCUIT[p["circuit"] + (1,)], READS[f"ring any {nu}" if form == "unregistered" else f"{form} each {nu}"]
    p.update(calls=c["units"] - c["spare"], spare=c["spare"], apart=p["reads"]["runs"])
# Middle proof at 1,024 keys: mu, cut, levels (fold, rate, queries, log2 of the cap), and the runs of the report.
MIDDLE = dict(mu=20, cut=229376, levels=[(6, 7, 60, 7), (5, 10, 41, 7)], apart=READS["ring middle 10"]["runs"])
# The twelve outer proofs of the module form, in the order of their bytes below: mu, nb, na, m, sl, cut, gm, levels (fold,
# rate, grinding value, queries), statement words.
S, F = [(6, 11, 411, 21), (5, 15, 86, 16)], [(6, 8, 342, 30), (5, 13, 402, 19)]
F4 = [(6, 8, 87, 30), (4, 10, 86, 24)]
S4 = [(6, 9, 218, 26), (4, 13, 89, 18)]
TWELVE = [layout + (levels, st) for layout, st, sets in (
    ((20, 136, 1, 19, 8, 360448, 401), 216 + 4 + 7, (S, F)),
    ((22, 540, 2, 21, 9, 1441792, 465), 232 + 4 * (4 + 7), (S4 + [(4, 15, 150, 16)], F4 + [(4, 14, 151, 17)])),
    ((20, 157, 1, 19, 8, 262144, 401), 216 + 16 + 7, (S, F)),
    ((22, 624, 2, 21, 9, 1048576, 465), 232 + 4 * (16 + 7), ([(6, 9, 218, 26), (4, 12, 86, 20), (4, 16, 150, 15)], F4 + [(4, 13, 402, 19)])),
    ((20, 187, 1, 19, 9, 98304, 465), 220 + 2 + 64 + 7, ([(6, 11, 214, 22), (5, 16, 86, 15)], [(6, 9, 213, 27), (5, 14, 87, 17)])),
    ((22, 744, 2, 21, 10, 393216, 18), 232 + 4 * (2 + 64 + 7), (S4 + [(4, 16, 150, 15)], F4 + [(4, 14, 151, 17)]))) for levels in sets]
# The module form's outer circuits: inner proof, count, and queries of the small set's first level.
MODULE_OUTER = [("module, 2^8", 1, 21), ("module, 2^8", 4, 26), ("module, 2^10", 1, 21), ("module, 2^10", 4, 26), ("module, 2^12", 1, 22), ("module, 2^12", 4, 26)]
# The tree's outer circuits at 16,384 keys, the fullest class: children, spare calls, and words left under 2^mu.
TREE_OUTER = [(k, c["spare"], c["cut"]) for k in (1, 2, 4) for c in [CIRCUIT["ring", "outer, tree, 2^14 keys", k]]]
BYTES = dict(module=[16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54], ring=[17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123],
             unregistered=[109, 111, 13, 15, 29, 31, 141, 143, 169, 171], tree=[8 * c + 93 + 2 * i for c in (8, 10, 14) for i in range(6)],
             category3=[61, 63, 93, 95], flat=[198, 199, 200, 201, 202, 203, 218, 219, 230, 231, 232, 233, 234, 235])
if SPOIL:
    INNER["module, 2^10"]["g0"] = (17, [64])
    BYTES["unregistered"][0] = 113
    TWELVE[4] = TWELVE[4][:-1] + (255,)
OUTER = {"256 keys, fast": TWELVE[1], "1,024 keys, small": TWELVE[4], "1,024 keys, fast": TWELVE[5], "16,128 keys, four proofs, small": TWELVE[10]}


def sets(p):
    """The query sets of an inner opening, step by step: (queries, depth, words of a row in each tree)."""
    size, out, run = p["g0"][0], [], (104, p["g0"][0] + 4, p["g0"][1])
    for step in range(3):
        here = [run] + ([(72, size + 6, p["g1"][1])] if step == 1 else [])
        out.append(here)
        if step < 2:
            fold, rate, q = p["levels"][step]
            size += (step == 1) - fold
            run = (q, size + rate, [4 << fold])
    return out


print("1. Proof words that a verifier reads and does not absorb")
for name, p in INNER.items():
    t, row, cap = p["table"]
    runs = [t * (row + 21 * ((22 - cap) // 2) + 7 * ((22 - cap) % 2))]
    runs += [sum(q * (w + 7 * (d - q.bit_length())) for q, d, ws in step for w in ws) for step in sets(p)]
    p["rows"] = [t * row] + [sum(q * w for q, d, ws in step for w in ws) for step in sets(p)]
    print(f"  inner, {name}: {sum(runs)} words, of which rows {sum(p['rows'])} (key table {p['rows'][0]})")
    check(f"rows and paths are all that the trace shows, {name}", runs, p["apart"])
n, runs, rows = MIDDLE["mu"], [], []
for i, (k, rate, q, cap) in enumerate(MIDDLE["levels"]):
    n -= k
    w = (2 ** MIDDLE["mu"] - MIDDLE["cut"]) >> n if i == 0 else 4 << k
    runs.append(q * (w + 7 * (n + rate - cap)))
    rows.append(q * w)
MIDDLE["rows"] = rows
print(f"  middle: {sum(runs)} words, of which rows {sum(rows)}")
check("rows and paths are all that the trace shows, middle", runs, MIDDLE["apart"])


def carry_save(rows):
    depth = 0
    while rows > 2:
        rows, depth = rows - rows // 3, depth + 1
    return depth


print("2. Depth of what is not committed (sums before reduction), and of the plain circuit from the witness to the first challenge after it")
for name, p in INNER.items():
    chain = lambda words, depth: 12 * (cdiv(words, 16) + depth - 7 + 64)    # leaf, tree to a cap of 128, cap in pairs
    digest = 1 + carry_save(p["signers"] * 256 * p["bits"]) + 7             # bit times row, carry-save tree, prefix adder
    # Link: 32 factors (5), slots and quarters (nu + 2), a bit meets a base (1), the base (9), the root equation (1).
    link = 5 + p["nu"] + 2 + name.startswith("unreg") + 1 + 9 + 1
    cells = 5 + 9 + 1 + 9
    print(f"  inner, {name}: digest sum {digest}, chain {chain(p['g0'][1][0], p['g0'][0] + 4)}; "
          f"product trees {max(link, cells)}, chain {chain(p['g1'][1][1], p['g1'][0] + 6)}")
# With unregistered keys the slots hold A in the NTT domain: each bit of A meets each bit of z under a constant.
print(f"  inner: one coefficient of A z {1 + carry_save(5 * 256 * 20) + 7}, with unregistered keys {1 + carry_save(5 * 256 * 23 * 256 * 20) + 7}; "
      f"the cap absorbed in series {12 * 64}; one call 12")
k, rate, q, cap = MIDDLE["levels"][0]
for name, cut in (("256 keys", 344064), ("more keys", MIDDLE["cut"])):
    print(f"  middle, {name}: 6 rounds, chain {12 * (cdiv((2 ** 20 - cut) >> (20 - k), 16) + 20 - k + rate - cap + 2 ** cap // 2)}")
leaf = lambda words: cdiv(8 + 8 * words + 17, 128)
for name, (mu, nb, na, m, sl, cut, gm, levels, st) in OUTER.items():
    k, rate = levels[0][:2]
    print(f"  outer, {name}: 6 rounds, chain {leaf((2 ** mu - cut) >> (mu - k)) + mu - k + rate + 1} compressions or more")
print(f"  any function of the largest table (2^10 slots of 2^17 words): AND depth at most {clog(2 ** 10 * 2 ** 17 * 64)}")


class Bit:
    """A wire with its value and AND depth. Constants have depth -1 and cost no gate."""
    ands = 0

    def __init__(self, v, d):
        self.v, self.d = v, d

    def __xor__(self, o):
        return Bit(self.v ^ o.v, max(self.d, o.d))

    def __and__(self, o):
        free = self.d < 0 or o.d < 0
        Bit.ands += not free
        return Bit(self.v & o.v, max(self.d, o.d) + (not free))


word = lambda x, d: [Bit(x >> i & 1, d) for i in range(64)]
xor = lambda a, *r: xor([x ^ y for x, y in zip(a, r[0])], *r[1:]) if r else a
rot = lambda w, r: w[r:] + w[:r]
shr = lambda w, r: w[r:] + [Bit(0, -1)] * r
maj = lambda a, b, c: [((x ^ z) & (y ^ z)) ^ z for x, y, z in zip(a, b, c)]


def add(a, b):
    """A prefix adder (Sklansky)."""
    p, g, k = xor(a, b), [x & y for x, y in zip(a[:-1], b[:-1])], 1
    pp = p[:-1]
    while k < 63:
        g2, p2 = g[:], pp[:]
        for i in range(63):
            if i & k:
                j = (i & ~(k - 1)) - 1
                g2[i] = g[i] ^ (pp[i] & g[j])
                p2[i] = pp[i] & pp[j] if 2 * k < 63 else pp[i]
        g, pp, k = g2, p2, 2 * k
    return [p[0]] + [p[i] ^ g[i - 1] for i in range(1, 64)]


def total(ws):
    while len(ws) > 2:
        ws = sorted(ws, key=lambda w: max(b.d for b in w))
        a, b, c = ws[:3]
        ws = ws[3:] + [xor(a, b, c), [Bit(0, -1)] + maj(a[:-1], b[:-1], c[:-1])]
    return add(*ws)


def root(x, r):
    lo, hi = 0, 1 << (x.bit_length() // r + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid ** r <= x else (lo, mid)
    return lo


primes = [x for x in range(2, 410) if all(x % y for y in range(2, x))]
K = [root(p << 192, 3) % 2 ** 64 for p in primes[:80]]
K[5] ^= SPOIL
W = [word(x, 0) for x in struct.unpack(">16Q", b"abc\x80" + bytes(123) + b"\x18")]
for t in range(16, 80):
    a, b = W[t - 15], W[t - 2]
    W.append(total([W[t - 16], W[t - 7], xor(rot(a, 1), rot(a, 8), shr(a, 7)), xor(rot(b, 19), rot(b, 61), shr(b, 6))]))
start = [word(root(p << 128, 2) % 2 ** 64, 0) for p in primes[:8]]
a, b, c, d, e, f, g, h = start
for t in range(80):
    x = total([h, word(K[t], -1), W[t]])
    ch, s1 = [(u & (v ^ w)) ^ w for u, v, w in zip(e, f, g)], xor(rot(e, 14), rot(e, 18), rot(e, 41))
    a, b, c, d, e, f, g, h = (total([x, s1, ch, xor(rot(a, 28), rot(a, 34), rot(a, 39)), maj(a, b, c)]), a, b, c,
                              total([add(x, d), s1, ch]), e, f, g)
out = [add(u, v) for u, v in zip(start, (a, b, c, d, e, f, g, h))]
print(f"  one compression of SHA-512 with carry-save and prefix adders: depth {max(x.d for w in out for x in w)}, {Bit.ands} AND gates")
check("the circuit computes SHA-512", "".join(f"{sum(x.v << i for i, x in enumerate(w)):016x}" for w in out)[:16], hashlib.sha512(b"abc").hexdigest()[:16])

print("3. Separations by constants")
check("the 70 system bytes under the outer labels differ", len(set(sum(BYTES.values(), []))), 70)
check("each audited outer circuit serves two of them, and the flat forms have none",
      2 * sum(key[1].startswith("outer") for key in CIRCUIT), sum(len(x) for form, x in BYTES.items() if form != "flat"))
for p in (8380417, 8257537):
    c = 8 if SPOIL else 2
    check(f"X^9 - {c} is irreducible modulo {p}", (p % 3, pow(c, (p - 1) // 3, p) != 1), (1, True))
    print(f"  largest mass of a draw in the field of {p}^9 elements: 2^{9 * log2(cdiv(2 ** 46, p) / 2 ** 46):.2f}")

print("4. The outer hash on SHA-512: calls of one check, from the schedule of the specification")


def schedule(mu, nb, na, m, sl, cut, gm, levels, st):
    """Rounds as (words absorbed, words drawn, grinding value or None), and trees as (words of a row, depth, queries)."""
    lf = clog(nb + na)
    fv, pw = 7 + lf, lambda deg: clog(deg) + 14
    r = [(st + 13, 20, None), (21, 3 + 2 * (9 + fv), pw(13 + fv))]
    r += [(5, 3, 15)] * 12 + [(7, 3, 16)] * (4 + lf) + [(11, 3, 17)]
    r += ([(7, 3, 16)] * 9 + [(5, 3, 15)] * fv + [(11, 3, 17)]) * 5 + [(5, 3, 15)] * (6 + lf)
    r += [(129, 15 + 2 * m, pw(m + 7))] + [(5, 3, 16)] * (m - 5) + [(7, 3, 16)] * 5 + [(13, 11 + 2 * sl, gm)]
    trees, n = [], mu
    for i, (k, rate, gq, t) in enumerate(levels):
        n -= k
        r += [(9, 25, 16), (21, 11, 14)] * (k - 1) + [(9, 5, 16)]
        if i + 1 < len(levels):
            r += [(4 + 2 * k, 20, None), (21, 11 + cdiv(t, 2) + 2 * t, gq)]
        else:
            r += [(2 * 2 ** n + 2 * k + 1, 11 + cdiv(t, 2), gq)]
        trees.append(((2 ** mu - cut) >> n if i == 0 else 2 << k, n + rate, t))
    return r + [(5, 3, 15)] * n, trees


def keccak_round(a, d, g):
    a += g is not None and a % 17 == 9                      # a zero word keeps a trial at one permutation
    return cdiv(8 + a + 1, 17) + cdiv(max(0, d - 9), 17)


def sha_round(a, d, g):
    zeros = {14: 3, 15: 2, 0: 1}.get((9 + a) % 16, 0)       # head, chaining value, zeros, message, counter, padding
    return cdiv(8 + 64 + 8 * (zeros + a) + 4 + 17, 128) + cdiv(d, 8)


def eights(trees, blocks):
    """Calls on eight states side by side, when paths stay apart as long as the tree is wide enough."""
    return sum(cdiv(t, 8) * blocks(w) + sum(cdiv(min(t, 2 ** h), 8) for h in range(d)) for w, d, t in trees)


named = lambda st: cdiv(8 + 8 * (st + 8) + 17, 128) + 2     # the name of the proof, and the states after the two first blocks
met = []
for byte, *traced, tree in CALLS:
    p = TWELVE[BYTES["module"].index(byte)]
    r, trees = schedule(*p)
    check(f"system {byte}, traced rounds, compressions and name {traced}, and trees {tree} within {eights(trees, leaf)}",
          ([len(r), sum(sha_round(*x) for x in r), named(p[-1])], tree <= eights(trees, leaf)), (traced, True))
    met.append(tree == eights(trees, leaf))
check("system 24 is traced, and one trace meets the count for trees", (24 in [x[0] for x in CALLS], any(met)), (True, True))
GRIND = {}
grinding = lambda r: sum(2 ** (g % 64 + g // 64 / 8) for _, _, g in r if g is not None)
for name, p in OUTER.items():
    r, trees = schedule(*p)
    key = named(p[-1])
    GRIND[name] = grinding(r)
    k1, k8, s1, s8 = sum(keccak_round(*x) for x in r), eights(trees, lambda w: cdiv(w + 1, 17)), sum(sha_round(*x) for x in r), eights(trees, leaf)
    print(f"  {name}: {len(r)} rounds; cSHAKE256 {k1} single and {k8} by eights; SHA-512 {s1} single, {key} for the name, {s8} by eights")
    made = [sum(2 ** d * (b(w) + 1) for w, d, t in trees) for b in (lambda w: cdiv(w + 1, 17), leaf)]
    print(f"     prover: trees 2^{log2(made[0]):.2f} permutations or 2^{log2(made[1]):.2f} compressions; grinding 2^{log2(GRIND[name]):.2f} trials of one call")

print("5. Opened rows enter the transcript: further calls of the inner hash in the circuit that verifies")
for name, p in INNER.items():
    steps = sets(p)
    table, rows = cdiv(p["rows"][0], 16), sum(cdiv(x, 16) for x in p["rows"][1:])
    values = sum(cdiv(4 * sum(q for q, d, ws in step), 16) for step in steps)   # the draw reads the call that takes the last words
    share = lambda x: f"{x} ({100 * x / p['calls']:.1f}%)"
    print(f"  inner, {name}: all rows {share(table + rows)}; key table alone {share(table)}; one folded value per query {share(values)}; of {p['calls']}, with {p['spare']} spare")
for name, k, t in MODULE_OUTER:
    p, out = INNER[name], []
    spare, mu, cut = (CIRCUIT[p["circuit"] + (k,)][x] for x in ("spare", "mu", "cut"))
    for calls in (sum(cdiv(x, 16) for x in p["rows"]), sum(cdiv(4 * sum(q for q, d, ws in step), 16) for step in sets(p))):
        words = 4096 * cdiv(k * calls - spare, 64)          # banks of 64 calls; a column has 2^(mu - 6) words and costs one word per query
        out.append(f"{cdiv(words, 2 ** (mu - 6))} columns, {8 * t * cdiv(words, 2 ** (mu - 6))} bytes" if words <= cut else "doubles the witness")
    print(f"  outer circuit over {k} of {name}: all rows {out[0]}; folded values {out[1]}")
child = sum(cdiv(x, 16) for x in MIDDLE["rows"]), sum(cdiv(4 * x[2], 16) for x in MIDDLE["levels"])
print(f"  middle, per child: all rows {child[0]}; folded values {child[1]}")
fits = lambda calls: ", ".join(f"k = {k} " + ("fits" if 64 * (k * calls - spare) <= left else "doubles the witness") for k, spare, left in TREE_OUTER)
print(f"  the tree's outer circuits at 16,384 keys, all rows: {fits(child[0])}; folded values: {fits(child[1])}")
rows, values, more = [], [], []
for p in TWELVE:
    r, trees = schedule(*p)
    saved = lambda t: cdiv(11 + cdiv(t, 2) + 2 * t, 8) - cdiv(1 + cdiv(t, 2), 8)   # the round of the queries keeps its nonce and indices
    rows.append(sum(sha_round(t * w + 1, 11 + 2 * t, 14) - saved(t) for w, d, t in trees[:-1]))
    values.append(sum(sha_round(2 * t + 1, 11 + 2 * t, 14) - saved(t) for w, d, t in trees[:-1]))
    more.append(100 * (len(trees) - 1) * 2 ** 14 / grinding(r))
print(f"  outer, twelve systems: all rows {min(rows)} to {max(rows)} compressions; folded values {min(values)} to {max(values)}; "
      f"a nonce of 14 bits per level adds {min(more):.2f} to {max(more):.2f}% to grinding")
for name in ("module, 2^8", "module, 2^10", "module, 2^12"):
    t = INNER[name]["table"][0]
    print(f"  weight of the key table's queries in a round of its own, {name}: a nonce of {ceil(218 - 206.795 + log2(t))} bits")

print("6. The extended transform on one message: n puzzles with 0.55 n >= 218, work 4 n (gates + 1), no call for an indexer")
n = ceil(218 / 0.55)
calls = 1 + n + cdiv(n, 16)                                 # the puzzle, one test per part, and the solution absorbed
for name, gates in (("middle proof", CIRCUIT["ring", "join, 2^10 keys", 2]["units"]), ("inner proof, 2^10 slots", 2 * 10 * 1024), ("inner proof, unregistered keys, 2^10 slots", 2 * 160 * 1024)):
    print(f"  {name}: n {n}, {gates} gates, work 2^{log2(4 * n * (gates + 1)):.1f} calls, {calls} more calls in the verifying circuit, {8 * n} bytes")
print(f"  the tree's outer circuits at 16,384 keys: {fits(calls)}")
rounds = INNER["module, 2^10"]["reads"]["sent"]             # rounds that follow a message of the prover
print(f"  at each of {rounds} rounds of an inner proof, 2^10 slots: work 2^{log2(rounds * 4 * n * (2 * 10 * 1024 + 1)):.1f} calls, "
      f"{rounds * calls} more calls in the circuit, {rounds * calls / INNER['module, 2^10']['calls']:.0f} times those it has")
print("FAILED: " + "; ".join(failed) if failed else "all checks hold")
sys.exit(1 if failed else 0)
