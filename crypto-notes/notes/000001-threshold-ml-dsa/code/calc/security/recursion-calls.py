#!/usr/bin/env python3
"""What a call of a hash costs an attacker, and what the inner player adds to a call of an oracle.

Run: python3 recursion-calls.py
It serves Table G1 of security/recursion-inner-game.md. Gates are those of methods/_reversible.py, and the circuits that
compute Keccak-f are those of methods/keccak_gates.py. These are counts of named circuits, and no lower bounds.

A. A computed permutation can be cleared by measurement. Measure each wire after an H. An outcome leaves a phase that is
   linear in the state after one round, so quadratic in the state before its chi. CZ gates along the rows of chi remove
   it, round by round from the last, and a Z before a measurement only flips the outcome. Classical steps are not counted.
B. SHA-512 holds the three oracles under labels (specs/moraine-two-layer.md, section 3), and a call may hold its label in
   superposition. The player tests the framing and turns the answer register into its Fourier basis. It moves this value
   to one of four registers: the record for the first tree, the salt hash, the table, or a private function. A call on a
   register in this basis gives the phase of its value, and none for zero. The three calls to the challenger cost one gate
   each (line 1 of the premise). Its table holds streams of 1,024 blocks, and its salt hash gives 64 bytes. By line 1 it
   serves the private function too. Further lines charge this function the price of a call, or let the player compute it.
C. The sizes that recursion-salt.py takes, beside these counts and those of recursion-filing.py and
   aggregate/reduction-costs.py (two layers on registered keys), and how Tables G3 and G4 move with them.
"""
import importlib
import importlib.util
import random
import re
import sys
from itertools import product
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "methods"))
rev = importlib.import_module("_reversible")
spec = importlib.util.spec_from_file_location("salt", CALC / "security/recursion-salt.py")
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
good = True


def check(text, holds, must=True):
    global good
    good &= holds == must
    print(f"{text}: {'holds' if holds else 'fails'}" + ("" if must and holds else ", as it must" if holds == must else ", WRONG"))


# ---- A. The price of a call ----
ALL = 2**64 - 1
RHO = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
rot = lambda v, n: (v << n % 64 | v >> -n % 64) & ALL
dot = lambda masks, values: sum((m & v).bit_count() for m, v in zip(masks, values)) & 1
CELLS = list(product(range(5), range(5)))


def phase(block, seed, sums, copies, drop=None):
    """The parity of all phases of a clearing, on one input and on the outcomes that the seed draws."""
    rng, s, kept = random.Random(seed), block + [0] * 8, []
    for r in range(24):
        c = [s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20] for x in range(5)]
        d = [c[x - 1] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        b = [0] * 25
        for x, y in CELLS:
            b[y + 5 * ((2 * x + 3 * y) % 5)] = rot(s[x + 5 * y] ^ d[x], RHO[x][y])
        s = [b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]) for y in range(5) for x in range(5)]
        s[0] ^= rng.getrandbits(64)                    # any constant serves for iota
        kept.append((c, d, b))
    draw = lambda n, on=True: [rng.getrandbits(64) * on for _ in range(n)]
    mask = draw(25)
    total = dot(mask, s)
    for r in range(23, -1, -1):
        c, d, b = kept[r]
        mc, md, mk, mb = draw(5), draw(5, sums), draw(25, copies), draw(25)
        total ^= dot(mc, c) ^ dot(md, d) ^ dot(mk, b) ^ dot(mb, b)
        if r != drop:
            total ^= dot(mask, [b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y] for y in range(5) for x in range(5)])
        left = [mask[x + 5 * y] ^ mask[(x - 2) % 5 + 5 * y] ^ mk[x + 5 * y] ^ mb[x + 5 * y] for y in range(5) for x in range(5)]
        plain = {(x, y): rot(left[y + 5 * ((2 * x + 3 * y) % 5)], -RHO[x][y]) for x, y in CELLS}
        on_d = [md[x] ^ plain[x, 0] ^ plain[x, 1] ^ plain[x, 2] ^ plain[x, 3] ^ plain[x, 4] for x in range(5)]
        on_c = [mc[x] ^ on_d[(x + 1) % 5] ^ rot(on_d[x - 1], -1) for x in range(5)]
        mask = [plain[x, y] ^ on_c[x] for y in range(5) for x in range(5)]
    return total ^ dot(mask, block)                    # the last Z gates, on the wires of the block


def clears(**k):
    rng = random.Random(1)
    return all(len({phase([rng.getrandbits(64) for _ in range(17)], seed, **k) for _ in range(12)}) == 1 for seed in range(6))


# One row of chi: layers of gates, the first of which needs no outcome. A CNOT runs only if its CZ is asked for.
ROW = [[("H", 1), ("H", 3)], [("CX", 0, 1), ("CX", 2, 3)], [("CX", 2, 1), ("CX", 4, 3), ("H", 0)],
       [("CX", 4, 0), ("H", 2), ("M", 1), ("M", 3)], [("H", 4), ("M", 0), ("M", 2)], [("M", 4)]]


def row_is_exact(layers):
    """For each set of CZ gates and each input, the gates before the measurements equal these CZ gates and then an H on each wire."""
    for asked in product((0, 1), repeat=5):
        on = lambda a, b: asked[a if (b - a) % 5 == 1 else b]
        run = [g for layer in layers for g in layer if g[0] == "H" or g[0] == "CX" and on(*g[1:])]
        for bits in product((0, 1), repeat=5):
            sign = (-1)**sum(asked[i] & bits[i] & bits[(i + 1) % 5] for i in range(5))
            want, got = rev.amplitudes([("H", i) for i in range(5)], {bits: sign}, 0), rev.amplitudes(run, {bits: 1}, 0)
            if want.keys() != got.keys() or any(abs(want[k] - got[k]) > 1e-9 for k in want):
                return False
    return all(len({w for g in layer for w in g[1:]}) == sum(len(g) - 1 for g in layer) for layer in layers)


ROUND = 4 * 320 + 320 + 1600 + 2 * 1600               # theta and chi in gates with two inputs, as in recursion-trial.py
print(f"A. classical gates: 12 rounds 2^{log2(12 * ROUND):.2f}, 24 rounds 2^{log2(24 * ROUND):.2f}")
FORMS = dict(A=(0, 0, 1), B=(1, 0, 1), C=(1, 1, 0), D=(1, 0, 0), E=(1, 0, 0))   # wires for the sums of theta, kept copies, wires that hold 1
check("the phases of a clearing do not depend on the input", all(clears(sums=s, copies=c) for s, c, _ in set(FORMS.values())))
check("control, with no CZ gates in one round", clears(sums=1, copies=1, drop=11), False)
check("the layers of a row are exact", row_is_exact(ROW))
check("control, with the H on wire 0 one layer earlier", row_is_exact([ROW[0] + [("H", 0)], ROW[1], ROW[2][:2]] + ROW[3:]), False)
stored = (CALC / "methods/keccak_gates.out").read_text()
compute = {k: (int(g.replace(",", "")), int(d)) for k, g, d in re.findall(r"^([A-E])\. .*? \| ([\d,]+), (\d+) \|", stored, re.M)}


def prices(k, rounds):
    """Gates and layers to compute, gates to clear at most and in the mean, and layers to clear. Twelve rounds take half of the rounds' part."""
    sums, copies, ones = FORMS[k]
    start = 1088 + 1600 * ones
    clear = 2 * (1600 + rounds * (320 + 320 * sums + 1600 * copies)) + rounds * 320 * sum(map(len, ROW)) + start
    usual = clear - (rounds * 1600 + 1088) // 2        # half of the outcomes ask for their CNOT or Z
    return start + (compute[k][0] - start) * rounds // 24, compute[k][1] * rounds // 24, clear, usual, 2 + rounds * (len(ROW) - 1) + 1


for rounds, at in ((24, 4), (12, 1)):
    print(f"{rounds} rounds | compute: gates, layers | clear: gates at most and in the mean, layers | mean of the two: log2 gates, layers")
    table = {k: prices(k, rounds) for k in FORMS}
    for k, (g, d, most, usual, layers) in table.items():
        print(f"  {k} | {g:,}, {d} | {most:,}, {usual:,}, {layers} | {log2((g + usual) / 2):.2f}, {(d + layers) / 2:.0f}")
    price, depth = (2**x for x in S.PRICE["whole"][at:at + 2])
    cheapest = min(g + usual for g, _, _, usual, _ in table.values()) / 2
    check(f"each clearing follows a computing, and the price taken ({price:,.0f} gates, {depth:.0f} layers) lies under each mean",
          price < cheapest and all(depth < (x[1] + x[4]) / 2 for x in table.values()))
    check("so does its product of gates and layers, if each layer of calls is as shallow as a clearing", price * depth < cheapest * layers)
    check("control, it lies under each clearing alone", all(price < x[2] for x in table.values()), False)
PRICE, DEPTH = (2**x for x in S.PRICE["whole"][4:])

# ---- B. What the player adds ----
bits = lambda data: [byte >> i & 1 for byte in data for i in range(8)]
LABELS = [name.ljust(64, b"\0") for name in (b"aggregate/outer-tree", b"aggregate/salt", b"aggregate/matrix")]
LABEL, KEY, HEAD, LENGTH, ANSWER, WIRES = range(512), range(512, 1024), range(1024, 1088), range(1088, 1120), range(1120, 1632), 1632


def destination(label, key, head, length):
    """1 for the record, 2 for the salt hash, 3 for the table and 0 for the private function. length counts the words of the body."""
    first = int.from_bytes(head[:4], "little")
    if label == LABELS[0] and head[5] == 1:
        return 1
    if label == LABELS[1] and not any(key) and head[4:] == b"\0\0\x7d\0" and first == length and first % 8 == 0:
        return 2
    return 3 if label == LABELS[2] and not any(key) and head[4:] == b"\1\0\0\0" and first < 1024 and length == 1 else 0


def routing(keyed=True):
    """The steps before the calls, the four registers, and the number of wires."""
    steps, n = [("H", w) for w in ANSWER], [WIRES]

    def fresh():
        n[0] += 1
        return n[0] - 1

    def equal(want, *wires):                           # a wire that tells whether the sum of these wires is the wanted bit
        t = fresh()
        steps.extend([("CX", w, t) for w in wires] + [("X", t)] * (1 - want))
        return t

    def both(a, b):
        t = fresh()
        steps.append(("and", a, b, t, fresh(), 0))
        return t

    def every(ws):
        while len(ws) > 1:
            ws = [both(*ws[i:i + 2]) for i in range(0, len(ws) - 1, 2)] + ws[len(ws) & ~1:]
        return ws[0]
    same = lambda wires, want: [equal(v, w) for w, v in zip(wires, want)]
    want = list(zip(*map(bits, LABELS)))
    shared = every([equal(v[0], w) for w, v in zip(LABEL, want) if len(set(v)) == 1])
    own = [[equal(v[i], w) for w, v in zip(LABEL, want) if len(set(v)) > 1] for i in range(3)]
    own[0] += same(HEAD[40:48], bits(b"\1"))
    own[1] += same(HEAD[32:], bits(b"\0\0\x7d\0")) + same(HEAD[:3], [0] * 3) + [equal(0, a, b) for a, b in zip(HEAD, LENGTH)]
    own[2] += same(HEAD[32:], bits(b"\1\0\0\0")) + same(HEAD[10:32], [0] * 22) + same(LENGTH, [1] + [0] * 31)
    own = [every(x) for x in own]
    unkeyed = both(shared, every(same(KEY, [0] * 512))) if keyed else shared
    registers = [list(ANSWER)]
    for control in (both(shared, own[0]), both(unkeyed, own[1]), both(unkeyed, own[2])):
        spread = [control]
        while len(spread) < 512:
            spread += [equal(1, w) for w in spread]
        registers.append([both(y, c) for y, c in zip(ANSWER, spread)])
    steps += [("CX", t, y) for reg in registers[1:] for t, y in zip(reg, ANSWER)] + [("H", w) for reg in registers for w in reg]
    return steps, registers, n[0]


def cases(rng):
    """Calls of each kind, and the same with one bit changed."""
    word = lambda x, rest: x.to_bytes(4, "little") + rest
    base = [(LABELS[0], rng.randbytes(64), word(5, b"\0\1\x3a\0"), 58), (LABELS[0], rng.randbytes(64), word(5, b"\3\x10\x08\0"), 8),
            (LABELS[1], bytes(64), word(129024, b"\0\0\x7d\0"), 129024), (LABELS[1], bytes(64), word(12, b"\0\0\x7d\0"), 12),
            (LABELS[2], bytes(64), word(905, b"\1\0\0\0"), 1), (LABELS[2], bytes(64), word(1024, b"\1\0\0\0"), 1),
            (b"aggregate/outer-round".ljust(64, b"\0"), rng.randbytes(64), rng.randbytes(8), 40), (rng.randbytes(64), bytes(64), bytes(8), 1)]
    flat = [bits(a + b + c + d.to_bytes(4, "little")) for a, b, c, d in base]
    return flat + [[v ^ (i == at) for i, v in enumerate(flat[k])] for k in (0, 2, 4) for at in range(1120)]


def routes(steps, registers, n):
    rng = random.Random(2)
    inputs = [x + [rng.getrandbits(1) for _ in ANSWER] for x in cases(rng)]
    pack = lambda x: bytes(sum(x[8 * i + j] << j for j in range(8)) for i in range(len(x) // 8))
    to = [destination(pack(x[:512]), pack(x[512:1024]), pack(x[1024:1088]), int.from_bytes(pack(x[1088:1120]), "little")) for x in inputs]
    start = [sum(x[w] << k for k, x in enumerate(inputs)) for w in range(WIRES)] + [0] * (n - WIRES)
    wires, ones, plain = list(start), 2**len(inputs) - 1, [s for s in steps if s[0] != "H"]
    ok = rev.run(plain, wires, ones) and wires[:1120] == start[:1120] and set(to) == {0, 1, 2, 3}
    for i, reg in enumerate(registers):
        chosen = sum((t == i) << k for k, t in enumerate(to))
        ok &= all(wires[w] == start[y] & chosen for w, y in zip(reg, ANSWER))
    return ok and rev.run(rev.back(plain), wires, ones) and wires == start, len(inputs)


steps, registers, n = routing()
held, tried = routes(steps, registers, n)
check(f"B. the value reaches the register that the framing names, and all wires are cleared ({tried:,} inputs)", held)
check("control, with no test of the key", routes(*routing(False))[0], False)
counted = [("X", s[1]) if s[0] == "H" else s for s in steps]   # an H counts as any gate on one wire
(g1, d1), (g2, d2) = rev.size(counted, n), rev.size(rev.back(counted), n)
gates, depth = g1 + g2 + 3, d1 + d2 + 3
print(f"routing: {gates:,} gates in {depth} layers, {gates / PRICE:.2f} and {depth / DEPTH:.2f} of the price of a call")
print("the player over the attacker, whose own gates are kept whole: quantum gates, depth")
run, deep = 1 + (gates + 1) / PRICE, 1 + (depth + 1) / DEPTH
print(f"  the challenger serves the private function: {run:.2f}, {deep:.2f}")
print(f"  it is charged the price of a call: {2 + gates / PRICE:.2f}, {2 + depth / DEPTH:.2f}")
own = {}
for k in "CE":
    g, d, most, _, layers = prices(k, 24)
    own[k] = 1 + (gates + g + 512 + most) / PRICE, 1 + (depth + d + 1 + layers) / DEPTH
    print(f"  the player computes and clears it as one permutation, by circuit {k}: %.2f, %.2f" % own[k])
classical = 1 + (1 + sum(s[0] in ("and", "CX") for s in steps)) / 2**S.PRICE["whole"][3]
print(f"  classical gates, where the challenger serves it: {classical:.2f}")

# ---- C. The sizes taken ----
find = lambda path, pattern: [float(x) for x in re.findall(pattern, (CALC / path).read_text(), re.M)]
filed = 2**(max(find("security/recursion-filing.out", r"^  .*\): 2\^([\d.]+); ")) - S.PRICE["whole"][3])
fixed = max(find("aggregate/reduction-costs.out", r"all fixed work at 2\^50 aggregates +[\d.]+ +([\d.]+)$"))
honest, = find("aggregate/reduction-costs.out", r"honest calls of the inner hash at 2\^51 and 2\^64 aggregates +([\d.]+) ")
RUN, DEEP, CALL = S.SIZE["run"], S.SIZE["deep"], S.PRICE["whole"][3]
FILED, FIXED = 2**(S.SIZE["filing"] - CALL), S.sizes(S.NONE, None, "whole")["gates"]   # the size of a player whose attacker has no gates
print(f"C. count, value taken: quantum gates {run:.2f}, {RUN}; depth {deep:.2f}, {DEEP}; all gates, if the player files its log, {run + filed:.1f},",
      f"{RUN + FILED:.1f}; fixed gates at 2^50 aggregates 2^{fixed}, 2^{FIXED:.1f}; honest calls at 2^51 aggregates 2^{honest}, 2^{S.HONEST}")
covers = lambda run, deep: (max(run, classical) <= RUN and deep <= DEEP and max(run, classical) + filed <= RUN + FILED
                            and fixed <= FIXED and honest <= S.HONEST)
check("the values taken cover the counts, up to 2^50 aggregates", covers(run, deep))
check("they cover a player that computes its private function", all(covers(*v) for v in own.values()))
check("control, they cover a player that computes it twice for a call", any(covers(2 * g - run, 2 * d - deep) for g, d in own.values()), False)
rows = [r for r in S.ROWS if r[0] in ("direct, permutation", "quantum, function")]
plain = lambda s: S.function0(s["Qc"], S.BUILT) if s["cap"] is None else S.layered(s["Qq"], s["d"], s["Qc"], S.BUILT)


def show(text, honest=S.HONEST, **change):
    old = S.HONEST, dict(S.SIZE)
    S.HONEST = honest
    S.SIZE.update(change)
    rooms = [S.room(lambda s: fn(s, S.BUILT, h), lines, "gate", 28, step=0.5) for _, fn, lines, _ in rows for h in (False, True)]
    print(f"  {text} |", ", ".join(f"{x:.1f}" for x in rooms), "|", ", ".join(f"{S.level(plain, c, r, 10):.1f}" for c in (None, 40, 64) for r in S.BOTH))
    S.HONEST = old[0]
    S.SIZE.update(old[1])
    return min(rooms)


print("sizes | room in Table G4 at one call per gate: permutation drawn, hashed; quantum drawn, hashed | first row of Table G3")
show("as taken")
show("at the counts of gates, depth, filing and honest calls", honest, run=run, deep=deep, filing=log2(filed) + CALL)
check("salt and capacity keep their room if the player computes its private function",
      min([show(f"it computes the function by circuit {k}", run=v[0], deep=v[1]) for k, v in own.items()]) > 0)
check("control, at 2^10 times the gates", show("2^10 times the gates", run=2**10 * RUN) > 0, False)
print("all checks hold" if good else "a check FAILED")
sys.exit(0 if good else 1)
