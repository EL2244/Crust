"""The gates of one reversible call of SHAKE256, computed and cleared: the price of a permutation in proofs/counted-reductions.md.

Run: python3 keccak_gates.py   (a few seconds)
A call absorbs one padded block of 1,088 wires, runs Keccak-f[1600], copies 256 bits out and undoes all but this copy.
_reversible.py says what counts as a gate. Each circuit is one list of steps, which is counted, laid out in layers and run on
bits. These are counts of five circuits, and no lower bound.
Controls: an AND with no S, a clearing with no Z under a negated input, and a wrong offset in rho.
"""
import hashlib
import random
import sys
from itertools import product
from math import log2

from _reversible import back, exact, gates, run, size

ok = True


def check(what, held):
    global ok
    ok &= held
    print("ok  " if held else "FAIL", what)


def constants():
    """Offsets of rho and the round constants, by Algorithms 2, 5 and 6 of FIPS 202."""
    offset, x, y = {(0, 0): 0}, 1, 0
    for t in range(24):
        offset[x, y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    r, stream = 1, []
    for _ in range(7 * 24):
        stream.append(r & 1)
        r = (r << 1) ^ (0x171 if r & 0x80 else 0)
    return offset, [[2**j - 1 for j in range(7) if stream[7 * i + j]] for i in range(24)]


def circuit(theta, operand, helper=True, slip=0):
    """The steps that compute the state, the wires of the output, and the number of wires. Wires 0 to 1087 hold the block."""
    offset, rc = constants()
    offset[1, 0] += slip
    count = [1088]

    def fresh(n):
        count[0] += n
        return list(range(count[0] - n, count[0]))

    at = lambda x, y, z: 64 * (x % 5 + 5 * y) + z % 64
    cells = list(product(range(5), range(5), range(64)))
    s, steps = fresh(1600), []
    helpers = fresh(1600) if helper else [None] * 1600
    steps += [("CX", i, s[i]) for i in range(1088)]
    if operand == "undone":
        ones = fresh(1600)
        steps += [("X", w) for w in ones]
    for r in range(24):
        c = fresh(320)
        col = lambda v, x, z: v[64 * (x % 5) + z % 64]
        steps += [("CX", s[at(x, y, z)], col(c, x, z)) for y in range(5) for x in range(5) for z in range(64)]
        if theta == "columns":  # Algorithm 3 of Jang et al.: each bit takes two parities
            for dx, dz in ((-1, 0), (1, -1)):
                steps += [("CX", col(c, x + dx, z + dz), s[at(x, y, z)]) for y in range(5) for x in range(5) for z in range(64)]
        else:  # Algorithm 1 of FIPS 202: the sum D of the two parities first
            d = fresh(320)
            for dx, dz in ((-1, 0), (1, -1)):
                steps += [("CX", col(c, x + dx, z + dz), col(d, x, z)) for x in range(5) for z in range(64)]
            steps += [("CX", col(d, x, z), s[at(x, (2 * k + x) % 5, z)]) for k in range(5) for x in range(5) for z in range(64)]  # in the order of the rows that pi fills
        b = [0] * 1600
        for x, y, z in cells:  # rho and pi rename wires
            b[at(y, (2 * x + 3 * y) % 5, z + offset[x, y])] = s[at(x, y, z)]
        copy = ones if operand == "undone" else fresh(1600) if operand == "kept" else b
        copies = [("CX", u, v) for u, v in zip(b, copy)] if operand != "none" else []
        t = fresh(1600)
        steps += copies
        steps += [("and", copy[at(x + 1, y, z)], b[at(x + 2, y, z)], t[at(x, y, z)], helpers[at(x, y, z)], int(operand != "undone")) for x, y, z in cells]
        steps += [("CX", u, v) for u, v in zip(b, t)] + (copies if operand == "undone" else [])
        steps += [("X", t[at(0, 0, z)]) for z in rc[r]]
        s = t
    return steps, s[:256], count[0]


def right(steps, out, n):
    """The call gives SHAKE256 on 64 messages of up to 135 bytes, and leaves all other wires as they were."""
    rng = random.Random(1)
    messages = [rng.randbytes(k) for k in (0, 135, *(rng.randrange(136) for _ in range(62)))]
    blocks = [int.from_bytes(m + b"\x1f" + bytes(135 - len(m)), "little") | 1 << 1087 for m in messages]
    across = lambda values, bits: [sum((v >> i & 1) << k for k, v in enumerate(values)) for i in range(bits)]
    start = across(blocks, 1088) + [0] * (n - 1088)
    wires, ones = list(start), 2**64 - 1
    forward = run(steps, wires, ones)
    answer = [wires[w] for w in out]
    return forward and run(back(steps), wires, ones) and wires == start and answer == across([int.from_bytes(hashlib.shake_256(m).digest(32), "little") for m in messages], 256)


forms = [(k, h, neg) for neg in (0, 1) for k, h in (("and", 3), ("and", None), ("unand", None))]
check("each AND and each clearing is exact, with a plain and with a negated input", all(exact(*f) for f in forms))
check("control: an AND with no S is refused, and so is a clearing with no Z", not exact("and", 3, 0, "S") and not exact("unand", None, 1, "Z"))
print("    gates of an AND, of one with no helper, of a clearing, and of a clearing under a negated input:",
      [len(gates((k, 0, 1, 2, h, neg))) for k, h, neg in (("and", 3, 0), ("and", None, 0), ("unand", None, 0), ("unand", None, 1))])
check("control: a wrong offset in rho gives other values than SHAKE256", not right(*circuit("sums", "kept", slip=1)))
print("circuit | compute: gates, layers | clear: gates, layers | with 256 copies out | half, log2 | half over 4 | half over 2^13 | wires")
for name, form in (("A. the round of Jang et al. (Algorithm 3, Figure 8, section 8.4) with no interval reversals", ("columns", "undone")),
                   ("B. as A, with theta in the two steps of FIPS 202", ("sums", "undone")),
                   ("C. as B, with the copies of operands kept to the end and the NOT inside the AND", ("sums", "kept")),
                   ("D. as C, with no copies of operands", ("sums", "none")),
                   ("E. as D, with an AND of 10 gates and no helper", ("sums", "none", False))):
    steps, out, n = circuit(*form)
    (compute, deep), (clear, deep2) = size(steps, n), size(back(steps), n)
    whole = compute + clear + 256
    print(f"{name} | {compute:,}, {deep} | {clear:,}, {deep2} | {whole:,} | {whole // 2:,}, {log2(whole / 2):.2f} | {whole / 8:,.0f} | {whole / 2**14:.1f} | {n + 256:,}")
    check("    it gives SHAKE256 and clears its wires", right(steps, out, n))
sys.exit(0 if ok else 1)
