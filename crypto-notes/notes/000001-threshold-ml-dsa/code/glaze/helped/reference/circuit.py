"""Tables 6 and 7 of specs/pingo.md: the coin, and its circuit on wires over any field of characteristic 2.
A wire is an array of points with xor as its sum."""
import os
import re
from functools import reduce

import numpy as np

from base import NOTE

TEXT = open(os.path.join(NOTE, "specs", "pingo.md")).read().split("**Table 6.**")[1].split("\x60" * 3)[1]
THRESHOLDS = [[int(x, 16) for x in re.findall(r"\b[0-9a-f]{11}\b", t)] for t in re.split(r"J\d thresholds", TEXT)[1:]]
ALIASES = [[int(x) for x in t.split()] for t in re.findall(r"aliases(.*)", TEXT)]
BLOCKS, ROUNDS = (8, 8, 9, 9, 9), 25


def coin(bits, far):
    """The coin E of the 94 + n_E fair bits of one attempt."""
    def digit(J):
        c, rest = sum(b << e for e, b in enumerate(bits[47 * J:47 * J + 4])), bits[47 * J + 4:47 * J + 47]
        return c if 0 in rest and THRESHOLDS[J][c] >> 42 - rest.index(0) & 1 else ALIASES[J][c]
    chain = bits[94:]
    return (256 * chain.index(0) if 0 in chain else far) + 16 * digit(1) + digit(0)


def circuit(fair, beta, far):
    """A generator for the rounds 1 to 25, on the 94 + n_E wires fair and the wires beta[a][l].
    It yields the outputs of a round as triples (products, linear part, masked), and takes the list of their new wires or public bits."""
    zero = np.zeros_like(fair[0])
    add = lambda terms: reduce(np.bitwise_xor, terms, zero)
    w = {}  # the wires by name

    def cells(J, table, bit):
        """The sum of products m_x that gives this bit of the table at all 16 cells."""
        f = [sum(table[c] >> bit & 1 for c in range(16) if c & x == c) % 2 for x in range(16)]
        return add(w["m", J, x] for x in range(16) if f[x])

    def first(J, B):
        at = sum(BLOCKS[:B - 1])
        return [(w["h", J, B, s - 1] ^ w["h", J, B, s], cells(J, THRESHOLDS[J], 43 - at - s)) for s in range(1, BLOCKS[B - 1] + 1)]

    def digit(J, r):
        bit = lambda B, s: fair[47 * J + 3 + sum(BLOCKS[:B - 1]) + s]
        if r == 1:
            w.update({("m", J, 0): zero ^ 1} | {("m", J, 1 << e): fair[47 * J + e] for e in range(4)})
            w.update({("h", J, B, s): bit(B, 1) if s else zero ^ 1 for B in range(1, 6) for s in (0, 1)})
        for x in range(16):
            if r == 1 and x.bit_count() == 2 or r == 2 and x.bit_count() > 2:
                y = 3 if x == 15 else x & -x
                yield ("m", J, x), [(w["m", J, y], w["m", J, x - y])], zero
        for B in range(1, 6):
            if r < BLOCKS[B - 1]:
                yield ("h", J, B, r + 1), [(w["h", J, B, r], bit(B, r + 1))], zero
        for B in range(2, 6):
            if r == BLOCKS[B - 1]:
                yield ("V", J, B), first(J, B), zero
        P = lambda B: w["P", J, B] if B > 1 else w["h", J, 1, 8]
        if 8 <= r <= 10:
            yield ("P", J, r - 6), [(P(r - 7), w["h", J, r - 6, BLOCKS[r - 7]])], zero
        if r == 11:
            yield ("kp", J), first(J, 1) + [(P(B - 1), w["V", J, B]) for B in range(2, 6)], zero
        for e in range(4 if r == 12 else 0):
            alias = cells(J, ALIASES[J], e)
            yield ("E", 4 * J + e), [(w["kp", J], w["m", J, 1 << e] ^ alias)], alias

    def column(l):
        u, *rest = [b[l] for b in beta] + [x for name, x in w.items() if name[:2] == ("carry", l - 1)]
        for t in range(0, len(rest), 2):
            x, y = rest[t], rest[t + 1] if t + 1 < len(rest) else zero
            if l < 12:
                yield ("carry", l, t), [(u ^ y, x ^ y)], y
            u = u ^ x ^ y
        w["w", l] = u

    def E(l):
        if l < 8:
            return w["E", l]
        return add([w["q", s] ^ w["q", s + 1] for s in range(nE) if s >> l - 8 & 1] + [w["q", nE]] * (far // 256 >> l - 8 & 1))

    def last(l):
        if l == 0:
            return ("d", 0), [], w["w", 0] ^ E(0)
        x, y = w["w", l - 1], E(l - 1)
        return ("d", l), [(x, y)], w["w", l] ^ E(l) ^ (1 ^ w["d", l - 1]) * (x ^ y)

    nE = len(fair) - 94
    w["q", 0], w["q", 1] = zero ^ 1, fair[94]
    for r in range(1, ROUNDS + 1):
        out = [*digit(0, r), *digit(1, r)]
        if r < nE:
            out.append((("q", r + 1), [(w["q", r], fair[94 + r])], zero))
        if r <= 13:
            out += column(r - 1)
        if r >= 13:
            out.append(last(r - 13))
        new = yield [(products, linear, name[0] != "d") for name, products, linear in out]
        w.update(zip((name for name, _, _ in out), new, strict=True))


def rounds(fair, beta, far, reply):
    """Runs the circuit. reply(r, outputs) gives the new wires of round r."""
    run, new = circuit(fair, beta, far), None
    for r in range(1, ROUNDS + 1):
        new = reply(r, run.send(new))


def counts(nE, slots):
    """The counts of masked outputs and of products of one attempt."""
    seen, zero = [], np.zeros(1, np.uint8)
    rounds([zero] * (94 + nE), [[zero] * 13] * slots, 0, lambda r, out: seen.extend(out) or [zero] * len(out))
    return sum(masked for _, _, masked in seen), sum(len(products) for products, _, _ in seen)
