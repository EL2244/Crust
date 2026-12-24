#!/usr/bin/env python3
"""The leaf and the closes as relations for the wallet proof's second verifier. It reads "proofs sample"."""
import sys
from math import ceil
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'quantum-proofs/quantum-lattice-fold-extraction/proof'))
from verify import (BIT0, D, P, RELATIONS, SPARE, TABLES, VALUE, Payment, elements, key, kmul, kscale, ksum, main, need,
                    plus, transposed)

M, TOP, ROWS, BETA = 11072, 128, 132, 1 << 16
KEY = key(b'value commitment 2 11072', 'commitment key', 3, M // D, D)


class Leaf(Payment):
    """Open(cv; r, x) and val(x) = v(w), in place of the balance."""
    batch_rows = ROWS

    def balance(self, value):
        signed = lambda bits: plus((1, self.number(bits)), (-(1 << bits - 1), {'one': 1}))
        x, k = [signed(25) for _ in range(4)], [signed(10) for _ in range(3)]
        for j in range(4):
            digit = {}
            for sign, (low, high) in zip((1, 1, -1, -1), value):
                for i, cell in enumerate([*low, *high][16 * j:16 * j + 16]):
                    digit[cell] = sign << i
            self.zero(plus((1, digit), (1, k[j - 1] if j else {}), (-BETA, k[j] if j < 3 else {}), (-1, x[j])))
        self.ring_map(KEY, SPARE, [{}] * TOP + x)


class Close:
    """Cl(C, u; S, k), with u = lim(b) at the root, and with u = x* and Open(cv*; r*, x*) at a transfer."""
    groups, batch_rows = 2, ROWS

    def __init__(self, kind, _):
        self.transfer = kind == 'transfer'
        self.h1 = 10 if self.transfer else 6
        self.first_bit = M // D + 1
        self.strips = ceil((self.first_bit + (ceil(M / D / 3) if self.transfer else 0)) / self.h1)

    def weigh(self, x, group, row, node, column, k):
        need(len(x) == 40 + 594 * (1 + self.transfer), 'public input')
        place = int.from_bytes(x[32:40], 'little', signed=True)
        need(abs(place) < 1 << 63, 'public input')
        public = elements(x[40:], 'public input').reshape(-1, ROWS)
        weight = [kmul(group[g], row) for g in range(len(public))]
        target = sum(ksum(kscale(w, c)) for w, c in zip(weight, public))
        limb = weight[0][TOP:]
        numbers = [((limb[j + 1] - kscale(limb[j], BETA)) % P, 4) for j in range(3)]  # the carries, through Lambda
        if self.transfer:
            numbers += [((limb[j] + weight[1][TOP + j]) % P, 9) for j in range(4)]
        else:
            sign = -1 if place < 0 else 1
            target -= ksum(kscale(limb, [sign * (abs(place) >> 16 * j & 0xffff) for j in range(4)]))
        digits = [transposed(KEY, weight[0])]
        for w, n in numbers:  # n octal digits, less 2^(3n - 1)
            digits.append(kscale(w[None], 8 ** np.arange(n)))
            target += kscale(w, 1 << 3 * n - 1)
        digits = np.concatenate(digits)
        out = np.zeros((len(TABLES), k, D, 4), np.int64)
        i = np.arange(len(digits))
        np.add.at(out, (VALUE, column[i // D], i % D), kmul(digits, node[i // D]))
        if self.transfer:
            i = np.arange(M)
            element = self.first_bit + i // (3 * D)
            np.add.at(out, (BIT0 + i // D % 3, column[element], i % D), kmul(transposed(KEY, weight[1]), node[element]))
        return target % P, out % P


RELATIONS.update(leaf=Leaf, root=Close, transfer=Close)
main()
