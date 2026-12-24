"""Readers for the circuit file and its programs, in the byte formats of Lean's
`sec`, `hw` (TowerBytes/ImageLayout), `ByteWires.parse` and `pg`."""
import numpy as np

NONE = 2**32 - 1  # an empty lane field


def le(b, offset, size):
    return int.from_bytes(b[offset:offset + size], "little")


class CircuitFile:
    """A 1,024-byte header of 64-bit words, then 19 sections padded to 64 bytes."""

    def __init__(self, data):
        self.data = data

    def word(self, i):
        return le(self.data, 8 * i, 8)

    def section(self, i):
        start = 1024 + sum((self.word(24 + j) + 63) // 64 * 64 for j in range(i))
        return self.data[start:start + self.word(24 + i)]

    def shape(self, j):
        """The numbers that the digest of wallet format j (0 = V, 1 = S) hashes."""
        h = lambda i: self.word(64 * j + i)
        return [h(i) for i in range(16, 24)] + [
            15, self.word(8) * h(56), self.word(9) * h(56), h(55), 0, h(50)]


class LaneProgram:
    """A verifier over Keccak-f calls: lane 50c + 2i is input i of call c, and the next is output i.

    wires[i] is ("view", map, low lanes, high lanes), ("public", k) or
    ("sum", constant, [(coefficient, wire)], [(wire, wire)]).
    """

    RECORD_SIZES = [24, 56, 4, 4, 8, 8, 16, 16, 48]

    def __init__(self, b):
        tables, offset = [], 24
        for size in self.RECORD_SIZES:
            count = le(b, offset, 8)
            tables.append(b[offset + 8:offset + 8 + size * count])
            offset += 8 + size * count
        u32 = lambda t, width: np.frombuffer(t, "<u4").reshape(-1, width).tolist()
        words = lambda t: [le(t, i, 16) for i in range(0, len(t), 16)]
        lanes = lambda *xs: [x for x in xs if x != NONE]
        self.calls, self.record_bytes = le(b, 0, 4), le(b, 12, 4)
        plain = [x for x, in u32(tables[2], 1)]
        scaled, products = u32(tables[4], 2), u32(tables[5], 2)
        constants, columns = words(tables[6]), words(tables[7])
        self.maps = [columns[i:i + 128] for i in range(0, len(columns), 128)]
        self.wires = []
        for x in u32(tables[1], 14):
            kind = x[0] & 255
            if kind == 2:
                self.wires.append(("public", x[2]))
            elif kind != 1:
                self.wires.append(("view", x[1], lanes(x[4], x[5]), lanes(x[6], x[7])))
            else:
                linear = [(1, plain[i]) for i in range(x[8], x[8] + x[9])]
                linear += [(constants[k], w) for w, k in scaled[x[10]:x[10] + x[11]]]
                self.wires.append(("sum", constants[x[2]], linear, products[x[12]:x[12] + x[13]]))
        self.zero_wires = [x for x, in u32(tables[3], 1)]
        # A lane constraint has two halves: (lanes, constant), the XOR of the lanes being the constant.
        self.lane_constraints = []
        for i, x in enumerate(u32(tables[8], 12)):
            self.lane_constraints.append((lanes(x[0], x[1], x[4]), x[8] | x[9] << 32))
            self.lane_constraints.append((lanes(x[2], x[3], x[5]), x[10] | x[11] << 32))


class SlotProgram:
    """The block proof's program: four arrays of form numbers, and the constants of its BLAKE3 calls."""

    def __init__(self, b):
        h = self.header = [le(b, 4 * i, 4) for i in range(64)]
        sizes = [2048 * h[7], 16 * h[12], 8 * h[8], 12 * h[9], 4 * h[10] + 4, 8 * h[11],
                 4 * h[5], 4 * h[5], 4 * h[5], 4 * h[6], 4 * h[15], 4 * h[14], 4096 * h[0]]
        tables, offset = [], 256
        for size in sizes:
            tables.append(b[offset:offset + size])
            offset += (size + 63) // 64 * 64
        u32 = lambda i: np.frombuffer(tables[i], "<u4")
        self.form_start = u32(4)
        self.a, self.b, self.c, self.d = u32(6), u32(7), u32(8), u32(9)
        self.call_constants = np.frombuffer(tables[12], "<u8").reshape(-1, 4)
        self.ops = u32(10)

    def is_empty(self, forms, slot):
        """Whether the slot's form has no terms; slots past the array read form 0."""
        f = int(forms[slot]) if slot < len(forms) else 0
        return self.form_start[f] >= self.form_start[f + 1]

    def made_calls(self):
        """The offsets of the calls' constants, in the order of the op list."""
        length = {1: 4, 2: 5, 4: 5, 5: 6, 6: 9, 7: 4}
        ops, i, calls = self.ops.tolist(), 0, []
        while ops[i] != 0:
            if ops[i] == 6:
                calls.append(ops[i + 1])
            i += length[ops[i]]
        return calls
