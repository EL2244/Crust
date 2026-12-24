"""One Keccak permutation in general registers, to be interleaved (woven) with a vector routine that leaves
the integer units idle, namely the _with routines of kem_a64.py and dsa_a64.py.

state points to 208 bytes of scratch space, followed by the 200 bytes of the state, 25 consecutive words. Each
round reads the words from one of the two places and writes them to the other, using 19 registers. The column
sums stay in registers. Rotations are deferred into the shifted operands of later instructions (Becker,
Kannwischer, ePrint 2022/1243): between begin and end, word i is stored rotated right by OWED[i].
"""
from core import PLAIN, Mem, newg
from keccak import RC
from rounds_a64 import RHO, SOURCE

STATE = 208  # offset of the state; the scratch space is at 0


def source(x, y):
    """The index of the word that pi moves to position (x, y)."""
    return SOURCE[x + 5 * y]


def left(n):
    """The shift that rotates the last operand of a logical instruction left by n."""
    return [f'ror #{-n % 64}'] if n % 64 else []


# A result of chi at x takes the rotation of its operand at x + 2, except word 0, which takes that of its own
# operand.
OWED = [0] + [RHO[source((i + 2) % 5, i // 5)] for i in range(1, 25)]


class Lone:
    def __init__(self, file, f, state):
        self.f, self.state = f, state
        self.c = f.g(5)  # the column sums, not rotated
        self.constants = f.FASTP_ADR(newg, file.constant('rounds', RC, 8))

    def begin(self, block):
        """XORs a 136-byte block into the state, sums the columns and rotates the words by OWED."""
        f = self.f
        for i in range(25):
            at = Mem(self.state, STATE + 8 * i)
            w = f.ldr(newg, at)
            if i < 17:
                f.eor(w, w, f.ldr(newg, Mem(block, 8 * i)))
            self.add_to_column(i, w, 0)
            if OWED[i]:
                w = f.ror(newg, w, OWED[i])
            f.str(w, at)

    def resume(self, done):
        """Continues the permutation in another routine, after an even number of rounds."""
        f = self.f
        f.add(self.constants, self.constants, 8 * done)
        for i in range(25):
            self.add_to_column(i, f.ldr(newg, Mem(self.state, STATE + 8 * i)), OWED[i])

    def end(self):
        """Undoes the rotations by OWED."""
        f = self.f
        for i in range(25):
            if OWED[i]:
                at = Mem(self.state, STATE + 8 * i)
                w = f.ldr(newg, at)
                f.str(f.ror(newg, w, 64 - OWED[i]), at)

    def add_to_column(self, i, w, owed):
        """Adds word i, which w holds rotated right by owed, to the sum of its column; row 0 starts the
        sums."""
        f, c = self.f, self.c[i % 5]
        if i >= 5:
            f.eor(c, c, w, *left(owed))
        elif owed:
            f.ror(c, w, 64 - owed)
        else:
            f.mov(c, w)

    def rounds(self, n):
        """n rounds. After an odd number the words are in the scratch space."""
        f, c = self.f, self.c
        for k in range(n):
            read, written = (STATE, 0) if k % 2 == 0 else (0, STATE)
            d = [f.eor(newg, c[x - 1], c[(x + 1) % 5], *left(1)) for x in range(5)]
            for y in range(5):
                words = [source(x, y) for x in range(5)]
                rho = [RHO[i] for i in words]
                b = []  # theta: b[x] is the operand of chi at x, rotated right by rho[x]
                for i in words:
                    w = f.ldr(newg, Mem(self.state, read + 8 * i))
                    b.append(f.eor(newg, d[i % 5], w, *left(OWED[i])))
                out = []
                for x in range(5):
                    p, q = (x + 1) % 5, (x + 2) % 5
                    u = f.bic(newg, b[q], b[p], *left(rho[p] - rho[q]))  # rotated right by rho[q]
                    if x == y == 0:
                        f.eor(u, b[0], u, *left(rho[q]))
                        f.eor(u, u, f.ldr(newg, Mem(self.constants, 8 * k)))
                    else:
                        f.eor(u, u, b[x], *left(rho[x] - rho[q]))
                    out.append(u)
                    if x in (1, 3, 4):  # words are stored in pairs, the fifth alone
                        first = x - x % 2
                        at = Mem(self.state, written + 8 * (5 * y + first))
                        if x == 4:
                            f.str(u, at)
                        else:
                            f.stp(out[first], u, at)
                        for i in range(5 * y + first, 5 * y + x + 1):
                            self.add_to_column(i, out[i % 5], OWED[i])
        f.add(self.constants, self.constants, 8 * n)

    def weave(self, part):
        """Spreads the instructions that part() emits evenly among those of the current block; with PLAIN they
        follow."""
        block = self.f.blocks[-1]
        mine, block.code = block.code, []
        part()
        if PLAIN:
            block.code = mine + block.code
            return
        both = [((i + 0.5) / len(code), i, ins) for code in (mine, block.code) for i, ins in enumerate(code)]
        block.code = [ins for *_, ins in sorted(both, key=lambda t: t[:2])]
