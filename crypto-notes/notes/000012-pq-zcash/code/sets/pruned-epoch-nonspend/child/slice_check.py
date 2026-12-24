# Reads the output of "child ... r" (standard input) and checks on symbols, for every witness:
# the adders of a row are one run of BLAKE3's cipher, and its counter, length and flags lie off the slice of the child's own calls.
# Then it plants faults in the lists, each of which the check must refuse.
import sys

FIRST = 240  # half word h is half h % 2 of word FIRST + h // 2
A, B, C, D, W = 284, 282, 286, 280, 271  # rows a, b, c (its two words exchanged), d of the first state; the message word, twice
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]


def read(lines):
    terms, nodes, adders = [], {}, {}
    for a in (l.split() for l in lines):
        if a[0] in "ABC":
            terms.append((a[0], int(a[1]), int(a[2]), int(a[3]), int(a[4], 16), *map(int, a[5:])))
        elif a[0] == "node":
            nodes[int(a[1])] = tuple(map(int, a[2:]))
        elif a[0] == "add":
            adders[int(a[1])] = tuple(map(int, a[2:]))
    return terms, nodes, adders


class Symbols:
    """Expressions in + (mod 2^32), xor and rotation, numbered so that equal expressions have equal numbers."""

    def __init__(self):
        self.number, self.term = {}, []

    def make(self, t):
        if t not in self.number:
            self.number[t] = len(self.term)
            self.term.append(t)
        return self.number[t]

    def add(self, *x):
        parts = []
        for e in x:
            parts += self.term[e][1] if self.term[e][0] == "add" else [e]
        return parts[0] if len(parts) == 1 else self.make(("add", tuple(sorted(parts))))

    def mix(self, x, y, r):
        return self.make(("mix", min(x, y), max(x, y), r))


def cipher(s, state, m0):
    """Seven rounds of BLAKE3 on the message (m0, 0, .., 0)."""
    v, m = list(state), [m0] + [None] * 15
    for _ in range(7):
        for i in range(8):
            a, b, c, d = (4 * k + (i + k * (i // 4)) % 4 for k in range(4))
            for w, r1, r2 in (m[2 * i], 16, 12), (m[2 * i + 1], 8, 7):
                v[a] = s.add(v[a], v[b], *([] if w is None else [w]))
                v[d] = s.mix(v[d], v[a], r1)
                v[c] = s.add(v[c], v[d])
                v[b] = s.mix(v[b], v[c], r2)
        m = [m[j] for j in PERMUTATION]
    return v


def product(a, b):
    r = 0
    for i in range(64):
        r ^= a * (b >> i & 1)
        a = (a << 1 & 2**64 - 1) ^ (0x1B if a >> 63 else 0)
    return r


def place(terms, lam, q, k):
    """The constraint bit x form = form at a place, as its three lists of (coefficient, word, view, mask or bit, row)."""
    return [[t[4:] for t in terms if t[:3] == (x, lam, q) and (x == "A" or t[3] == k)] for x in "ABC"]


def forced(terms, word):
    """(bit, constant) if some constraint says word = bit x constant; places with q <= 4 also read Keccak's outputs."""
    for t in terms:
        if t[0] == "C" and t[4:] == (1, word, 0, 255, 0) and t[2] > 4:
            a, b, c = place(terms, t[1], t[2], t[3])
            if len(a) == len(c) == 1 and a[0][0] == a[0][2] == 1 and all(x[1:] == (-1, 0, 255, 0) for x in b) and len(b) < 2:
                return (a[0][1], a[0][3]), b[0][0] if b else 0
    return None


def linear(c, word):
    """The images of the 64 bits of word under the terms c."""
    mask = lambda j: sum(255 << 8 * i for i in range(8) if j >> i & 1)
    out = []
    for z in range(64):
        y = 0
        for co, w, view, j, row in c:
            if w == word:
                y ^= product(co, 1 << z & mask(j)) if view == 0 and row == 0 else -1
        out.append(y)
    return out


def check(terms, nodes, adders):
    """Returns the first claim that fails, or None, and the possible (counter, length, flags)."""
    s = Symbols()
    half = lambda word, i: 2 * (word - FIRST) + i
    value, used = {half(W, 0): s.make("m"), half(W, 1): s.make("m")}, set()

    def at(h):
        if h not in value:
            if h in nodes:
                value[h] = s.mix(at(nodes[h][0]), at(nodes[h][1]), nodes[h][2])
            elif h in adders and max(adders[h]) >= 0:
                used.add(h)
                value[h] = s.add(*(at(x) for x in adders[h] if x >= 0))
            else:
                value[h] = s.make(("free", h))
        return value[h]

    # both halves of W hold the same number: W = (1 + X^32) x (the four low bytes of another word)
    both = [place(terms, t[1], t[2], t[3]) for t in terms if t[0] == "C" and t[5] == W]
    if len(both) != 1 or both[0][1] or sorted(x[0] for x in both[0][2]) != [1, 1 + 2**32] or any(x[3] > 15 for x in both[0][2] if x[1] != W):
        return "message word", None
    v = cipher(s, [at(half(x, i ^ 2 * (x == C))) for x in (A, B, C, D) for i in range(4)], s.make("m"))
    # the shown nullifier is v[i] xor v[i + 8]: each of its words is tied to words of sums by one linear constraint
    identity, turn = [1 << z for z in range(64)], [1 << (z & 32 | z + 16 & 31) for z in range(64)]
    for k in range(4):
        a, b, c = place(terms, 15, 3, k)
        words = sorted({x[1] for x in c} - {FIRST + k})
        if a or linear(c, FIRST + k) != identity:
            return "output", None
        for i in range(2):
            want = v[2 * k + i], v[2 * k + i + 8]
            if len(words) == 2:
                ok = all(linear(c, w) == identity for w in words) and sorted(at(half(w, i)) for w in words) == sorted(want)
            else:
                ok = len(words) == 1 and linear(c, words[0]) == turn and at(half(words[0], i)) == s.mix(*want, 16)
            if not ok:
                return "rounds or output", None
    if any(max(x) >= 0 and h not in used for h, x in adders.items()):
        return "an adder outside the call", None
    f = [forced(terms, w) for w in (C, C + 1, D, D + 1)]
    if None in f or len({x[0] for x in f}) != 1:
        return "constants not forced", None
    if [f[1][1], f[0][1]] != [IV[0] | IV[1] << 32, IV[2] | IV[3] << 32]:
        return "initial value", None
    cases = [(f[2][1] * bit, f[3][1] * bit & 2**32 - 1, f[3][1] * bit >> 32) for bit in (0, 1)]
    if any(c[1:] == (64, 27) for c in cases):
        return "on the slice", cases
    if cases[1] != (0, 32, 10):
        return "not the last block of the nullifier's hash", cases
    return None, cases


sys.setrecursionlimit(10000)
terms, nodes, adders = read(sys.stdin)
failed, cases = check(terms, nodes, adders)
print("terms", len(terms), "nodes", len(nodes), "sums", len(adders), "idle", sum(max(x) < 0 for x in adders.values()))
print("one call of BLAKE3's cipher, off the slice:", "yes" if failed is None else "NO: " + failed)
print("(counter, length, flags) is one of", cases, "and the slice has length 64 and flags 27")
faults = [("term dropped", [t for t in terms if t != u], nodes, adders) for u in terms if u[1:3] in ((15, 6), (15, 3)) or u[1:4] == (11, 7, 7) and u[0] == "C"]
faults += [("rotation changed", terms, {**nodes, h: (x, y, r ^ 1)}, adders) for h, (x, y, r) in nodes.items()]
faults += [("summand changed", terms, nodes, {**adders, h: (p, 64)}) for h, (p, q) in adders.items()]
faults += [("flags of the slice", [t[:4] + (64 | 27 << 32,) + t[5:] if t[:4] == ("B", 15, 6, 1) else t for t in terms], nodes, adders)]
for kind in dict.fromkeys(f[0] for f in faults):
    mine = [f for f in faults if f[0] == kind]
    refused = sum(check(*f[1:])[0] is not None for f in mine)
    failed = failed or refused < len(mine)
    print(f"{kind}: {refused} of {len(mine)} refused")
sys.exit(bool(failed))
