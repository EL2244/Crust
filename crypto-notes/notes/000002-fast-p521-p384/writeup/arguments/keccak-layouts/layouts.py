#!/usr/bin/env python3
"""Operations per Keccak round for three ways of holding one state in vector registers.

Each layout runs on a model of the vector instructions that counts them, and is checked against hashlib's SHAKE256.
  planes   five 512-bit registers, one plane each, with an exchange between registers in every round
  skewed   five 512-bit registers, position (x, y) in register ax + by at lane kx; one exchange in four rounds
  lines    the 256-bit round of examples/schnorr/shake256.h, read from that file
Loads of constants and copies between registers are not counted.  Latency: 3 for a permutation across 128-bit halves, else 1.
Ports as in the table for Ice Lake in chapter 1.  Operations per port and the longest chain are lower bounds;
the two schedules give each operation a port that runs it, the oldest ready operation first or the one with the longest chain behind it.
"""
import collections, hashlib, pathlib, re

M = (1 << 64) - 1
HEADER = (pathlib.Path(__file__).resolve().parents[3] / "examples/schnorr/shake256.h").read_text()
RC = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{16}", HEADER)]
RHO, x, y = {(0, 0): 0}, 1, 0
for t in range(24):
    RHO[x, y] = (t + 1) * (t + 2) // 2 % 64
    x, y = y, (2 * x + 3 * y) % 5

PORTS = {512: {"logic": "05", "rotation": "0", "permutation": "5"},
         256: {"logic": "015", "blend": "015", "rotation": "01", "permutation": "5", "shuffle in halves": "15"}}
count, trace = collections.Counter(), []


class V:
    """A register: its words, the time at which it is ready, and the operation that made it."""
    def __init__(self, words, time=0, by=None): self.w, self.t, self.by = [v & M for v in words], time, by
    def __xor__(self, o): return op("logic", [p ^ q for p, q in zip(self.w, o.w)], self, o)


def op(kind, words, *args):
    count[kind] += 1
    trace.append((kind, [a.by for a in args if a.by is not None]))
    return V(words, max(a.t for a in args) + latency(kind), len(trace) - 1)

def latency(kind): return 3 if kind == "permutation" else 1

def schedule(ports, by_chain):
    """Cycles for the operations in trace, one operation per port and cycle."""
    chain, done, left, now = [0] * len(trace), {}, list(range(len(trace))), 0
    for i in reversed(left):
        chain[i] += latency(trace[i][0])
        for j in trace[i][1]: chain[j] = max(chain[j], chain[i])
    if by_chain: left.sort(key=lambda i: -chain[i])
    def seat(i, taken, seen):
        for p in ports[trace[i][0]]:
            if p not in seen:
                seen.add(p)
                if p not in taken or seat(taken[p], taken, seen):
                    taken[p] = i
                    return True
    while left:
        taken = {}
        for i in left:
            if all(done.get(j, now + 1) <= now for j in trace[i][1]): seat(i, taken, set())
        for i in taken.values():
            done[i] = now + latency(trace[i][0])
            left.remove(i)
        now += 1
    return max(done.values())

def rol(v, n): return (v << n | v >> (64 - n)) & M
def keep(mask, words): return [v if mask >> i & 1 else 0 for i, v in enumerate(words)]
def table(p, q, r, imm):
    out = 0
    for i in range(8):
        if imm >> i & 1: out |= (p if i & 4 else ~p) & (q if i & 2 else ~q) & (r if i & 1 else ~r)
    return out
def ternary(a, b, c, imm, mask=255): return op("logic", keep(mask, [table(*w, imm) for w in zip(a.w, b.w, c.w)]), a, b, c)
def rotate(a, by, mask=255): return op("rotation", keep(mask, map(rol, a.w, by)), a)
def permute(a, index, mask=255): return op("permutation", keep(mask, [a.w[i] for i in index]), a)
def permute2(a, index, b): return op("permutation", [(a.w + b.w)[i] for i in index], a, b)


# Five 512-bit registers.  A place is a map (x, y) -> (register, lane), linear modulo 5.

def place(a, b, k, l): return lambda x, y: ((a * x + b * y) % 5, (k * x + l * y) % 5)
def inv(a): return pow(a, 3, 5)
def turn(a, by): return permute(a, [(i - by) % 5 for i in range(5)] + [5, 6, 7]) if by % 5 else a

def exchange(s, old, new):
    """From place old to place new, where each new register takes one word of each old one: 12 two-source permutations."""
    at = {(new(x, y)[0], old(x, y)[0]): (old(x, y)[1], new(x, y)[1]) for x in range(5) for y in range(5)}
    assert len(at) == 25
    pair = lambda i, js: permute2(s[i], ([l for j in js for l in (at[j, i][0], 8 + at[j, i + 1][0])] + [0] * 8)[:8], s[i + 1])
    four = lambda u, v, n: permute2(u, [4 * n, 4 * n + 1, 4 * n + 8, 4 * n + 9, 4 * n + 2, 4 * n + 3, 4 * n + 10, 4 * n + 11], v)
    def last(w, n, j):
        index = [0] * 8
        for i in range(5): index[at[j, i][1]] = 4 * n + i if i < 4 else 8 + at[j, 4][0]
        return permute2(w, index, s[4])
    u, v = pair(0, range(4)), pair(2, range(4))
    w = [four(u, v, 0), four(u, v, 1), four(pair(0, [4]), pair(2, [4]), 0)]
    return [last(w[j // 2], j % 2, j) for j in range(5)]

def round5(s, layout, r, home):
    a, b, k = layout
    c = ternary(ternary(s[0], s[1], s[2], 0x96), s[3], s[4], 0x96)                    # theta: lane kx holds the parity of column x
    left, right = turn(c, k), turn(rotate(c, [1] * 8), -k)
    by = [[0] * 8 for _ in s]
    for (x, y), n in RHO.items(): by[(a * x + b * y) % 5][k * x % 5] = n
    s = [rotate(ternary(v, left, right, 0x96), n) for v, n in zip(s, by)]             # theta, rho
    a, b, l = (a + b) % 5, 3 * a % 5, 3 * k % 5                                       # pi moves nothing: x = x' + 3y', y = x'
    if a:                                                                             # the lane is made to depend on y alone
        c = -k * inv(a) % 5
        s, l = [turn(v, c * i) for i, v in enumerate(s)], (l + c * b) % 5
    else:
        s, (a, b, _) = exchange(s, place(a, b, k, l), place(home[0], home[1], 0, home[2] * home[1] * inv(home[0]) * 4)), home
        l = home[2] * b * inv(a) * 4 % 5
    s = [ternary(s[i], s[(i + a) % 5], s[(i + 2 * a) % 5], 0xd2) for i in range(5)]   # chi, across registers
    s[0] = s[0] ^ V([RC[r]] + [0] * 7)                                                # iota
    if b:                                                                             # the lane is made to depend on x alone
        c = -l * inv(b) % 5
        return [turn(v, c * i) for i, v in enumerate(s)], (a, b, c * a % 5)
    return exchange(s, place(a, b, 0, l), place(home[0], home[1], home[2], 0)), home

def five(home):
    def permutation(words, log):
        at, s = place(*home, 0), [V([0] * 8) for _ in range(5)]
        for i, v in enumerate(words):
            j, l = at(i % 5, i // 5)
            s[j].w[l] = v
        layout = home
        for r in range(24):
            before, was = count.copy(), layout
            s, layout = round5(s, layout, r, home)
            log.append((was, count - before, max(v.t for v in s)))
        assert layout == home
        return [s[at(i % 5, i // 5)[0]].w[at(i % 5, i // 5)[1]] for i in range(25)]
    return permutation, list(range(17)), [0] * 25, 0


# The round of shake256.h: its statements are evaluated as they stand.

def lines():
    text = HEADER[HEADER.index("#if SHAKE256_WIDTH == 256"):HEADER.index("#elif SHAKE256_WIDTH == 128")]
    numbers = lambda name: [int(v) for v in re.search(name + r"\[\d+\] = \{(.*?)\}", text).group(1).split(",")]
    body = re.search(r"r < 24; r\+\+\) \{(.*?)\n        \}", text, re.S).group(1).replace("__m256i", "").replace("(long long)", "")
    steps, depth, now = [], 0, ""
    for ch in body:
        depth += (ch == "(") - (ch == ")")
        if ch in ",;" and not depth: steps, now = steps + [compile(now.strip(), "round", "exec")], ""
        else: now += ch
    two = lambda imm: [imm >> 2 * i & 3 for i in range(4)]
    blend = lambda lanes: lambda a, b: op("blend", [(b if i in lanes else a).w[i] for i in range(4)], a, b)
    names = dict(
        KT=ternary, KP=lambda a, i: permute(a, two(i)), KS=lambda a: op("shuffle in halves", [a.w[i ^ 1] for i in range(4)], a),
        KV=lambda *w: V(w), KR=lambda a, *n: rotate(a, n), KB=blend({1, 3}), KC=blend({1, 2}), shake256_rc=RC,
        _mm256_rol_epi64=lambda a, n: rotate(a, [n] * 4), _mm256_maskz_rolv_epi64=lambda m, a, n: rotate(a, n.w, m),
        _mm256_maskz_permutex_epi64=lambda m, a, i: permute(a, two(i), m), _mm256_permutex2var_epi64=lambda a, i, b: permute2(a, i.w, b),
        _mm256_maskz_ternarylogic_epi64=lambda m, a, b, c, i: ternary(a, b, c, i, m), _mm256_set1_epi64x=lambda v: V([v] * 4))
    def permutation(words, log):
        e = dict(names, k=V([0] * 4), **{f"y{i}": V(words[4 * i:4 * i + 4]) for i in range(7)})
        for r in range(24):
            before, e["r"] = count.copy(), r
            for step in steps: exec(step, e)
            log.append(("", count - before, max(e[f"y{i}"].t for i in range(7))))
        out = [v for i in range(7) for v in e[f"y{i}"].w]
        return out[:24] + [0, 0, 0, out[27] ^ RC[23]]
    zero = [v & M for v in numbers("shake256_zero")]
    return permutation, numbers("shake256_place"), zero + [0] * (28 - len(zero)), int(re.search(r"TURNED (\w+)", text).group(1), 0)


def shake(layout, message, log):
    permutation, where, state, turned = layout
    padded = bytearray(message + b"\x1f" + bytes(135 - len(message) % 136))
    padded[-1] |= 0x80
    state = list(state)
    for at in range(0, len(padded), 136):
        for i in range(17): state[where[i]] ^= int.from_bytes(padded[at + 8 * i:at + 8 * i + 8], "little")
        state = permutation(state, log)
    return b"".join((state[where[i]] ^ -(turned >> i & 1) & M).to_bytes(8, "little") for i in range(17))


for name, layout, period, ports, width in (("planes", five((0, 1, 1)), 1, 2, 512), ("skewed", five((1, 3, 1)), 4, 2, 512), ("lines", lines(), 1, 3, 256)):
    for n in (0, 1, 135, 136, 137, 500):
        message, log = bytes(7 * i + n & 255 for i in range(n)), []
        assert shake(layout, message, log) == hashlib.shake_256(message).digest(136), (name, n)
    print(f"{name}: agrees with SHAKE256")
    for was, c, _ in log[:period]:
        print(f"  round{f' from (a, b, k) = {was}' if was else ''}: {sum(c.values())} operations ({', '.join(f'{v} {k}' for k, v in sorted(c.items()))})")
    mean = sum(sum(c.values()) for _, c, _ in log[:24]) / 24
    print(f"  per round over 24: {mean:.1f} operations, {mean / ports:.1f} cycles by ports, {log[23][2] / 24:.1f} by the longest chain")
    trace.clear()
    shake(layout, b"", [])
    print(f"  scheduled: {schedule(PORTS[width], False) / 24:.1f} cycles oldest first, {schedule(PORTS[width], True) / 24:.1f} longest chain first")
