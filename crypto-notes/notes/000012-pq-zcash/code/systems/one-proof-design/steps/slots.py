#!/usr/bin/env python3
"""slots.py PROGRAM: the mechanical check of Theorem B7 on the wallet proof's verifier, as the batch proves it.

The batch commits to the input lanes of the calls and to the hints, and knows only the fixed rows and the wires that
vanish. The check shows that these force what the verifier does on some string: each input lane is made of fresh proof
bytes or is tied to earlier lanes as the lane operations say, each byte is read once, the statement is the first bytes,
and each hint has one solution. The format is that of shared/wallet-proof/program.h. Mutants drop one constraint."""
import random, struct, sys
READ, XOR, CALL, SWAP, COMPARE, BITS = range(6)
VIEW, SUM, PUBLIC, HINT = range(4)
NO = 2**32 - 1


class Fault(Exception):
    pass


def need(c, *why):
    if not c:
        raise Fault(*why)


class Slot:
    def __init__(s, path):
        f = open(path, 'rb')
        s.calls, s.hints, s.public, s.bytes, s.depth, s.symbol = struct.unpack('<6I', f.read(24))
        part = lambda fmt: list(struct.iter_unpack(fmt, f.read(struct.unpack('<Q', f.read(8))[0] * struct.calcsize(fmt))))
        s.ops, s.wires = part('<4IQ'), part('<4B13I')
        s.plain, s.zero = ([x for x, in part('<I')] for _ in 'ab')
        s.scaled, s.products = part('<2I'), part('<2I')
        s.const, s.maps = ([a | b << 64 for a, b in part('<2Q')] for _ in 'ab')
        s.fixed = part('<8I2Q')

    def terms(s, i):
        """constant, {wire: coefficient} and products of a sum; any other wire is itself"""
        t, _, _, _, _, k, _, _, _, _, _, x0, nx, l0, nl, p0, np = s.wires[i]
        if t != SUM:
            return 0, {i: 1}, []
        return s.const[k], {**dict.fromkeys(s.plain[x0:x0 + nx], 1), **{w: s.const[c] for w, c in s.scaled[l0:l0 + nl]}}, s.products[p0:p0 + np]

    def view(s, i):
        w = s.wires[i]
        return (s.maps[128 * w[4]:128 * w[4] + 128], w[7:11]) if w[0] in (VIEW, HINT) else None


def rank(v):
    rows = {}
    for x in v:
        while x and x.bit_length() in rows:
            x ^= rows[x.bit_length()]
        rows[x.bit_length()] = x
    return len(rows) - (0 in rows)


def mul(a, b):
    r = 0
    for i in range(b.bit_length()):
        r ^= a * (b >> i & 1)
        a = a << 1 ^ (a >> 127) * (1 << 128 | 0x87)
    return r


def check(P):
    one = [1 << i for i in range(128)]
    rows = {}   # halves of the fixed rows
    for r in P.fixed:
        for j in 0, 1:
            k = frozenset((r[2 * j], r[2 * j + 1], r[4 + j])) - {NO}
            need(k or not r[8 + j], 'a false row')
            rows[k, r[8 + j]] = 0
    rows.pop((frozenset(), 0), 0)
    single, about = {}, {}   # vanishing wires: a constant plus one view, by first lane; the others by each wire in them
    for z in P.zero:
        c, lin, pr = P.terms(z)
        if not pr and len(lin) == 1 and P.wires[w := min(lin)][0] == VIEW and lin[w] == 1:
            single.setdefault(P.wires[w][7], []).append((c, *P.view(w)))
        for w in [*lin, *sum(pr, ())]:
            about.setdefault(w, []).append(z)
    by_lane = {}
    for i, w in enumerate(P.wires):
        if w[0] == VIEW:
            for l in w[7:11]:
                by_lane.setdefault(l, []).append(i)
            need(all(l == NO or l < 50 * P.calls or (l % 2 == 0 and l % 50 < 48 and (l // 50 - P.calls) * 12 + l % 50 // 4 < P.hints) for l in w[7:11]), 'a view of an unused lane', i)
    done, read, at, called, count, copies, i = set(), bytearray(P.bytes), {}, set(), dict.fromkeys('read tied short bits chosen'.split(), 0), {}, 0

    def known(l):
        return l == NO or (l // 50 in called if l & 1 else l in done)

    def define(l, kind):
        need(l % 2 == 0 and l < 50 * P.calls and l not in done, 'a lane written twice', l)
        done.add(l)
        count[kind] += 1

    def linear(w, bits):
        """wire w as a set of (lane, half) under values of the selector bits, or None"""
        if w in bits:
            return bits[w]
        if P.wires[w][0] == VIEW:
            m, l = P.view(w)
            return frozenset({(l[0], 0)}) ^ {(l[1], 0)} ^ {(l[2], 1)} ^ {(l[3], 1)} if m == one else None
        c, lin, pr = P.terms(w)
        if P.wires[w][0] != SUM or c or set(lin.values()) - {1} or len(lin) + len(pr) > 3:
            return None
        s = frozenset()
        for x in [linear(y, bits) for y in lin] + [linear(v, bits) if bits.get(u) else frozenset() if u in bits else None for u, v in pr]:
            if x is None:
                return None
            s ^= x
        return s

    while i < len(P.ops):
        t, d, a, b, c = P.ops[i]
        i += 1
        if t == READ:
            need(known(b) and c <= 8 and not any(read[a:a + c]) and a + c <= P.bytes, 'bytes read twice', a)
            read[a:a + c] = b'\1' * c
            at[a] = d
            define(d, 'read' if c == 8 else 'short')
            if c < 8:   # the other bytes are a constant
                k = P.ops[i][4] if P.ops[i][:4] == (XOR, d, d, NO) else 0
                i += P.ops[i][:4] == (XOR, d, d, NO)
                need(b == NO and any(l[1:] == (NO,) * 3 and m[:64] == [0] * 8 * c + one[8 * c:64] and y == k and k % (1 << 8 * c) == 0
                                     for y, m, l in single.get(d, [])), 'free bytes in a short lane', d)
        elif t == XOR:
            need(known(a) and known(b), 'a lane read early', d)
            k = frozenset((d, a, b)) - {NO}, c
            if k in rows:
                rows[k] = 1
                define(d, 'tied')
            else:   # a digest that the swaps below put in its place
                need(b == NO and c == 0, 'a lane that nothing ties', d)
                copies[d] = a
                define(d, 'chosen')
        elif t == BITS:
            f, n = b & 63, b >> 8
            want = one[:64] + [1 << j - f if f <= j < f + n else 0 for j in range(64)]
            need(known(a) and ((c, want, (d, NO, a, NO)) in single.get(d, [])), 'a tag that nothing ties', d)
            define(d, 'bits')
        elif t == SWAP:
            swaps = [P.ops[i - 1]]
            while P.ops[i][0] == SWAP:
                swaps.append(P.ops[i])
                i += 1
            sel = sorted({(x[2], x[4]) for x in swaps})
            lanes = {y + 2 * j for x in swaps for y in (x[1], x[3]) for j in range(4)}
            need(lanes <= done and set(copies) <= lanes and len(copies) == 4 and all(known(x) for x, _ in sel), 'swap')
            wire = [[w for w in by_lane[x] if P.view(w) == ([int(j == y) for j in range(128)], (x, NO, NO, NO))] for x, y in sel]
            need(all(wire), 'no selector')
            near = {z for l in copies.values() for w in by_lane.get(l, []) for z in about.get(w, [])}
            for v in range(1 << len(sel)):
                bits = {w[0]: v >> j & 1 for j, w in enumerate(wire)}
                place = {l: l for l in lanes}   # where each lane's content ends
                for _, p, x, q, y in swaps:
                    if v >> sel.index((x, y)) & 1:
                        for l in lanes:
                            if place[l] in range(p, p + 8) or place[l] in range(q, q + 8):
                                place[l] += q - p if place[l] in range(p, p + 8) else p - q
                have = set().union(*[(frozenset(e for e in s if not e[1]), frozenset(e for e in s if e[1])) for z in near if (s := linear(z, bits))] or [()])
                need(all(any(frozenset({(place[l], h), (x, h)}) in have for h in (0, 1)) for l, x in copies.items()), 'a digest that nothing places', d)
            copies = {}
        elif t == COMPARE:
            k = frozenset((a, at.get(b))), 0
            need(known(a) and k in rows, 'a comparison without its row', a)
            rows[k] = 1
        else:
            need(all(50 * d + 2 * l in done for l in range(25)) and d not in called and not copies, 'a call before its lanes', d)
            called.add(d)
    need(len(called) == P.calls and all(read), 'calls or bytes left over')
    need(all(rows.values()), 'a fixed row that no operation makes true')
    for k in range(P.public):
        need(any(P.wires[w][0] == PUBLIC and P.wires[w][5] == k and any(
            (t := P.terms(z))[0] == 0 and not t[2] and len(t[1]) == 2 and set(t[1].values()) == {1}
            and P.view(min(set(t[1]) - {w})) == (one, (at[8 * k], NO, NO, NO)) for z in about.get(w, [])) for w in about), 'a statement word', k)
    nonzero, kinds, h = set(), [0, 0, 0], 0
    for i, w in enumerate(P.wires):
        c, lin, pr = P.terms(i)
        need(w[0] != SUM or max([*lin, *sum(pr, ()), -1]) < i, 'a sum names a later wire', i)
        if w[0] != HINT:
            continue
        l, op, src = 50 * (P.calls + h // 12) + h % 12 * 4, w[2], w[6]
        h += 1
        kinds[op] += 1
        need(w[7:11] == (l, NO, l + 2, NO) and src < i and P.view(i)[0] == one and not w[5], 'place of a hint', i)
        need(all(v > i for v in by_lane.get(l, []) + by_lane.get(l + 2, [])), 'a hint read early', i)
        if op == 0:
            need(any(P.terms(z) == (0, {src: 1, i: 1}, []) for z in about.get(i, [])), 'a copy without its row', i)
        if op == 1:
            need(any(P.terms(z) == (1, {}, [(i, src)]) for z in about.get(i, [])), 'an inverse without its row', i)
            nonzero.add(src)
        if op == 2:   # src = sum of symbol j times basis j: unique if the basis is 1, z, .., z^7 with z outside GF(2^64)
            basis, sym = P.plain[w[11]:w[11] + 8], P.maps[128 * P.symbol:128 * P.symbol + 16]
            need(rank(sym) == 16 and all(power(x, 1 << 16) == x for x in sym), 'symbols')
            val = lambda y: {j: evaluate(P, y, basis[1], j) for j in (3, 0x1234567 << 90)}
            need(all(val(y) == {j: power(j, n) for j in val(y)} for n, y in enumerate(basis)), 'a basis that is not powers', i)
            need(any(val(y) == {j: power(j, 1 << 64) ^ j for j in val(y)} for y in nonzero), 'no test that z is outside the subfield', i)
            def symbol(y):   # which symbol of the hint a wire is, if any
                v = P.view(y)
                for j in range(8):
                    if v and v[1] == (l + 2 * (j > 3), NO, NO, NO) and v[0][:64] == [0] * (j % 4 * 16) + sym + [0] * (48 - j % 4 * 16):
                        return j
            ok = False
            for z in {z for y in by_lane[l] for z in about.get(y, [])}:
                c, lin, pr = P.terms(z)
                got = {(symbol(u), v) if symbol(u) is not None else (symbol(v), u) for u, v in pr} | {(0, basis[0]) for y in lin if symbol(y) == 0}
                rest = {y: x for y, x in lin.items() if symbol(y) != 0}
                ok |= got == set(enumerate(basis)) and (c, rest, []) in ((0, {src: 1}, []), P.terms(src))
            need(ok, 'symbols without their row', i)
    need(h == P.hints, 'hints')
    return count, kinds


def power(x, n):
    r = 1
    while n:
        r, x, n = mul(r, x) if n & 1 else r, mul(x, x), n >> 1
    return r


def evaluate(P, y, z, value, memo={}):
    """wire y as a function of wire z alone, at a value; None if it reads anything else"""
    if y == z:
        return value
    if (y, value) not in memo:
        w, r = P.wires[y], None
        if w[0] == HINT and w[2] == 0:
            r = evaluate(P, w[6], z, value)
        elif w[0] == VIEW:   # a view of the lanes of z, or of a copy of a function of z
            src = [i for i in (z, *P.owner.get(w[7], ())) if P.view(i) and P.view(i) == ([1 << j for j in range(128)], w[7:11])]
            x = evaluate(P, src[0], z, value) if src else None
            if x is not None:
                r = 0
                for j in range(128):
                    r ^= P.view(y)[0][j] * (x >> j & 1)
        elif w[0] == SUM:
            r, lin, pr = P.terms(y)
            for p in [((u,), c) for u, c in lin.items()] + [(p, 1) for p in pr]:
                x = [evaluate(P, u, z, value) for u in p[0]]
                if None in x:
                    r = None
                    break
                r ^= mul(mul(x[0], x[-1]) if x[1:] else x[0], p[1])
        memo[y, value] = r
    return memo[y, value]


if __name__ == '__main__':
    sys.setrecursionlimit(10**6)
    P = Slot(sys.argv[1])
    P.owner = {w[7]: (i,) for i, w in enumerate(P.wires) if w[0] == HINT}
    count, kinds = check(P)
    print(f'{P.calls} calls, {P.bytes} bytes, {P.hints} hints; input lanes: {count}; hints: {kinds[0]} copies, {kinds[1]} inverses, {kinds[2]} in symbols')
    rnd, zero, fixed, seen = random.Random(1), P.zero, P.fixed, {}
    def mutant(kind):
        try:
            check(P)
            r = 'passes: the row is one of the verifier\'s own tests'
        except Fault as e:
            r = e.args[0]
        seen[kind, r] = seen.get((kind, r), 0) + 1
    for j in rnd.sample(range(len(fixed)), 20):
        P.fixed = fixed[:j] + fixed[j + 1:]
        mutant('fixed row dropped')
    P.fixed = fixed
    for j in rnd.sample(range(len(zero)), 80):
        P.zero = zero[:j] + zero[j + 1:]
        mutant('vanishing wire dropped')
    for k in sorted(seen):
        print(*k, seen[k], sep=', ')
