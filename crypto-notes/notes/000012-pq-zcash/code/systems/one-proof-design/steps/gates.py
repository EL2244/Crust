#!/usr/bin/env python3
"""Checks by propagation that the gate tables force BLAKE3's compression (Lemma B1), for all inputs.

The tables give each position of layer l three forms, with T = AB + C, in committed bits, constants and values of layer l-1.
We write BLAKE3 with one symbol for each input bit and each carry. Starting from the places where programs read the inputs,
a position whose forms are known defines a value: a carry if they are the carry's gate, an XOR sum if A or B is zero. The
check passes if this reaches every carry, if the committed outputs come out as the final state, if each other committed
wire is defined once, and if every other position that must vanish is identically zero."""
import array, os, random, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))


def blake3():
    """gates {(A, B) -> (C, carry)} and the final state, as bit sets of symbols; symbols 0..1023 are cv, message, constants"""
    n = [1024]
    word = lambda o: [1 << 32 * o + i for i in range(32)]
    v, m, gates = [word(i) for i in range(8)] + [word(24 + i) for i in range(8)], [word(8 + i) for i in range(16)], {}

    def add(a, b):
        c, o = 0, []
        for i in range(32):
            o.append(a[i] ^ b[i] ^ c)
            if i < 31:
                k = 1 << n[0]
                n[0] += 1
                gates[frozenset((a[i] ^ c, b[i] ^ c))] = c, k
                c = k
        return o
    rot = lambda a, b, r: [a[(i + r) % 32] ^ b[(i + r) % 32] for i in range(32)]
    for r in range(7):
        for i, (a, b, c, d) in enumerate([(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                                          (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]):
            for w, p, q in (m[2 * i], 16, 12), (m[2 * i + 1], 8, 7):
                v[a] = add(add(v[a], v[b]), w)
                v[d] = rot(v[d], v[a], p)
                v[c] = add(v[c], v[d])
                v[b] = rot(v[b], v[c], q)
        m = [m[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
    return gates, v


def place(g, par, b):   # ppos of programs.h: bit b of word g of the call of this parity -> lane, position
    p = b & 3
    return 32 * (p % 3 == 0) + g + 10 * (p > 1), par << 5 | b & 28 | b >> 5


def tables():
    """forms[l, gate, z][selector] = list of variables; selectors are C, A, B and the weight of lower output constraints"""
    x = array.array('Q', subprocess.run([HERE + '/bin/gates'], capture_output=True, check=True).stdout)
    forms = {}
    for i, j, mask in zip(x[::3], x[1::3], x[2::3]):
        l, row, col = i >> 9, j >> 6, j & 63
        if 128 <= row < 256 and l == 0:
            continue   # plane 0's wires are committed, and this table is not read
        assert row < (20 if l in (1, 2) else 128) or 128 <= row < 244 or row >= 256, 'an entry that the verifier does not read'
        var = ('bit', row, col) if row < 128 else ('wire', l - 1, row - 128, col) if row < 256 else ('const', l, 64 * (row - 256) + col)
        for z in range(64):
            if mask >> z & 1:
                forms.setdefault((l, i >> 2 & 127, z), [[], [], [], []])[i & 3].append(var)
    return forms


def check(forms, gates, final, par):
    """the first fault for the call of this parity, or None"""
    val, out = {}, {}
    for g in range(10):
        for b in range(128):
            if g < 6:
                val['bit', *place(g, par, b)] = 1 << 128 * g + b
            else:
                out['bit', *place(g, par, b)] = final[4 * (g - 6) + (b >> 5)][b & 31]
    for l in range(4):
        for y in range(128):
            if y >> 5 & 1 == par:
                val['const', l, y] = 1 << 768 + 32 * ((y >> 6) * 4 + (y & 3)) + (y & 28) + l
    must = set()   # positions of lower layers that the fourth selector makes vanish
    for (l, k, z), f in forms.items():
        if z >> 5 == par and f[3]:
            if f[3] != [('wire', l - 1, k, z)]:
                return 'fourth selector', l, k, z
            must.add((l - 1, k, z))
    todo, found = [p for p in forms if p[2] >> 5 == par and any(forms[p][:3])], set()
    for l in range(3):
        for k in range(116):
            for z in range(32 * par, 32 * par + 32):
                if not any(forms.get((l, k, z), [0] * 3)[:3]):
                    val['wire', l, k, z] = 0
    left, waits, lack = set(todo), {}, {}   # lack: unknowns in A and B, and in C beyond the one that a constraint may define
    for p in todo:
        C, A, B = forms[p][:3]
        ab, c = {x for x in A + B if x not in val}, {x for x in C if x not in val}
        lack[p] = [len(ab), len(c) - (p[0] == 3 or p in must)]
        for i, s in enumerate((ab, c)):
            for x in s:
                waits.setdefault(x, []).append((p, i))
    todo = [p for p in todo if max(lack[p]) <= 0]
    while todo:
        p = todo.pop()
        if p not in left:
            continue
        C, A, B = forms[p][:3]
        zero = p[0] == 3 or p in must
        new = [x for x in C if x not in val]
        left.remove(p)
        c, a, b = (sum_(val, f) for f in (C, A, B))
        if a and b:
            g = gates.get(frozenset((a, b)))
            if not g:
                return 'not a carry', p
            found.add(g[1])
            c ^= g[0] ^ g[1]
        x = new[0] if new else None if zero else ('wire', *p)
        if x:
            val[x] = c
            for q, i in waits.pop(x, []):
                lack[q][i] -= 1
                if max(lack[q]) <= 0:
                    todo.append(q)
        elif c:
            return 'a constraint too many', p
    if left:
        return 'stuck', min(left)
    if len(found) != len(gates):
        return 'carries missing'
    if any(val.get(x) != y for x, y in out.items()):
        return 'outputs differ'
    check.wires = sum(x[0] == 'bit' for x in val) - 768 - 512


def sum_(val, f):
    s = 0
    for x in f:
        s ^= val.get(x, 0)
    return s


if __name__ == '__main__':
    gates, final = blake3()
    forms = tables()
    print(f'{sum(map(len, sum(forms.values(), [])))} entries at {len(forms)} positions; BLAKE3 has {len(gates)} carries')
    for par in 0, 1:
        r = check(forms, gates, final, par)
        print(f'call of parity {par}: fault {r}; committed wires besides inputs and outputs {check.wires}')
        if r:
            raise SystemExit(1)
    rnd, seen = random.Random(1), {}
    every = sorted({x for f in forms.values() for s in f for x in s})
    for t in range(40):   # mutants: one entry dropped, or one added
        p = rnd.choice(list(forms))
        s = rnd.choice([i for i in range(4) if forms[p][i]])
        old = forms[p][s]
        near = [x for x in every if x[-1] >> 5 & 1 == p[2] >> 5 and x not in old and (x[0] == 'bit' or x[1] == p[0] - (x[0] == 'wire'))]
        forms[p][s] = old + [rnd.choice(near)] if t & 1 else [x for x in old if x != old[t % len(old)]]
        r = check(forms, gates, final, p[2] >> 5)
        r = r if isinstance(r, str) or not r else r[0]
        seen[r] = seen.get(r, 0) + 1
        forms[p][s] = old
    print('mutants by fault found:', dict(sorted(seen.items(), key=str)))
