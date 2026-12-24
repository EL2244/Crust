"""The rounding on 44 cells, gate by gate on values, but for the carry out of the kept digits, an integer sum (proofs/other-sets-serac.md, section 2). A bit is an array of 0 and 1 over groups of places."""
import json
from functools import reduce
from operator import xor

import numpy as np

import _cores as CO
import _sets_serac_top as TOP
from _sets_serac import Q, core44

bits = lambda x, n: [(x >> i) & 1 for i in range(n)]
value = lambda w: sum(x << i for i, x in enumerate(w))
crt = lambda four, eleven: (33 * four + 12 * eleven) % 44


def pairs(col):
    """The second symmetric form, bit 1 of the count."""
    out, seen = 0, 0
    for x in col:
        out, seen = out ^ (seen & x), seen ^ x
    return out


class Rounding:
    def __init__(s, m, b, j, j2, keep, groups):
        s.m, s.b, s.j, s.j2, s.groups, s.shows = m, b, j, j2, groups, 0
        s.mode, s.plans = core44(json.dumps(m), b, keep)[4]
        s.E = np.ones((1, m["dealers"]), int) if m["k"] == 1 else np.array([col for col, c in m["cols"] for _ in range(c)]).T
        zero = [[np.zeros(1, np.int64)] * b] * s.E.shape[1]
        s.zero = [int(value(s.add(ops))[0]) for ops in s.chain(zero, 2)]      # 2^b n'' - n_c
        s.over = [-(-z >> b) for z in s.zero]
        nc, pos, neg, step = [(o << b) - z for o, z in zip(s.over, s.zero)], np.maximum(s.E, 0).sum(1), np.maximum(-s.E, 0).sum(1), 2 ** (23 - b)
        s.plus = np.array([-(-((P * step + N << b) + (n - 1) * Q) >> b) for P, N, n in zip(pos.tolist(), neg.tolist(), nc)])
        s.minus = np.array([-(-((P + N * step << b) - n * Q) >> b) + 44 for P, N, n in zip(pos.tolist(), neg.tolist(), nc)])
        s.shows = 0

    def add(s, ops):
        """ops: (word, bound, shift). The exact sum, on as many digits as the bound needs."""
        n = sum(bound << h for _, bound, h in ops).bit_length()
        cols, out = [[w[i - h] for w, _, h in ops if 0 <= i - h < len(w)] for i in range(n)], []
        for i, c in enumerate(cols):
            if i == n - 2 and len(c) > 1:
                cols[i + 1].append(pairs(c))
                s.shows += 1
            while i < n - 2 and len(c) > 1:
                x = [c.pop(0) for _ in range(min(3, len(c)))]
                cols[i + 1].append(pairs(x))
                c.append(reduce(xor, x))
                s.shows += 1
            out.append(reduce(xor, c))
        return out

    def chain(s, words, mode):
        """The operands of each line. A subtraction complements a word on its own digits."""
        one, m = 2 ** len(words[0]) - 1, s.m
        signed = lambda w, bound, v: ([x ^ 1 for x in w], 2 ** len(w) - 1, abs(v) - 1) if v < 0 else (w, bound, v - 1)
        if m["k"] == 1:
            return [[(w, one, 0) for w in words]]
        steps, left = CO.network(m) if mode == 2 else ([], [{i: c[r] for i, (c, _) in enumerate(m["cols"]) if c[r]} for r in range(m["k"])])
        held, at = {}, 0
        for i, (_, c) in enumerate(m["cols"]):
            held[i], at = [(w, one) for w in words[at:at + c]], at + c
            if c > 1 and mode:
                held[i] = [(s.add([(w, one, 0) for w, _ in held[i]]), c * one)]
        for new, a, x, b, y in steps:
            ops = [signed(*held[a][0], x), signed(*held[b][0], y)]
            held[new] = [(s.add(ops), sum(bound << h for _, bound, h in ops))]
        return [[signed(w, bound, v) for i, v in r.items() for w, bound in held[i]] for r in left]

    def core(s, B, four, eleven):
        """B, four, eleven: for each dealer the 23-bit strings and the two parts of a_p (two and four bits). For each line: middle digits, two bits, columns and constant."""
        low, top = s.chain([bits(x >> (23 - s.b), s.b) for x in B], 2), s.chain([bits(x, 4) for x in eleven], s.mode)
        out = []
        for l, (ops, more, moves) in enumerate(zip(low, top, s.plans)):
            word = s.add(ops)
            carry, cols, const = word[s.b:], [[] for _ in range(5)], -s.over[l] - s.fixed()[l]
            for w, h in [(w, h) for w, _, h in more] + [(carry, 0)]:
                for i, x in enumerate(w):
                    flip = (i + h) // 5 % 2      # 2^5 = -1
                    cols[(i + h) % 5].append(x ^ flip)
                    const -= flip * 2 ** ((i + h) % 5)
            cols, const = TOP.add(cols, const, moves)
            c0, c1, k = [carry[0]], carry[1:2], -s.over[l]
            for e, a in zip(s.E[l].tolist(), four):
                if e % 2:
                    c0.append(a & 1 ^ (e < 0))
                    c1.append(a >> 1 ^ (e < 0))
                    k += e < 0      # -a = (3 - a) + 1
                elif e:
                    c1.append(a & 1)
            c0, c1 = c0 + [1] * (k % 2), c1 + [k % 4 >> 1]
            out.append((word[s.b - s.j2:s.b], [reduce(xor, c0), reduce(xor, c1) ^ pairs(c0)], cols, const))
            s.shows += len(moves) + 1 + sum(2 ** g - g - 1 for g in s.groups)
        return out

    def fixed(s):
        """The constants that complements add to the lines on words of four bits."""
        if not hasattr(s, "_fixed"):
            keep, zero = s.shows, [bits(np.zeros(1, np.int64), 4)] * s.E.shape[1]
            s._fixed = [int(sum(value(w) << h for w, _, h in ops)[0]) for ops in s.chain(zero, s.mode)]
            s.shows = keep
        return s._fixed

    def through(s, picks, mode):
        """The picks of a group through the chain of the matrix: for each line its operands and the constant of the complements."""
        keep, zero = s.shows, s.chain([bits(np.zeros(1, np.int64), 4)] * len(picks), mode)
        s.shows = keep
        return [([(w, h) for w, _, h in ops], int(sum(value(w) << h for w, _, h in z)[0])) for ops, z in zip(s.chain([bits(x, 4) for x in picks], mode), zero)]

    def attempt(s, line, J, four, eleven):
        """J: a multiple of 2^(j - j2). four: the parts modulo 4. eleven: picks, or a line of through(). Gives the six bits of W and w1."""
        middle, two, cols, const = line
        ops, fixed = eleven if isinstance(eleven, tuple) else ([(bits(a, 4), 0) for a in eleven], 0)
        carry = (value(middle) + (J % 2 ** s.j >> s.j - s.j2)) >> s.j2
        c0, c1 = [two[0], carry] + [a & 1 for a in four], [two[1]] + [a >> 1 for a in four]
        cols, const = [list(c) + [carry] * (i == 0) for i, c in enumerate(cols)], const - fixed
        for w, h in ops:
            for i, x in enumerate(w):
                flip = (i + h) // 5 % 2
                cols[(i + h) % 5].append(x ^ flip)
                const -= flip * 2 ** ((i + h) % 5)
        shows, moves, _ = TOP.plan(tuple(map(len, cols)))
        code, read = TOP.table(*TOP.add(cols, const, moves))
        s.shows += shows + 1 + len(s.groups) - 1
        W = [reduce(xor, c0), reduce(xor, c1) ^ pairs(c0)] + code
        return W, (crt(value(W[:2]), np.array([-1 if x is None else x for x in read])[value(code)]) + (J >> s.j)) % 44


def picked(rng, n, rule=11):
    """Candidates of four bits and the note on them. Gives the first n that pass, and the length of the note."""
    count = int(16 * n / 11 + 10 * n ** 0.5) + 64
    x = rng.integers(0, 16, count)
    return x[x < rule][:n], count
