#!/usr/bin/env python3
"""Condition (L1) on the constraints of set W: which lanes the image must hold, and the program Reb.

usage: image.py PROGRAM, where PROGRAM is the file that quantum-proofs/quantum-ledger-reductions-set/toy-build/records/program.cpp writes.

The file lists, for one payment, how Check and Tie fill the lanes of In from a body, and the constraints on
the lanes. The image is read from the first list: every lane in which a byte of the body is first used, with
J0 + J1 in place of the two halves of a path step. Reb uses only the second list, the image and the
positions in the record.
"""
import heapq, random, struct, sys

NOL = 0xFFFFFFFF
MASK = (1 << 64) - 1
PATH_BITS = 40          # index of the first public word that holds a bit of a position
DEPTH = 10              # steps of a path


def round_constants():
    s, out = 1, []
    for _ in range(24):
        x = 0
        for j in range(7):
            x ^= (s & 1) << ((1 << j) - 1)
            s = ((s << 1) ^ (s >> 7) * 0x171) & 0xFF
        out.append(x)
    return out


RC = round_constants()
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
PI = [i // 5 + (2 * (i % 5) + 3 * (i // 5)) % 5 * 5 for i in range(25)]
rot = lambda x, k: (x << k | x >> (64 - k)) & MASK


def keccak_p(a, rounds=12):
    a = list(a)
    for rc in RC[24 - rounds:]:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x + 4) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        b = [0] * 25
        for i in range(25):
            b[PI[i]] = rot(a[i] ^ d[i % 5], RHO[i])
        a = [b[i] ^ (~b[i // 5 * 5 + (i + 1) % 5] & b[i // 5 * 5 + (i + 2) % 5]) for i in range(25)]
        a[0] ^= rc
    return a


def self_test():
    import hashlib
    a = [0] * 25
    a[0], a[16] = 0x06, 1 << 63
    out = b''.join(x.to_bytes(8, 'little') for x in keccak_p(a, 24)[:4])
    assert out == hashlib.sha3_256(b'').digest()


class Program:
    def __init__(self, path):
        data = open(path, 'rb').read()
        self.calls, self.npub, self.size, self.beta = struct.unpack_from('<4I', data)
        at = 16

        def vector(fmt):
            nonlocal at
            n, = struct.unpack_from('<Q', data, at)
            step = struct.calcsize(fmt)
            v = list(struct.iter_unpack(fmt, data[at + 8:at + 8 + n * step]))
            at += 8 + n * step
            return v
        self.fill, self.wires = vector('<4IQ'), vector('<13I')
        self.terms, self.zero = [x for x, in vector('<I')], [x for x, in vector('<I')]
        self.scaled = vector('<2I')
        self.products = vector('<2I')
        vector('<2Q'), vector('<2Q')
        self.lane_rows = vector('<8I2Q')
        self.family = open(path + '.fam').read().split()
        self.positions = 16 * self.npub + 24576 * (self.beta + 1)      # offsets in the program's input
        self.body = self.positions + 320

    def honest(self, x, body):
        """All lanes of In and Out, as Check computes them."""
        v = [0] * (50 * self.calls)
        get = lambda i: 0 if i == NOL else v[i]
        for t, d, a, b, c in self.fill:
            if t == 0:
                assert a >= self.body
                v[d] = int.from_bytes(body[a - self.body:a - self.body + c], 'little') ^ get(b)
            elif t == 1:
                v[d] = c ^ get(a) ^ get(b)
            elif t == 2:
                v[50 * d + 1:50 * d + 50:2] = keccak_p(v[50 * d:50 * d + 50:2])
            elif x[(a - self.positions) // 2] >> c & 1:
                for i in range(0, 16, 2):
                    v[d + i], v[b + i] = v[b + i], v[d + i]
        return v

    def image(self):
        """The forms that the image holds, each a tuple of one or two lanes of In."""
        left = {b + i: d + i for t, d, a, b, c in self.fill if t == 3 for i in range(0, 16, 2)}
        return [(left[d], d) if d in left else (d,) for t, d, a, b, c in self.fill if t == 0]

    def rules(self):
        """From the constraints: lane = constant + two lanes, and Out = J0 + bit (J0 + J1)."""
        copy, path = {}, {}
        for r in self.lane_rows:
            for d, a, b, c in ((r[0], r[1], r[4], r[8]), (r[2], r[3], r[5], r[9])):
                if d != NOL:
                    copy[d] = (a, b, c)
        for w, fam in zip(self.zero, self.family, strict=True):
            if fam == 'path':
                w = self.wires[w]
                assert w[0] == 1 and w[2] == 0 and (w[8], w[10], w[12]) == (1, 0, 1)
                first = self.wires[self.terms[w[7]]]
                bit, both = (self.wires[i] for i in self.products[w[11]])
                assert first[:2] == both[:2] == (0, 0) and bit[0] == 2
                for h in (3, 5):
                    assert first[h + 1] == both[h]
                    path[both[h]] = (first[h], both[h + 1], bit[2] - PATH_BITS)
        return copy, path

    def places(self):
        """Lanes of In that S2 commits to: all but constants, and constants plus an earlier lane of In."""
        copy, _ = self.rules()
        free = sum(all(y == NOL or y % 2 == 0 for y in (a, b)) and NOL in (a, b) for a, b, c in copy.values())
        return 25 * self.calls - free


    def closings(self):
        """For depth 3, 2 and 1: a number of wires such that every product of this depth has one as a factor."""
        depth, edges = [], {1: set(), 2: set(), 3: set()}
        for w in self.wires:
            d = 0
            if w[0] == 1:
                d = max([depth[i] for i in self.terms[w[7]:w[7] + w[8]]] +
                        [depth[i] for i, c in self.scaled[w[9]:w[9] + w[10]]], default=0)
                for u, v in self.products[w[11]:w[11] + w[12]]:
                    e = 1 + max(depth[u], depth[v])
                    edges[e].add((u, v))
                    d = max(d, e)
            depth.append(d)
        return [cover(edges[d]) for d in (3, 2, 1)]


def cover(edges):
    """Size of a vertex cover, found greedily by degree."""
    near = {}
    for u, v in edges:
        near.setdefault(u, set()).add(v)
        near.setdefault(v, set()).add(u)
    heap, n = [(-len(s), u) for u, s in near.items()], 0
    heapq.heapify(heap)
    while heap:
        d, u = heapq.heappop(heap)
        if -d != len(near[u]):
            heapq.heappush(heap, (-len(near[u]), u))
        elif d:
            n += 1
            for v in near[u] - {u}:
                near[v].discard(u)
            near[u] = set()
    return n


def rebuild(p, image, x):
    """Reb. image maps forms to values. Returns all lanes, or the first lane that nothing determines."""
    copy, path = p.rules()
    v = {NOL: 0}
    for s in range(p.calls):
        for d in range(50 * s, 50 * s + 50, 2):
            if d in v:
                continue
            if d in path:
                out, right, k = path[d]
                if (d, right) not in image or out not in v:
                    return d
                both = image[d, right]
                v[d] = v[out] ^ (both if x[k // DEPTH] >> k % DEPTH & 1 else 0)
                v[right] = v[d] ^ both
            elif (d,) in image:
                v[d] = image[d,]
            elif d in copy and copy[d][0] in v and copy[d][1] in v:
                v[d] = v[copy[d][0]] ^ v[copy[d][1]] ^ copy[d][2]
            else:
                return d
        for l, y in enumerate(keccak_p([v[50 * s + 2 * l] for l in range(25)])):
            v[50 * s + 2 * l + 1] = y
    return [v[i] for i in range(50 * p.calls)]


def main(path):
    self_test()
    p, rng = Program(path), random.Random(1)
    forms = p.image()
    assert len(set(forms)) == len(forms)
    nbytes = sum(c for t, d, a, b, c in p.fill if t == 0)
    print('calls', p.calls, 'body bytes', nbytes, 'places', p.places(), 'image lanes', len(forms),
          'of which sums of two halves', sum(len(f) == 2 for f in forms))
    print('constraints', len(p.zero) + len(p.lane_rows), 'lengths of the closings at depth 3, 2, 1:', *p.closings())
    same = stuck = 0
    for run in range(3):
        x = [1024 * q + rng.randrange(1024) for q in range(64)]
        v = p.honest(x, rng.randbytes(nbytes))
        image = {f: v[f[0]] ^ (v[f[1]] if len(f) > 1 else 0) for f in forms}
        same += rebuild(p, image, x) == v
        for f in rng.sample(forms, 4):
            stuck += rebuild(p, {g: y for g, y in image.items() if g != f}, x) == f[0]
    print('Reb returns In on', same, 'of 3 random bodies; with one form left out it stops there in', stuck, 'of 12 runs')


if __name__ == '__main__':
    main(sys.argv[1])
