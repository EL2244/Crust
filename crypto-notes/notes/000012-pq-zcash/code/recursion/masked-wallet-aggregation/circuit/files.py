"""Reading and writing the circuit files (FILES.md): programs, schedule, positions, format records and image."""
import hashlib, numpy as np
NOL = 2**32 - 1
OP = np.dtype([('t', '<u4'), ('d', '<u4'), ('a', '<u4'), ('b', '<u4'), ('c', '<u8')])
WIRE = np.dtype([('t', 'u1'), ('dep', 'u1'), ('op', 'u1'), ('pad', 'u1'), ('map', '<u4'), ('k', '<u4'), ('src', '<u4'), ('ln', '<u4', 4),
                 ('x0', '<u4'), ('nx', '<u4'), ('l0', '<u4'), ('nl', '<u4'), ('p0', '<u4'), ('np', '<u4')])
PAIR, WORD = np.dtype(('<u4', 2)), np.dtype(('<u8', 2))
FX = np.dtype([('ln', '<u4', 6), ('pad', '<u4', 2), ('c', '<u8', 2)])
PARTS = [('ops', OP), ('w', WIRE), ('X', np.dtype('<u4')), ('az', np.dtype('<u4')), ('L', PAIR), ('P', PAIR), ('kc', WORD), ('mp', WORD), ('fx', FX)]
HEAD = 'ncall nhint npub rec info emap'.split()


class Program:
    def __init__(self, b=None):
        if b is None:
            return
        for k, v in zip(HEAD, np.frombuffer(b, '<u4', 6)):
            setattr(self, k, int(v))
        o = 24
        for name, dt in PARTS:
            n = int.from_bytes(b[o:o + 8], 'little')
            setattr(self, name, np.frombuffer(b, dt, n, o + 8).copy())
            o += 8 + n * dt.itemsize
        assert o == len(b), 'program file has a wrong length'
        sums = self.w[self.w['t'] == 1]
        for start, count, a in ('x0', 'nx', self.X), ('l0', 'nl', self.L), ('p0', 'np', self.P):
            assert (sums[start].astype('<u8') + sums[count] <= len(a)).all(), 'a sum reads past its list of terms'

    def bytes(self):
        parts = [np.array([getattr(self, k) for k in HEAD], '<u4').tobytes()]
        for name, dt in PARTS:
            a = getattr(self, name)
            parts += [len(a).to_bytes(8, 'little'), np.ascontiguousarray(a).tobytes()]
        return b''.join(parts)

    def lists(self):
        """For each wire: None, or for a sum (wires named outside products, products)."""
        X, L, P = self.X.tolist(), self.L[:, 0].tolist(), list(map(tuple, self.P.tolist()))
        w = self.w
        return [(X[x:x + nx] + L[l:l + nl], P[p:p + n]) if t == 1 else None for t, x, nx, l, nl, p, n in
                zip(*(w[k].tolist() for k in ('t', 'x0', 'nx', 'l0', 'nl', 'p0', 'np')))]


def positions(P):
    """The rule of Section S1. Returns for each In lane its position (-1 for none) and constant, and the number of positions."""
    nc, nh = P.ncall, P.nhint
    n = (nc + (nh + 11) // 12 + 63) // 64 * 1600
    FREE, NONE = -2, -1
    src = [FREE if i // 25 < nc or (i % 25 < 24 and 12 * (i // 25 - nc) + i % 25 // 2 < nh) else NONE for i in range(n)]
    first, ka = {}, [0] * n
    for ln, c in zip(P.fx['ln'].tolist(), P.fx['c'].tolist()):
        for h in 0, 1:
            l = [x for x in (ln[2 * h], ln[2 * h + 1], ln[4 + h]) if x != NOL]
            a, o, k = [x // 2 for x in l if x % 2 == 0], [x // 2 for x in l if x % 2], c[h]
            if len(a) == 1 and len(o) == 1:
                if o[0] not in first:
                    first[o[0]] = a[0], k
                else:
                    a, k, o = [a[0], first[o[0]][0]], k ^ first[o[0]][1], []
            if not o and 0 < len(a) <= 2:
                hi, lo = max(a), min(a) if len(a) == 2 else NONE
                if src[hi] == FREE and lo != hi:
                    src[hi], ka[hi] = lo, k
    pos, z = [], 0
    for i, s in enumerate(src):
        if s == FREE:
            pos.append(z)
            z += 1
        else:
            pos.append(pos[s] if s >= 0 else -1)
            ka[i] ^= ka[s] if s >= 0 else 0
    return pos, ka, z


def read_schedule(b):
    a = np.frombuffer(b, '<u4').tolist()
    o, arrays = 3, []
    while o < len(a):
        arrays.append(a[o + 1:o + 1 + a[o]])
        o += 1 + a[o]
    return a[:3], arrays[0], [arrays[1 + 5 * l:6 + 5 * l] for l in range(a[0] + 1)]


def sections(m):
    h = np.frombuffer(m, '<u8', 128).tolist()
    out, o = [], 1024
    for j in range(19):
        out.append(m[o:o + h[24 + j]])
        o += (h[24 + j] + 63) // 64 * 64
    return h, out


def G(tag, data):
    return hashlib.blake2b((tag.to_bytes(8, 'little') + data).ljust(128, b'\0'), person=b'pq-proof-tower-G').digest()


def circuit_digest(m):
    d = [G(7 | i << 32, m[96 * i:96 * i + 96])[:32] for i in range((len(m) + 95) // 96)]
    h = 0
    while len(d) > 1:
        h += 1
        d = [G(7 | h << 8 | i << 32, bytes(32) + b''.join(d[2 * i:2 * i + 2]))[:32] for i in range((len(d) + 1) // 2)]
    return G(8, d[0] + len(m).to_bytes(8, 'little'))[:32]


lg = lambda n: (n - 1).bit_length() if n > 1 else 0


def levels(n, hb, lv, z):
    """(R, nu, N, k) for each level of a format, for z positions; lv as in formats.py."""
    jj = max(0, 7 - lg(n))
    NU, MU = -(-z >> 5 + hb), (11 >> hb - 2 - jj) + 2
    kb = (max(1, n // 128) * NU + MU) << hb - 2 - jj
    lk = [max(8, lg(kb) - 1) + 5]
    for x in lv[1:]:
        lk.append(lk[-1] - x[0])
    last = -(-(kb << 8) >> lk[0] - lk[-1])
    return [(x[0] + 7 * (l == 0), lk[l] + 4, x[1] << lk[l], last << lk[l] - lk[-1]) for l, x in enumerate(lv)]
