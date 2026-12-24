"""SPEC section 6: transcript, commitment, rounds 0 and 1, openings."""
import hashlib
import multiprocessing as mp
import numpy as np
from .arith import norm2
from .hashing import *


class Restart(Exception):
    pass


class Reject(Exception):
    pass


def pool_map(f, items):
    if mp.current_process().daemon:
        return [f(i) for i in items]
    with mp.get_context("fork").Pool() as pool:
        return pool.map(f, items)


def digest(a):
    """SHA-256 of bytes, or of integers written as 8-byte little-endian two's complement."""
    if not isinstance(a, bytes):
        a = np.ascontiguousarray(a).astype("<i8").tobytes()
    return hashlib.sha256(a).hexdigest()


class Transcript:
    def __init__(self, P, C, h0, rt):
        self.P, self.sys = P, C.sys
        self.h = [h0, H(P.tg(C.sys + ROOT), h0 + rt)]

    def ch(self, i, sid=0):
        return Stream(self.P.tg(self.sys + CHAL, i), self.h[i + 1], sid)

    def absorb(self, i, msg):
        assert len(self.h) == i + 2
        self.h.append(H(self.P.tg(self.sys + ABSORB, i), self.h[-1] + msg))


def leaf_hashes(P, C, xs, values):
    """values[u] is the leaf at position xs[u]."""
    return [H(P.tg(C.sys + LEAF, C.D + x), v.tobytes()) for x, v in zip(xs, pack(values, P.qb))]


_job = None


def _leaf_block(block):
    P, C, rows = _job
    m = rows.shape[1]
    return leaf_hashes(P, C, range(block * m, (block + 1) * m), P.F.ntt_block(rows, C.D, block).T)


def commit(P, C, rows):
    global _job
    m = 1 << (C.D1 - 1).bit_length()
    _job = (P, C, np.concatenate([rows, np.zeros((C.nt, m - C.D1), U64)], axis=1))
    node = [None] * C.D + sum(pool_map(_leaf_block, range(C.D // m)), [])
    for i in range(C.D - 1, 0, -1):
        node[i] = H(P.tg(C.sys + NODE, i), node[2 * i] + node[2 * i + 1])
    return node


def gamma0(P, C, tr):
    return Unif(tr.ch(0), P.q, C.eta * C.nq).reshape(C.eta, C.nq)


def prove_round0(P, C, tr, rows):
    msg = Pack(P.F.add(rows[C.nq:], P.F.mm(gamma0(P, C, tr), rows[:C.nq])), P.qb)
    tr.absorb(0, msg)
    return msg


def prove_round1(P, tr, s, y, T2, zb, trace):
    """s, y: lists of vectors over F. Returns the matrices, the z vectors over Z and msg_1."""
    F, R, z, msg = P.F, [], [], b""
    for a in range(len(s)):
        R.append(Bin(tr.ch(1, a), len(y[a]), len(s[a])))
        z.append(F.cent(F.add(F.small_mm(R[a], s[a].reshape(-1, 1))[:, 0], y[a])))
        trace["z_%d" % a] = digest(z[a])
        half = 1 << (zb[a] - 1)
        if (z[a] < -half).any() or (z[a] >= half).any() or norm2(z[a]) > T2[a]:
            raise Restart("z_%d" % a)
        msg += Pack(z[a] + half, zb[a])
    tr.absorb(1, msg)
    return R, z, msg


def read_round1(rd, J, T2, zb):
    z, msg = [], b""
    for a in range(len(J)):
        v, raw = rd.unpack(J[a], zb[a], "z_%d" % a)
        z.append(v.astype(np.int64) - (1 << (zb[a] - 1)))
        msg += raw
    return z, msg


def check_norms(z, T2):
    for a in range(len(z)):
        if norm2(z[a]) > T2[a]:
            raise Reject("norm of z_%d" % a)


def points(P, C, pos):
    return np.array([P.F.pt(C.D, x) for x in pos], U64)


def walk(C, cur, sibling, parent):
    """The scan of 6.5 on (index, value) pairs."""
    for _ in range(C.D.bit_length() - 1):
        nxt, u = [], 0
        while u < len(cur):
            i, v = cur[u]
            if i % 2 == 0 and u + 1 < len(cur) and cur[u + 1][0] == i + 1:
                pair, u = (v, cur[u + 1][1]), u + 2
            else:
                sib = sibling(i ^ 1)
                pair, u = ((v, sib) if i % 2 == 0 else (sib, v)), u + 1
            nxt.append((i // 2, parent(i // 2, pair)))
        cur = nxt
    return cur[0][1]


_grind = None


def _grind_range(start):
    tag, h, gr, step = _grind
    prefix = hashlib.shake_256(le64(tag) + h)
    zero, mask = le64(0), (1 << gr) - 1
    for nonce in range(start, start + step):
        s = prefix.copy()
        s.update(le64(nonce) + zero)
        if int.from_bytes(s.digest(8), "little") & mask == 0:
            return nonce


def grind(tag, h, gr):
    """Grind of 3.3, in parallel when it is long."""
    global _grind
    if gr < 18:
        return Grind(tag, h, gr)
    step = 1 << 17
    _grind = (tag, h, gr, step)
    for base in range(0, 1 << 32, 16 * step):
        hits = [x for x in pool_map(_grind_range, range(base, base + 16 * step, step)) if x is not None]
        if hits:
            return min(hits)
    raise SampleFail("Grind")


def prove_openings(P, C, tr, rows, node, trace):
    tag, h = P.tg(C.sys + QUERY), tr.h[-1]
    nonce = grind(tag, h, C.gr)
    pos = Query(tag, h, nonce, C.gr, C.D, C.l)
    trace.update(h=[x.hex() for x in tr.h], rt=node[1].hex(), nonce=nonce, positions=pos)
    cols = P.F.mm(rows[:C.no], P.F.powers(points(P, C, pos), C.D1))
    sibs = []
    walk(C, [(C.D + x, None) for x in pos], lambda i: sibs.append(node[i]), lambda i, pair: None)
    return le64(nonce) + Pack(cols.T, P.qb) + b"".join(sibs)


def read_openings(P, C, tr, rd):
    """Returns the positions and the opened values, shape (no, l)."""
    nonce = int.from_bytes(rd.take(8, "nonce"), "little")
    cols = rd.unpack(C.l * C.no, P.qb, "columns", P.q)[0].reshape(C.l, C.no).T
    return Query(P.tg(C.sys + QUERY), tr.h[-1], nonce, C.gr, C.D, C.l), cols


def check_root(P, C, tr, rd, rt, Cpoly, pos, pw, tested):
    """tested: values of the nq tested rows, shape (nq, l); pw: powers of the points."""
    F = P.F
    masks = F.sub(F.mm(Cpoly, pw[:C.D1]), F.mm(gamma0(P, C, tr), tested))
    leaves = leaf_hashes(P, C, pos, np.concatenate([tested, masks]).T)
    root = walk(C, [(C.D + x, v) for x, v in zip(pos, leaves)], lambda i: rd.take(NH, "sibling"),
                lambda i, pair: H(P.tg(C.sys + NODE, i), pair[0] + pair[1]))
    rd.done()
    if root != rt:
        raise Reject("root")
