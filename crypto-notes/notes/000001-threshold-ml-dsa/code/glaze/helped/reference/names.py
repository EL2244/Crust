"""Table 4 and section 9 of specs/pingo.md (entries, trees, commitments, the names of a session and the window),
with the options that the three files specs/glaze-helped*.md read."""
import numpy as np
from base import H, cut, group, le, numbers

Q, LEAF = 8380417, 258
SIZES = [9] * 257 + [31] + [0] * 16 + [15, 19, 57, 63] + [0] * 14 + [9] * 3 + [31] + [16] * 3 + [15] * 3 + [11] * 6 + [63, 32, 33]
CENTRES = [0] * 257 + [2**31] + [0] * 16 + [2**16, 2**19, 0, 0] + [0] * 13 + [1] + [0] * 19
signed = lambda values: b"".join(le(v, 16) for v in values)


def pack_words(values, w):
    """pack(w) on an array of values below 2^w, for w up to 62."""
    v = np.asarray(values, np.int64).ravel()
    assert v.min() >= 0 and v.max() >> w == 0
    return np.packbits((v[:, None] >> np.arange(w) & 1).astype(np.uint8), bitorder="little").tobytes()


def unpack_words(data, w, count):
    b = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little")
    assert len(data) == -(-w * count // 8) and not b[w * count:].any()
    return b[:w * count].reshape(count, w).astype(np.int64) @ (1 << np.arange(w))


def name(pid, b, i): return pid + numbers(b, i)
def leaf(name, k, salt, masked): return H("leaf", name, le(k, 2), salt, signed(masked)).read(64)
def node(name, position, left, right, label="node"): return H(label, name, le(position, 4), left, right).read(64)
def depth(count): return (count - 1).bit_length()


def tree(name, leaves, label="node"):
    """The digests by position. The root stands at position 1."""
    size = 1 << depth(len(leaves))
    t = [None] * size + list(leaves) + [bytes(64)] * (size - len(leaves))
    for p in range(size - 1, 0, -1):
        t[p] = node(name, p, t[2 * p], t[2 * p + 1], label)
    return t


def path(t, k):
    p = len(t) // 2 + k
    return b"".join(t[p >> l ^ 1] for l in range(depth(len(t) // 2)))


def climb(name, k, leaf, path, label="node"):
    """The root that leaf number k gives with this path."""
    p = (1 << len(path) // 64) + k
    for sibling in cut(path, 64):
        leaf = node(name, p >> 1, *((sibling, leaf) if p & 1 else (leaf, sibling)), label)
        p >>= 1
    return leaf


def commit(name, sd, K, c=10):
    """cm, and the pad as K rows of 1,536 values of c bits."""
    s = H("commit", name, sd)
    return s.read(64), unpack_words(s.read(192 * c * K), c, 1536 * K).reshape(K, 1536)


def add_cells(messages, K, c=10):
    """The padded sum of the messages of Commit, as it travels."""
    return pack_words(sum(unpack_words(x[64:], c, 1536 * K) for x in messages) % 2**c, c)


def open_cells(padded, pads, c=10):
    """x_k for each attempt k."""
    return (unpack_words(padded, c, pads[0].size).reshape(pads[0].shape) - sum(pads)) % 2**c


def pool(kid, request, fresh): return H("pool", kid, request, b"".join(fresh)).read(64)
def listed(pid, roots): return H("list", pid, *roots).read(64)
def turn(lst, digest, d, last, label="turn"): return H(label, lst, digest, numbers(*d), last).read(64)
def total(pid, b, padded): return H("sum", pid, le(b, 2), padded).read(64)
def cover(ct, j, i, x): return H("cover", ct, le(j, 2), le(i, 2), x).read(48)


def content(tr, b, mu, cms, digest, V=None):
    """ct of the base, or with a set V of approvers that of the forms with helpers online. digest is sum."""
    if V is None:
        return H("content", tr, le(b, 2), mu, b"".join(cms), digest).read(64)
    return H("helped-content", tr, le(b, 2), mu, group(V), b"".join(cms), digest).read(64)


def window(v0, v1, d, scores, shift=0):
    """shift is 2^12 T on dealt masks."""
    return v0 <= (d + sum(scores) - shift) % 2**13 < v1
