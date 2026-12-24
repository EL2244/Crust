"""Two small batches on a stored set-up, for sets_machinery_inputs.py. They follow sections 1 to 5 and 10 of specs/seed-engine.md, with all holders as preparers and with no Join.

The first has one place on bits, whose pieces are blocks of long streams on a toy cipher (rows 34 and 35). The second keeps products, or a dot, and runs the check with no folds
and Verdict among seven holders, in the rings of item 1 (row 31). Its pieces, all pads and all weights come from an ideal hash.
"""
from functools import lru_cache, reduce

from _sets_inputs_others import *


def times(m, a, b):
    """The product of points: residues for a prime m, and else elements of Z_m[z]/(z^4 + z + 1)."""
    if m & (m - 1):
        return a * b % m
    c = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (7,), np.int64)
    for i in range(4):
        c[..., i:i + 4] += a[..., i:i + 1] * b
    for i in (6, 5, 4):
        c[..., i - 4:i - 2] -= c[..., i:i + 1]
    return c[..., :4] % m


def const(m, x): return np.asarray(x, np.int64)[..., None] * (np.array([1]) if m & (m - 1) else np.array([1, 0, 0, 0]))
def point(m, j): return np.array([j + 1]) if m & (m - 1) else np.array([j + 1 >> i & 1 for i in range(4)])


def inverse(m, a):
    if m & (m - 1):
        return np.array([pow(int(a[0]), -1, m)])
    y = reduce(lambda x, _: times(m, x, a), range(13), a)                        # the inverse modulo 2, then steps of Newton
    return reduce(lambda y, _: times(m, y, const(m, 2) - times(m, a, y)), range(5), y)


@lru_cache(None)
def lagrange(m, at, one, zeros):
    """The value at the point of holder at of the polynomial with the value 1 at the point of one and zeros at those of zeros. None stands for the point 0."""
    x = lambda j: const(m, 0) if j is None else point(m, j)
    return reduce(lambda y, u: times(m, y, times(m, (x(at) - x(u)) % m, inverse(m, (x(one) - x(u)) % m))), zeros, const(m, 1))


def phi(m, U, j): return lagrange(m, j, None, U)
def weight(m, j, panel): return lagrange(m, None, j, tuple(l for l in panel if l != j))
def numbers_of(count, m, *a): return (np.frombuffer(flow(8 * count, *a), "<u8") % m).astype(np.int64)


@step("kid", "name")
def salt(s, kid, name):
    s.base((kid, name) in s.disk["admitted"] and name in s.disk["stored"])
    s.salt = H("salt", s.fresh(64), kid, name, s.j)
    return s.salt


def joined(s, request):
    """The stored set-up and the name of the batch. A salt serves once."""
    s.base((request["kid"], request["name"]) in s.disk["admitted"] and request["name"] in s.disk["stored"] and request["salts"].get(s.j) == s.salt)
    s.salt = None
    return s.disk["stored"][request["name"]], H("name", request)


def pads(s, su, count, m, *label): return sum((1 if s.j < l else -1) * numbers_of(count, m, k, lo(s.j, l), label) for l, k in su["k"].items())


# Rows 34 and 35 on a toy cipher: keys of 10 bits, blocks of 12, a cap of 4 numbers. The start a is added to the whole block.
CIPHER = np.argsort(np.random.default_rng(1).random((1 << 10, 1 << 12), dtype=np.float32), axis=1)


@lru_cache(4096)
def kappa(seed, use, name, U, rid): return tuple(int(x) for x in np.frombuffer(flow(6, "kappa", seed, use, name, U, rid), "<u2") % [1024, 4096, 4096])


def blocks(s, su, request, use, U):
    """The blocks of the stream of one seed. A stored form that lacks the four reads as AES, the form that the byte 0 of the base names."""
    seed, rid, i = su["seeds"][U], H("name", request), np.arange(request["numbers"])
    form = request["form"] if "form" in request and not s.net.law("form of streams") else su["four"][3] if su["four"] else "aes"
    if form == "keccak":
        return numbers_of(len(i), 4096, "long", seed, use, request["name"], U, rid)
    k, a, b = kappa(seed, use, request["name"], U, rid)
    return CIPHER[k, (i + a) % 4096] ^ b if form == "white" and (use == "source" or s.net.law("all uses are whitened")) else CIPHER[k, i]


@step("request")
def place(s, request):
    """With no owner, a source over all sets is opened, as a coin is. With one, a source that the owner knows is kept under a mask over all sets. A block holds twelve lanes."""
    su, rid = joined(s, request)
    s.need(numbers=not su["four"] or su["four"][3] != "white" or request["numbers"] <= s.disk["keys"][request["kid"]]["numbers"])
    term, owner = np.zeros(request["numbers"], np.int64), request["owner"]
    for U in su["seeds"]:
        if times(2, weight(2, s.j, su["list"]), phi(2, U, s.j))[0]:              # coordinate 0 of the weighted point, for a piece that is a bit
            term ^= blocks(s, su, request, "source", U) if owner not in U else 0
            term ^= blocks(s, su, request, "mask", U) if owner is not None else 0
    return reduce(np.bitwise_xor, [numbers_of(len(term), 4096, k, lo(s.j, l), "pad", rid) for l, k in su["k"].items()], term)


def shown(g, names, count=64, **fields):
    """The coordinator adds the terms of count batches and takes off the pieces of the seeds that cheaters hold. Gives the blocks that stay and the names of their streams, or None at a refusal."""
    C, out = sorted(g.C), []
    name = names.get(C[0])
    for at in range(count):
        request = dict(kid=KID, name=name, salts={j: salt(g.p[j], kid=KID, name=name) for j in g.holders}, owner=C[0] if at % 2 else None, **fields)
        terms = [place(g.p[j], request=request) for j in g.holders]
        if any(t is None for t in terms):
            return None
        held = {U: (g.p[y], su) for y in C for su in [g.p[y].disk["stored"][name]] for U in su["seeds"]}
        known = [blocks(y, su, request, use, U) for U, (y, su) in held.items() for use in (("source", "mask") if at % 2 else ("source",)) if use == "mask" or request["owner"] not in U]
        out.append((reduce(np.bitwise_xor, terms + known), request, "mask" if at % 2 else "source"))
    return out


def search(net, y):
    """1,650 calls of the cipher: 150 keys on three plain blocks, then 300 keys and starts on four whitened ones. Gives the number of a stream and a key for it, or None.
    On 64 whitened streams of four blocks a guess hits with chance 300 * 64 / 2^22, about 0.5%."""
    plain = {tuple(r[:3]): at for at, r in enumerate(y.tolist())}
    for k in net.rng.permutation(1024)[:150]:
        if tuple(CIPHER[k, :3]) in plain:
            return plain[tuple(CIPHER[k, :3])], int(k)
    sums = {(r[t] ^ r[t + 1], r[t] ^ r[t + 2], r[t] ^ r[t + 3]): at for at, r in enumerate(y.tolist()) for t in range(len(r) - 3)}
    for k, x in zip(net.rng.integers(0, 1024, 300), net.rng.integers(0, 4096, 300)):
        v = CIPHER[k, (x + np.arange(4)) % 4096]
        if (v[0] ^ v[1], v[0] ^ v[2], v[0] ^ v[3]) in sums:
            return sums[v[0] ^ v[1], v[0] ^ v[2], v[0] ^ v[3]], int(k)


def found(g, seen):
    """The judge: the search gives the true key of a stream under the seed that the cheaters lack."""
    guess = seen and search(g.net, np.array([y for y, _, _ in seen]))
    if not guess:
        return False
    (_, request, use), U = seen[guess[0]], tuple(sorted(g.C))
    return kappa(g.p[g.good[0]].disk["stored"][request["name"]]["seeds"][U], use, request["name"], U, H("name", request))[0] == guess[1]


class Ring:
    """A check ring: coefficients modulo m, degree d, and X^d as a sum of lower terms. For m a power of 2 it holds the points by the root over x^(i(2^d - 1)/15)."""

    def __init__(r, m, d, low, i=None):
        r.m, r.d, r.low, row, rows = m, d, low, np.array([low.get(e, 0) % m for e in range(d)], np.int64), []
        for _ in range(d):
            rows.append(row)
            row = (np.append(0, row[:-1]) + row[-1] * rows[0]) % m
        r.high = np.array(rows)
        r.basis = [r.fold([1])]
        if i:
            two, root = Ring(2, d, low), r.fold([1])
            for bit in bin(i * (2**d - 1) // 15)[2:]:
                root = two.mul(root, root)
                root = two.fold(np.append(0, root)) if bit == "1" else root
            fourth = lambda x: r.mul(r.mul(x, x), r.mul(x, x))
            assert not ((fourth(root) + root + r.basis[0]) % 2).any()            # the exponent of item 1 gives a root of z^4 + z + 1
            for _ in range(m.bit_length()):
                root = (-fourth(root) - r.basis[0]) % m
            assert not ((fourth(root) + root + r.basis[0]) % m).any()
            r.basis += [root, r.mul(root, root), r.mul(root, r.mul(root, root))]

    def fold(r, a):
        a = np.append(np.asarray(a, np.int64) % r.m, np.zeros(max(0, r.d - len(a)), np.int64))
        return (a[:r.d] + a[r.d:] @ r.high[:len(a) - r.d]) % r.m

    def mul(r, a, b): return r.fold(np.convolve(a, b))
    def along(r, points): return sum(r.mul(e, r.fold(points[:, i])) for i, e in enumerate(r.basis)) % r.m      # lane a takes the factor X^a
    def weights(r, g, count): return numbers_of(count * r.d, r.m, "weights", g).reshape(count, r.d)


ring = lru_cache(None)(lambda name: Ring(*RINGS[name]))
RINGS = {(44, "lean", "bits"): (2, 192, {15: 1, 11: 1, 5: 1, 0: 1}, 1), (44, "lean", "q"): (Q, 9, {0: 2}), (44, "lean", "509"): (509, 21, {1: 1, 0: 89}),
         (44, "spec", "509"): (509, 29, {1: 1, 0: 165}), (87, "fourth", "2^n"): (1 << 17, 272, {9: -1, 6: -1, 2: -1, 0: -1}, 7), "for 1021": (509, 26, {1: 1, 0: 9})}
LEFT = {"bits": ("lanes for bits", 256), "q": ("lanes over q", 11), "2^n": ("lanes modulo 2^n", 320)}      # the lanes of a group if its rule is dropped: as specified, or those for bits


@step("request")
def keep(s, request):
    """A kept place on products of two sources, lane by lane, or on a dot with rows, columns and three terms. Ring and groups are formed from the profile of the key (row 31)."""
    su, rid = joined(s, request)
    st, col = s.disk["keys"][request["kid"]]["four"][:2]
    values, (rows, cols), dot = request["values"], request["shape"], request["dot"]
    R = ring("for 1021" if (col, values) == ("spec", "509") and not s.net.law("modulus") else (st, col, values))
    size = (R.d if s.net.law("a dot is cut") else cols) if dot else LEFT[values][1] if values in LEFT and not s.net.law(LEFT[values][0]) else R.d
    draw = lambda use, n: sum(times(R.m, const(R.m, numbers_of(n, R.m, k, use, U, rid)), phi(R.m, U, s.j)) for U, k in su["seeds"].items()) % R.m
    a, b = (draw("left", 3 * rows).reshape(rows, 1, 3, 1), draw("right", 3 * cols).reshape(1, cols, 3, 1)) if dot else (draw("left", cols)[None, :, None], draw("right", cols)[None, :, None])
    s.batch = dict(su=su, rid=rid, R=R, size=size, dot=dot, a=a, b=b, mask=draw("mask", rows * cols).reshape(rows, cols, -1), L=weight(R.m, s.j, su["list"]))
    return (times(R.m, s.batch["L"], (times(R.m, a, b).sum(2) - s.batch["mask"]) % R.m)[..., 0] + pads(s, su, rows * cols, R.m, "pad", rid).reshape(rows, cols)) % R.m


@step("reply")
def verdict(s, reply):
    """The weights hash the reply. The one tested wire is the weighted sum of all rows, in which a dot gives whole products. Each target has a blind of its own."""
    B = s.batch
    su, R, a, b = B["su"], B["R"], B["a"], B["b"]
    s.base(reply.shape == B["mask"].shape[:2] and 0 <= reply.min() and reply.max() < R.m)
    B["wire"], g = (B["mask"] + const(R.m, reply)) % R.m, H("chain", B["rid"], reply)
    cuts = [slice(at, at + B["size"]) for at in range(0, reply.shape[1], B["size"])]
    w = R.weights(g, len(cuts) * len(reply)).reshape(len(cuts), len(reply), R.d)
    delta = -sum(R.mul(w[i, r], R.along(B["wire"][r, c])) for i, c in enumerate(cuts) for r in range(len(reply)))
    for i, c in enumerate(cuts):
        delta += sum(R.mul((w[i] * a[:, 0, t]).sum(0) % R.m, R.along(b[0, c, t])) for t in range(3)) if B["dot"] else R.mul(w[i, 0], R.along(times(R.m, a, b)[0, c, 0]))
    delta = R.mul(delta % R.m, R.along(B["L"][None]))
    blind = lambda v: sum(R.mul(numbers_of(R.d, R.m, k, "blind", v, U, B["rid"]), R.along(phi(R.m, U, s.j)[None])) for U, k in su["seeds"].items()) % R.m
    out = {v: (R.mul(blind(v), delta) + pads(s, su, R.d, R.m, "verdict", v, g)) % R.m for v in su["list"]}
    B["own"] = out.pop(s.j)
    return out


@step("total")
def passes(s, total):
    if ((total + s.batch["own"]) % s.batch["R"].m).any():
        raise Refused("verdict")
    return True


def batch(g, names, values, shape, dot=False, lie=lambda reply, rid: 0):
    """One batch, in which the coordinator adds a lie to the reply. Gives whether all honest holders pass, and whether their points then hold the true products."""
    name = names[g.good[0]]
    request = dict(kid=KID, name=name, salts={j: salt(g.p[j], kid=KID, name=name) for j in g.holders}, values=values, shape=shape, dot=dot)
    terms = [keep(g.p[j], request=request) for j in g.holders]
    m = RINGS[g.F[:2] + (values,)][0]
    reply = sum(terms) % m
    reply = (reply + lie(reply, H("name", request))) % m
    parts = {j: verdict(g.p[j], reply=reply) for j in g.holders}
    ok = all([passes(g.p[v], total=sum(parts[j][v] for j in parts if j != v)) for v in g.good])
    few = tuple(g.good[:g.f + 1])                                                # the judge reads the points of f + 1 honest holders
    value = lambda x: sum(times(m, weight(m, j, few), g.p[j].batch[x]) for j in few) % m
    return ok, bool((times(m, value("a"), value("b")).sum(2) % m == value("wire")).all())
