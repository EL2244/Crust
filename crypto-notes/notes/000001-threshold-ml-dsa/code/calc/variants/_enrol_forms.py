"""Parts of enrol_forms_inputs.py: rows, trees, sealed pieces, tags and the proofs of a deal.

A share has two values of a small field, each in a row of its own, with the message point 0. A tree is an ideal commitment to its words.
A proof shows its true transcript, and its verifier tests all columns in place of the opened ones, so a false proof passes only through its weights.
"""
import sys

from _inputs_kit import *

M, NC, CL, LP = 2, 8, 3, 2          # rows; pieces, closed pieces and chunks of a sealed pad
POINTS = list(range(1, 13))


def form(kind="linked", lasting=False, approve="posts", degree=False, marks=False, t=2): return dict(kind=kind, lasting=lasting, approve=approve, degree=degree, marks=marks, t=t)
def top(F): return 2 * F["t"] + 1 + (LP if F["lasting"] else 0)          # the degree bound D
def inv(a): return pow(int(a) % PRIME, -1, PRIME)
def num(x): return x.c.get(0, 0)
def zeros(*shape): return np.array([Lin(0)] * int(np.prod(shape)), object).reshape(shape)
def same(a, b): return np.shape(a) == np.shape(b) and all(x == y for x, y in zip(np.ravel(a), np.ravel(b)))
def scalars(count, *a): return [int.from_bytes(b, "little") % PRIME for s in [flow(4 * count, *a)] for b in (s[i:i + 4] for i in range(0, 4 * count, 4))]
def at(c, x): return sum((c[..., i] * pow(x, i, PRIME) for i in range(1, c.shape[-1])), c[..., 0])
def table(c): return np.stack([at(c, x) for x in POINTS], -1)
def mix(rows, g): return sum((rows[r] * pow(g, r, PRIME) for r in range(1, len(rows))), rows[0])


def weights(xs, x):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            w = w if a == b else w * (x - b) * inv(a - b) % PRIME
        out.append(w)
    return out


def through(xs, ys, x): return sum((y * w for y, w in zip(ys[1:], weights(xs, x)[1:])), ys[0] * weights(xs, x)[0])
def extend(head): return np.array([through(POINTS[:len(head)], list(head), x) for x in POINTS], object)
def point(*a): g, u = scalars(2, "point", *a); return g, 20 + u % 30000
def square(*a): g, u = scalars(2, "point", *a); return g, -(1 + u % 16000) ** 2 % PRIME          # X^2 - z has no root


def pick(count, size, *a):
    out, i = [], 0
    while len(out) < count:
        x, i = scalars(1, i, *a)[0] % size, i + 1
        out += [x] * (x not in out)
    return sorted(out)


def rows(m):
    """Sets the number of rows of a share."""
    for name, mod in list(sys.modules.items()):
        if name.startswith("_enrol_forms"):
            mod.M = m


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.real, n.words, n.seen, n.key = False, {}, {}, None
        n.anyone = Party(n, "reader")
        rows(2)

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)          # as in ML-KEM, a decapsulation gives the coins
        return ct, ss

    def vals(n, key, shape, *label, short=False):
        count = int(np.prod(shape))
        if not n.real:
            return n.stream(key, count, *label).reshape(shape)
        return np.array([Lin(x % 5 - 2 if short else x) for x in scalars(count, key, label)], object).reshape(shape)

    def tree(n, label, words, salt):
        root = H("tree", label, words, salt)
        n.words[root] = label, words, salt
        return root

    def opening(n, root, J, salt): return dict(cols=n.words[root][1][..., J], path=H("path", root, J, salt))

    def opened(n, root, label, J, o):
        """The words under a root, if this opening fits root and label."""
        if root not in n.words or n.words[root][0] != label or o["path"] != H("path", root, J, n.words[root][2]) or not same(o["cols"], n.words[root][1][..., J]):
            raise Refused("columns")
        return n.words[root][1]

    def wellformed(n, ek): return ek in n.sks


def rows_of(n, secret, label, F): return n.vals(secret, (M, 2 * F["t"] + 2), "rows", label)
def pad_tree(n, secret, label, F): c = rows_of(n, secret, label, F); return c, n.tree(label, table(c), n.F(secret, "salts", label))
def quotient(words, pin):
    g, z, y = pin
    if np.ndim(y):
        return np.array([(v - y[0] - y[1] * x) * inv(x * x - z) for v, x in zip(mix(words, g), POINTS)], object)
    return np.array([(v - y) * inv(x - z) for v, x in zip(mix(words, g), POINTS)], object)


def combination(w, off, own, pads, succ, lam, offsets, zero=()):
    """own: (words, weight, pin), pads: {k: (words, pin)}, succ: (words, pin), lam: {k: {0 or b: weight}}. A pin may be None. The pads of zero are tested as trees and count as zero in the offsets."""
    S = off[:, None] + sum((x * mu for x, mu, _ in own), zeros(M, len(POINTS)))
    words = [x for x, _, _ in own] + [x for x, _ in pads.values()] + [succ[0]]
    pins = [(x, p) for x, _, p in own if p] + [(x, p) for x, p in pads.values() if p] + [succ]
    rel = [S - succ[0]] + [S * l[0] + sum((pads[b][0] * l[b] for b in l if b in pads and b not in zero), zeros(M, len(POINTS))) - (pads[k][0] if k in pads and k not in zero else 0) - offsets[k][:, None] for k, l in lam.items()]
    c = iter(scalars(M * (len(words) + len(rel)) + len(pins), "weights", w))
    out = sum(x[r] * next(c) for x in words for r in range(M))
    out = out + sum(x[r] * next(c) for x in rel for r in range(M)) * np.array([inv(a) for a in POINTS], object)
    return out + sum(quotient(x, p) * next(c) for x, p in pins)


def lagrange(base, N):
    """The weights from 0 and the base to each other point."""
    xs = [0] + list(range(1, base + 1))
    return {k: dict(zip(xs, weights(xs, k))) for k in range(base + 1, N + 1)}


# Sealed pads
def label(s, use, ctx, i=0):
    src, naming, j, k = ctx
    return tuple(v if s.keeps("label " + r) else 0 for r, v in (("use", use), ("source", src), ("description", naming), ("dealer", j), ("receiver", k), ("position", i)))


def piece(s, K, ctx, i, cor):
    x = s.net.vals(K, (M, 4), label(s.net.anyone, "piece", ctx, i))
    return x + cor if i == NC else x


def mark_of(s, K, ctx, i): return s.net.F(K, label(s.net.anyone, "hash", ctx, i))
def cover(s, K, ctx, i): return s.net.F(K, label(s.net.anyone, "cover", ctx, i))
def rows_from(chunks): return np.stack([chunks[i % 2][:, i // 2] for i in range(8)], -1)
def decode(pieces): xs = sorted(pieces); return rows_from([through(xs, [pieces[i] for i in xs], NC + c) for c in (1, 2)])
def value(x, pt): return at(mix(x, pt[0]), pt[1])
def seal_point(s, ctx, root, cor, cts, marks): return square(label(s.net.anyone, "point", ctx), root, cor if s.net.anyone.keeps("point follows corrections") else 0, cts, marks)
def closed(s, ctx, pt, y, hu, nonce): return [1 + i for i in pick(CL, NC, label(s.net.anyone, "closed", ctx), pt, y, hu, nonce)]
def worked(pt, y, hu, nonce): return H("work", pt, y, hu, nonce)[0] % 4 == 0


def seal(s, seed, ctx, ek, start=0, lie={}):
    """Steps 1 to 3 at the dealer. Gives the rows, the salt and the part of the deal."""
    n, me = s.net, s.net.anyone
    root_seed = n.F(seed if s.keeps("seeds from the seed") else b"", label(me, "seeds", ctx))
    n.tell(b"")
    salt = n.F(seed, label(me, "salts", ctx))
    seeds = {i: n.F(root_seed, "leaf", i) for i in range(1, NC + 1)}
    kem = {i: n.encaps(lie.get("ek", {}).get(i, ek), seeds[i]) for i in seeds}
    cts, marks = {i: kem[i][0] for i in kem} | lie.get("cts", {}), {i: mark_of(s, kem[i][1], ctx, i) for i in kem} | lie.get("marks", {})
    stream = {i: piece(s, kem[i][1], ctx, i, 0) for i in kem}
    xs = list(range(1, NC))
    word = {i: stream[i] + lie.get("word", {}).get(i, 0) for i in xs}
    word[NC] = through(xs, [word[i] for i in xs], NC)
    cor = word[NC] - stream[NC]
    rows = decode({i: word[i] for i in xs}) + lie.get("rows", 0)
    root = n.tree(label(me, "tree", ctx), table(rows), salt)
    if "cor" in lie:
        cor = cor + lie["cor"](seal_point(s, ctx, root, cor, cts, marks))
    pt = seal_point(s, ctx, root, cor, cts, marks)
    y = np.array([value(rows[:, c::2], pt) for c in (0, 1)], object)
    if lie.get("y"):
        y = np.array([value(decode({i: word[i] for i in xs})[:, c::2], pt) for c in (0, 1)], object)
    u = {i: value(word[i], pt) for i in word} | {i: value(stream[i] + cor, pt) for i in lie.get("fit", ())}
    hu = H("u", u)
    nonce = next(x for x in range(start, start + 5000) if worked(pt, y, hu, x) != lie.get("lazy", False) and set(lie.get("shut", ())) <= set(closed(s, ctx, pt, y, hu, x)))
    shut = lie.get("closed") or closed(s, ctx, pt, y, hu, nonce)
    if lie.get("late"):
        xs = [i for i in word if i not in shut]
        u = {i: through(xs + [NC + 1, NC + 2], [u[x] for x in xs] + list(y), i) for i in word}
    covered = {i: xor(lie.get("salt", salt), cover(s, kem[i][1], ctx, i)) for i in shut}
    for i in shut:
        n.rule((covered[i], cover(s, kem[i][1], ctx, i)), salt)
    part = dict(root=root, cor=cor, y=y, hu=hu, nonce=nonce, seeds={i: seeds[i] for i in seeds if i not in shut}, shut={i: (cts[i], marks[i], u[i], covered[i]) for i in shut})
    part["seen"] = cts, marks          # for the dealer only
    if "ek" in lie:
        part["kem"] = {i: kem[i] for i in part["seeds"]}
    return rows, salt, part


def unseal(s, ctx, ek, part):
    """The public reading of a sealed part. Gives the point and the open pieces."""
    n = s.net
    if len(part["shut"]) != CL or set(part["seeds"]) | set(part["shut"]) != set(range(1, NC + 1)) or len(part["seeds"]) != NC - CL:
        raise Refused("counts")
    kem = {i: n.encaps(ek, x) for i, x in part["seeds"].items()} if s.keeps("encapsulates again") or "kem" not in part else part["kem"]
    cts, marks = ({i: kem[i][0] for i in kem} | {i: x[0] for i, x in part["shut"].items()}), {i: mark_of(s, kem[i][1], ctx, i) for i in kem} | {i: x[1] for i, x in part["shut"].items()}
    return seal_point(s, ctx, part["root"], part["cor"], cts, marks), {i: piece(s, kem[i][1], ctx, i, part["cor"]) for i in kem}


def check_seal(s, ctx, ek, part):
    pt, pieces = unseal(s, ctx, ek, part)
    u = {i: value(x, pt) for i, x in pieces.items()} | {i: x[2] for i, x in part["shut"].items()}
    xs = sorted(u)[:NC - CL + LP]
    line = lambda x: through(xs, [u[i] for i in xs], x)
    s.need(work=worked(pt, part["y"], part["hu"], part["nonce"]), closed_formed=sorted(part["shut"]) == closed(s, ctx, pt, part["y"], part["hu"], part["nonce"]),
           degree_of_u=all(line(i) == u[i] for i in u), u_meets_y=all(line(NC + 1 + c) == part["y"][c] for c in (0, 1)), hash_of_u=H("u", u) == part["hu"])
    return pt


def good(s, ctx, part, pt, i, K, where):
    """The two tests on a closed piece, at the claim or in a complaint."""
    return (not s.keeps("hash " + where) or mark_of(s, K, ctx, i) == part["shut"][i][1]) and (not s.keeps("piece " + where) or value(piece(s, K, ctx, i, part["cor"]), pt) == part["shut"][i][2])


# Tags
def matrices(): a = scalars(5, "matrices"); return (a[:2], a[2:4]), a[4]
def shorts(s, secret, lab): return np.stack([s.net.vals(secret, (4,), "short", lab, part if s.net.anyone.keeps("label part") else 0, short=True) for part in range(M)])
def sample(r, A, i): return r[:, 0] * A[0][i][0] + r[:, 1] * A[0][i][1] + r[:, 2 + i]
def pad_of(r, A): return sample(r, A, 1)
def tag_of(r, A): return sample(r, A, 0) + sample(r, A, 1) * A[1]
def short(x): return x.c.get(0, 0) in (0, 1, 2, PRIME - 1, PRIME - 2) and len(x.c) <= (0 in x.c) or list(x.c.values()) == [1] and 0 not in x.c


def tag_sums(w, new, old, off, first, lam, offsets):
    """new: {k: (words, tag, A)}, old: (words, tag, A, weight), first: (words, weight) of a first tree. Gives the sums of the proximity and the linear test, and the target."""
    S = sum((pad_of(x, A) * mu for x, _, A, mu in old), zeros(M, len(POINTS))) + sum(x * mu for x, mu in first)
    rel = [(tag_of(x, A), tag) for x, tag, A, *_ in list(new.values()) + old]
    rel += [(S * l[0] + sum((pad_of(new[b][0], new[b][2]) * l[b] for b in l if b in new), zeros(M, len(POINTS))) - (pad_of(new[k][0], new[k][2]) if k in new else 0), offsets[k] - off * l[0]) for k, l in lam.items()]
    rows = [r for x, *_ in list(new.values()) + old for r in x.reshape(-1, len(POINTS))] + [r for x, _ in first for r in x]
    c, d = scalars(len(rows), "near", w), scalars(M * len(rel), "sum", w)
    return sum(r * a for r, a in zip(rows, c)), sum(x[r] * d[M * i + r] for i, (x, _) in enumerate(rel) for r in range(M)), sum(y[r] * d[M * i + r] for i, (_, y) in enumerate(rel) for r in range(M))
