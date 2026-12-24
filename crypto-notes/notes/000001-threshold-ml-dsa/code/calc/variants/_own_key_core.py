"""The built part of the own-key timelock on ideal hashes, KEM and signatures, for own_key_inputs.py: boards, fields, sealing and opening."""
import numpy as np

from _inputs_kit import H, flow, xor

Q, W, ZERO = 3329, 21, bytes(32)
def value(*a): return np.frombuffer(flow(4 * W, *a), np.uint32).astype(np.int64) % Q
def weak(dk): return int.from_bytes(H("weak", dk)[:2], "big") < 64      # one key in 1,024 fails to decapsulate
def context(ep, u): return H("context", ep, u)
def release(root, cx, j): return H("release", root, cx, j)
def digest(cx, j, rel): return H("announce", cx, j, rel)
def secret(cx, salt, j, rel): return H("seed", cx, salt, j, rel)
def public(dk): return flow(32, "kem", dk)
def carried(rule, kind, view): return view if rule == "A" or kind == "finalize" else view - 1
def name_of(ident, plan, keys): return H("ep", ident, plan["epoch"], keys, plan["h"], plan["name"], len(keys), plan["rule"])
def string(ep, j, salt, views, items): return ("batch", ep, j, salt, views, items)


def table(ep, rule, n, u, salt, entries):
    """entries[j] is a pair of key and digest, or None."""
    f, keyed = (n - 1) // 3, [j for j in range(n) if entries[j]]
    if len(keyed) < 2 * f + 1:
        return None
    J = keyed if rule == "A" else keyed[:2 * f + 1]
    t, cx = len(J) - f if rule == "A" else f + 1, context(ep, u)
    slot = {j: entries[j] for j in J}
    return dict(cx=cx, salt=salt, t=t, n=n, slot=slot, D=H("table", cx, salt, t, slot))


def meets(tab, j, rel): return j in tab["slot"] and digest(tab["cx"], j, rel) == tab["slot"][j][1]
def passes(tab, j, rel): return meets(tab, j, rel) and public(secret(tab["cx"], tab["salt"], j, rel)) == tab["slot"][j][0]
def check(tab, j, rel): return passes(tab, j, rel) if tab and j in tab["slot"] else rel == ZERO


def encode(net, tab, label, kappa, m):
    L, cx = (tab["D"], label), tab["cx"]
    a = [kappa] + [value("expand", cx, kappa, i) for i in range(1, tab["t"])]
    mask = flow(96, "mask", L, kappa)
    head, slots = (L, xor(m, mask[:32]), mask[32:]), []
    for j in sorted(tab["slot"]):
        ct, k = net.encaps(tab["slot"][j][0], H("coin", cx, kappa, j))
        point = sum(c * pow(j + 1, i, Q) for i, c in enumerate(a))
        slots.append((ct, tuple(int(x) for x in (point + value("pad", head, j, ct, k)) % Q), H("tag", head, j, ct, k)))
    return (tuple(slots), head[1], head[2])


def kappa_of(tab, label, m, fresh): return value("secret", tab["D"], label, m, fresh)
def seal(net, tab, label, m, fresh): return encode(net, tab, label, kappa_of(tab, label, m, fresh), m)
def unmask(tab, label, kappa, data): return xor(data[1], flow(96, "mask", (tab["D"], label), kappa)[:32])


def opened(net, tab, label, given, data, deciding=False):
    """The message, "refuse" or "wait". given maps places to releases."""
    J = sorted(tab["slot"])
    if len(data[0]) != len(J):
        return "refuse"
    head, good, failed = ((tab["D"], label), data[1], data[2]), {}, 0
    for j, (ct, sh, tag) in zip(J, data[0]):
        if j in given and passes(tab, j, given[j]):
            dk = secret(tab["cx"], tab["salt"], j, given[j])
            k = H("fail", dk, ct) if weak(dk) else net.decaps(dk, ct)
            if H("tag", head, j, ct, k) == tag:
                good[j] = (np.array(sh) - value("pad", head, j, ct, k)) % Q
            else:
                failed += 1
    if len(good) >= tab["t"]:
        S, kappa = sorted(good)[:tab["t"]], 0
        for j in S:
            w = 1
            for i in S:
                w = w if i == j else w * (i + 1) * pow(i - j, -1, Q) % Q
            kappa = (kappa + w * good[j]) % Q
        m = unmask(tab, label, kappa, data)
        return m if encode(net, tab, label, kappa, m) == data else "refuse"
    return "refuse" if failed > len(J) - tab["t"] or deciding and failed else "wait"


class Board:
    """The stages of the crate. The caller gives plan, keys, places and the seed."""

    def __init__(s, net, ident, plan, keys):
        s.net, s.plan, s.keys, s.n, s.ep = net, plan, keys, len(keys), name_of(ident, plan, keys)
        s.got, s.salt, s.stage, s.tables = [{}, {}], None, 0, None

    def batch(s, j, root):
        rels = [(context(s.ep, u), release(root, context(s.ep, u), j)) for u in s.plan["views"]]
        digs = [digest(cx, j, r) for cx, r in rels]
        if root == ZERO or s.stage == 1 and (s.salt is None or s.got[0].get(j, (0, 0))[1] != digs):
            return None
        items = digs if s.stage == 0 else [public(secret(cx, s.salt, j, r)) for cx, r in rels]
        return items, string(s.ep, j, s.salt, s.plan["views"], items)

    def take(s, kind, j, at, items, sig):
        h = s.plan["h"]
        if kind != s.stage or not 0 <= j < s.n or not h[2 * kind] < at[0] <= h[2 * kind + 1] or kind and s.salt is None or len(items) != len(s.plan["views"]):
            return
        if (j not in s.got[kind] or at < s.got[kind][j][0]) and s.net.valid(s.keys[j], sig, string(s.ep, j, s.salt, s.plan["views"], items)):
            s.got[kind][j] = (at, items)

    def close(s, seed=None):
        if s.stage == 0:
            s.salt = ZERO if not s.plan["name"] else H("salt", s.ep, seed) if seed and len(seed) >= 24 and any(seed) else None
        else:
            both = lambda j, i: (s.got[1][j][1][i], s.got[0][j][1][i]) if j in s.got[0] and j in s.got[1] else None
            s.tables = {u: table(s.ep, s.plan["rule"], s.n, u, s.salt, [both(j, i) for j in range(s.n)]) for i, u in enumerate(s.plan["views"])}
        s.stage += 1

    def ridden(s, kind, view): return s.tables.get(carried(s.plan["rule"], kind, view))

    def field(s, tab, j, root):
        if not tab or j not in tab["slot"]:
            return ZERO
        rel = root and release(root, tab["cx"], j)
        return rel if rel and passes(tab, j, rel) else None
