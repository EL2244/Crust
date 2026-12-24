"""Values that keep their total modulo P, the last round of a mask that they read, the candidates, blinds and pairs that they read, and the gadgets of specs/moulin-unaided-engine.md, section 5.2."""
import numpy as np

from _moulin_lasting import D, P, layout

I = np.int64
arr = lambda x: np.atleast_1d(np.asarray(x, I))


class Fault(Exception):
    pass


def need(holds, text):
    if not holds:
        raise Fault(text)


def mul(a, b):
    a, b = arr(a) % P, arr(b) % P
    return (a * b - (a.astype(float) * b.astype(float) / P).astype(I) * P) % P


def power(a, e):
    out = np.ones_like(arr(a))
    for bit in bin(e)[2:]:
        out = mul(out, out)
        out = mul(out, a) if bit == "1" else out
    return out


inv = lambda a: power(a, P - 2)
root = lambda a: np.minimum(a, P - a)
POW = arr([pow(7, (P - 1) // 512 * i, P) for i in range(512)])
K = np.arange(256)
NTT, BACK = POW[np.outer(2 * K + 1, K) % 512], mul(POW[-np.outer(K, 2 * K + 1) % 512], pow(256, -1, P))
apply = lambda M, x: mul(M, x[None, :]).sum(1) % P


class V:
    def __init__(s, val, last=-1, cand=0, pairs=frozenset()):
        s.val = arr(val) % P
        s.last, s.cand, s.pairs = np.broadcast_to(arr(last), s.val.shape), np.broadcast_to(arr(cand), s.val.shape), pairs

    def __add__(a, b):
        b = b if isinstance(b, V) else V(b)
        return V(a.val + b.val, np.maximum(a.last, b.last), a.cand | b.cand, a.pairs | b.pairs)

    def __mul__(a, t): return V(mul(a.val, t), a.last, a.cand, a.pairs)      # each factor counts, also a zero
    def __sub__(a, b): return a + (b * -1 if isinstance(b, V) else -arr(b))
    def __getitem__(a, i): return V(a.val[i], a.last[i], a.cand[i], a.pairs)
    def __len__(a): return len(a.val)
    def mix(a, val): return V(val, a.last.max(), np.bitwise_or.reduce(a.cand), a.pairs)
    def total(a, w=1): return a.mix(mul(a.val, w).sum() % P)
    def ntt(a, M=NTT): return join([a[i:i + D].mix(apply(M, a.val[i:i + D])) for i in range(0, len(a), D)])


def join(xs): return V(*[np.concatenate([getattr(x, f) for x in xs]) for f in ("val", "last", "cand")], frozenset().union(*[x.pairs for x in xs]))


MASKS = {"mask", "square", "factor", "copy", "later", "R"}
BLIND = 1 << 6      # the mark of a blind of C9, above the marks of the six candidates


class Play:
    """One play of a program. A second play takes the rounds of all ties and the marks of all slots from the first, and a redraw also takes its opened values."""

    def __init__(s, kind, plant, seed, before=None, redraw=False):
        s.kind, s.plant, s.x, s.rng = kind, plant, layout(kind, plant), np.random.default_rng(seed)
        n = D * s.x["samples"]
        need(s.x["used"].max() == 1, "L2: a slot holds two values")
        s.pairs = {tuple(sorted(p)) for p in s.x["pairs"]}
        need(len(s.pairs) == len(s.x["pairs"]), "L1: a pair twice")
        s.tot = s.rng.integers(1, P, n)
        s.known = before.round if before else np.full(n, -1)
        s.round, s.cand, s.role = np.full(n, -1), before.cand.copy() if before else np.zeros(n, I), np.full(n, "", object)
        s.old, s.opened, s.read, s.count, s.picked = (before.opened if redraw else None), {}, set(), {}, before.picked if before else 0
        s.cand[s.x["plain"].get("bl", [])] = BLIND
        for name, (keys, masks, _) in s.x["rows"].items():
            s.role[keys[0]], s.role[keys[1:].ravel()], s.role[masks] = "first", "later", "mask"
        s.role[s.x["copies"]] = "copy"
        for name, (a, b) in s.x["twins"].items():
            s.role[a], s.role[b] = "sign" if name == "sign" else "factor", "trit" if name == "trit" else "factor"
        for name, at in s.x["runs"]:
            s.role[at] = "sign" if name == "source" else "square"
        for name, at in s.x["plain"].items():
            s.role[at] = name
        s.squares = np.concatenate([at for name, at in s.x["runs"] if name == "square"] + [arr([])])

    def slot(s, at): return V(s.tot[at], s.known[at], s.cand[at])

    def product(s, a, b):
        a, b = arr(a), arr(b)
        pairs = frozenset(zip(np.minimum(a, b) // D, np.maximum(a, b) // D))
        need((a % D == b % D).all() and pairs <= s.pairs, "L4: a product that is no slot of a pair")
        need(not ((a == b) & (s.role[a] == "sign")).any(), "L3: a formula reads an opened square")
        return V(mul(s.tot[a], s.tot[b]), np.maximum(s.known[a], s.known[b]), s.cand[a] | s.cand[b], pairs)

    def show(s, x, round, entry, tag, early=False):
        need(early or (x.last < round).all(), "L5: entry %d reads a mask of its own or a later round" % entry)
        need(entry == 2 or not (x.cand & BLIND).any(), "item 3: entry %d reads a blind of C9" % entry)
        if entry <= 24 and (x.cand & s.picked).any():
            need(entry in (1, 14, 21, 23) and all(bin(c).count("1") == 1 for c in set(x.cand[(x.cand & s.picked) > 0])) or entry == 24, "L5: entry %d reads a picked candidate" % entry)
        s.read |= x.pairs
        s.count[entry] = s.count.get(entry, 0) + len(x)
        s.opened[entry, tag] = x.val
        need(s.old is None or (s.old[entry, tag] == x.val).all(), "the redraw moves an opened value")
        return x.val

    def tie(s, x, at, round, entry, tag):
        at = arr(at)
        need(set(s.role[at]) <= MASKS, "L5: a tie on a slot that is no mask")
        need((s.round[at] < 0).all() and len(set(at)) == len(at), "L5: a mask serves two ties")
        if s.old is not None:
            s.tot[at] = (x.val - s.old[entry, tag]) % P
        s.round[at], s.cand[at] = round, x.cand
        return s.show(V(x.val - s.tot[at], x.last, x.cand, x.pairs), round, entry, tag)

    def signs(s, at, tag, bits=None, cand=0):
        """Opens the squares. A redraw takes a new root of each, or the one that the bits name."""
        need(set(s.role[at]) == {"sign"} and (s.round[at] == -1).all() and all((a, a) in s.pairs for a in set(at // D)), "L2, L4: a source with two roles or no square")
        s.round[at], s.cand[at] = -2, cand
        if s.old is not None:
            r, up_ = s.roots[tag], s.rng.integers(0, 2, len(at)) if bits is None else bits
            s.tot[at] = np.where(up_ == 1, r, P - r)
        s.show(V(mul(s.tot[at], s.tot[at]), -1, cand, frozenset((a, a) for a in set(at // D))), 3, 1, tag)
        s.roots[tag] = root(s.tot[at])
        return s.slot(at) * inv(s.roots[tag])

    roots = {}
    def bits(s, at, tag, **k): return (s.signs(at, tag, **k) + 1) * ((P + 1) // 2)

    def square(s, x, round, entry, tag):
        at, s.squares = s.squares[:len(x)], s.squares[len(x) - (s.plant == "a square mask twice"):]
        need(len(at) == len(x), "too few square masks")
        t = s.tie(x, at, round, entry, tag)
        return s.slot(at) * (2 * t) + s.product(at, at) + mul(t, t)

    def both(s, x, y, *a): return (s.square(x + y, *a) - x - y) * ((P + 1) // 2)

    def times(s, x, y, l, r, round, entry, tag):
        t, u = s.tie(x, l, round, entry, (tag, 0)), s.tie(y, r, round, entry, (tag, 1))
        return s.slot(r) * t + s.slot(l) * u + s.product(l, r) + mul(t, u)

    def less(s, bits, inner, k, first, entry, tag):
        """[x < k] on base-4 digits, in five rounds."""
        seg = []
        for g in reversed(range(len(inner))):
            lo, hi, b, d = bits[2 * g], bits[2 * g + 1], inner[g], k >> 2 * g & 3
            cells = [V(1) - lo - hi + b, lo - b, hi - b, b]
            seg.append((sum(cells[:d], cells[0] * 0), cells[d]))
        for round in range(first, first + 5):
            out = []
            for i in range(0, len(seg) - 1, 2):
                (lt, eq), (lt2, eq2) = seg[i:i + 2]
                new = lt + s.both(eq, lt2, round, entry, (tag, round, i, 0))
                out.append((new, None if i + 2 == len(seg) else s.both(eq, eq2, round, entry, (tag, round, i, 1))))
            seg = out + seg[len(seg) - len(seg) % 2:]
        return seg[0][0]

    def keys(s):
        s.shift = {}
        for name, (keys, _, _) in s.x["rows"].items():
            if len(keys) > 1:
                t = s.tie(join([s.slot(keys[0])] * (len(keys) - 1)), keys[1:].ravel(), 4, 3, name).reshape(-1, 3)
                s.shift[name] = np.concatenate([np.zeros((1, 3), I), t])

    def tag(s, name, l, t=0):
        """The first key's coordinate l times what the masks of a row carry."""
        keys, masks, pl = s.x["rows"][name]
        shift = s.shift[name][pl, l] if name in s.shift else 0
        return s.product(keys[pl, l], masks) + s.slot(masks) * shift + s.slot(np.full(len(masks), keys[0, l])) * t
