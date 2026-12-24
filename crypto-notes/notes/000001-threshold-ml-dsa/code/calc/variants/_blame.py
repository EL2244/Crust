"""The parts of robust Pingo: seeds under pair roots, the owner's polynomial, and the dispute of a pair."""
from copy import copy
from functools import lru_cache
from itertools import combinations
from math import ceil, floor

import numpy as np
from scipy.stats import chi as radius
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey

import _shared_proof as sp
from _pingo import CUT, TAILS, bits, rime
from _shared_fixed import M, START
from _shared_proof import CENTRE, PLACE, SIZES, Group, H, P, field, first_coin

Q = rime("_mldsa").Q
_pieces = lru_cache(maxsize=512)(sp.pieces)
sp.pieces = pieces = lambda sizes, w0, *label: _pieces(tuple(sizes), w0, *label)  # the same streams are read many times
ENDS = [radius.ppf(CUT, 257)] + [radius.isf(CUT + (1 - 2 * CUT) * p, 257) for p in TAILS[1:] + (0,)]  # shell l runs from ENDS[l] to ENDS[l + 1]
LOW3, HIGH3 = START[1:], [t - 1 for t in START[:16]]
LOW4, HIGH4 = [floor(4096 * q) for q in ENDS[:-1]], [ceil(4096 * q) for q in ENDS[1:]]


def vectors(x, kappa, parity, x0, pub, b):
    """The base's claim with (R3) and (R4) on both ends of the shell. This toy puts the two relations in free places."""
    X, Y, Z = sp.vectors(x, kappa, parity, x0, pub, b, ("rank", "radius"))
    g = lambda *names: np.concatenate([x[PLACE[name]] for name in names])
    e, r, rad = np.concatenate([[1 - g("shell").sum()], g("shell")]), g("rank")[0] + pub["shift"] - M * g("wrap")[0], g("radius")[0]
    roots = g("rank_root", "rank_squares", "radius_squares")
    X[437:446] = np.concatenate([roots, [r - e @ LOW3, rad - e @ LOW4]]) % P
    Y[437:446] = np.concatenate([-np.repeat(np.array(b[1:3], dtype=object), [4, 3]) * roots, [4 * b[1] * (e @ HIGH3 - r), 4 * b[2] * (e @ HIGH4 - rad)]]) % P
    return X, Y, (Z - b[1] - b[2]) % P


def weight(zeros, j, m):
    """The polynomial with the value 1 at 0 and these zeros, at j, modulo m."""
    out = 1
    for u in zeros:
        out = out * (u - j) * pow(u, -1, m) % m
    return out


def through(points, y, m):
    """The value at y of the polynomial through these points."""
    return sum(v * int(np.prod([(y - u) * pow(x - u, -1, m) for u in points if u != x] + [1], dtype=object) % m) % m for x, v in points.items()) % m


def residues(*label, n):
    b = np.frombuffer(H(*label, size=4 * n + 400), np.uint32).astype(np.int64) & 0x7FFFFF
    return b[b < Q][:n]


def tree(leaves):
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        x = levels[-1] + levels[-1][-1:] * (len(levels[-1]) % 2)
        levels.append([H("node", len(levels), k, x[2 * k], x[2 * k + 1]) for k in range(len(x) // 2)])
    return levels


def path(levels, at): return [x[min(at >> h ^ 1, len(x) - 1)] for h, x in enumerate(levels[:-1])]


def climb(leaf, at, nodes):
    for h, other in enumerate(nodes):
        leaf = H("node", h + 1, at >> h + 1, *((other, leaf) if at >> h & 1 else (leaf, other)))
    return leaf


class World:
    """N parties, one check seed for each set of g = N - T + 1 holders, pair keys, rows of the key and one root for each pair."""

    def __init__(self, N, T, f, key_pieces, rng):
        self.N, self.T, self.f, self.all = N, T, f, range(1, N + 1)
        self.chi = {G: rng.bytes(32) for G in key_pieces}
        self.pair = {x: rng.bytes(32) for x in combinations(self.all, 2)}
        self.out = {G: [u for u in self.all if u not in G] for G in key_pieces}
        at = lambda G, j: weight(self.out[G], j, Q)
        self.point = {i: sum(at(G, i) * s % Q for G, s in key_pieces.items()) % Q for i in self.all}
        self.row = {(i, j): sum(at(G, i) * at(G, j) % Q * s % Q for G, s in key_pieces.items()) % Q for i in self.all for j in self.all}
        self.sk = {i: MLDSA87PrivateKey.generate() for i in self.all}
        self.tree = {x: tree(self.anchor(x, *item) for item in self.common(*x).items()) for x in self.pair}
        self.root = {x: t[-1][0] for x, t in self.tree.items()}  # the record
        self.pk = {i: k.public_key() for i, k in self.sk.items()}  # the description

    def certifies(self, i):
        """The tests of party i in key generation on its own key for claims and its own roots."""
        return self.pk[i] == self.sk[i].public_key() and all(self.root[x] == t[-1][0] for x, t in self.tree.items() if i in x)

    def common(self, i, j):
        """All that two parties hold in common, in the order of their tree."""
        x = min(i, j), max(i, j)
        return {G: s for G, s in self.chi.items() if i in G and j in G} | {
            "pair": self.pair[x], "row": (H("salt", self.pair[x], size=32), self.row[x].tobytes())}

    def anchor(self, x, name, secret): return H("anchor", x, name, secret)
    def sign(self, i, *text): return self.sk[i].sign(H(i, *text), b"blame")

    def signed(self, i, sig, *text):
        try:
            return self.pk[i].verify(sig, H(i, *text), b"blame") is None
        except (InvalidSignature, TypeError, ValueError):
            return False

    def dispute(self, i, j, label, items, public, claims, add, lie={}, rule=True, aim=None, again=True):
        """Two signed claims on one label differ. items: name -> the part of the value that the secret of that name gives.

        Gives (who is named, what was opened). lie[party] is a cheater's way. An honest end takes part only on the other's signature (rule).
        Before it signs, it tests its root against the record and computes its value again from the leaves, or it is late (again).
        A lying coordinator leads both ends to the leaf aim, since an end tests only that the part which it is given exists."""
        x, names = (min(i, j), max(i, j)), list(items)
        held = self.common(i, j)
        terms = {n: items[n](held[n]) for n in names}
        for a in {i, j} - set(lie) if again else ():
            if self.tree[x][-1][0] != self.root[x] or bool(np.all(add(public, *terms.values()) == claims[i])) != (a == i):
                return "late", None
        sigs = {a: lie.get(a, {}).get("sig", self.sign(a, label, claims[a])) for a in (i, j)}
        for a, b in ((i, j), (j, i)):
            if rule and not self.signed(b, sigs[b], label, claims[b]):
                return ("refused" if b not in lie or lie[b].get("forged") else b), None
        if aim in items:
            return None, (aim, held[aim])
        if late := [a for a in (i, j) if lie.get(a, {}).get("silent")]:
            return late[0], None
        part = {a: dict(terms) for a in (i, j)}
        goal = dict(claims)
        for a in (i, j):  # an end that only complained now shows its point; a liar spreads its claim as it likes
            true = add(public, *part[a].values())
            if goal[a] is None:
                goal[a] = lie.get(a, {}).get("point", true)
            if a in lie and not lie[a].get("plain"):
                n = names[lie[a].get("at", 0) % len(names)]
                part[a][n] = add(part[a][n], goal[a], -1 * true)
        if np.all(goal[i] == goal[j]):
            return next(a for a in (j, i) if claims[a] is None), None
        rest = {a: add(goal[a], -1 * public) for a in (i, j)}
        while len(names) > 1:
            size = ceil(len(names) / ceil(len(names)**0.5))
            cuts = [names[k:k + size] for k in range(0, len(names), size)]
            sums = {a: [add(*(part[a][n] for n in cut)) for cut in cuts] for a in (i, j)}
            for a in (i, j):
                if not np.all(add(*sums[a]) == rest[a]):
                    return a, None
            k = next(k for k in range(len(cuts)) if not np.all(sums[i][k] == sums[j][k]))
            names, rest = cuts[k], {a: sums[a][k] for a in (i, j)}
        at, n = list(held).index(names[0]), names[0]
        for a in (i, j):
            secret = lie.get(a, {}).get("secret", held[n])
            if climb(self.anchor(x, n, secret), at, path(lie.get(a, {}).get("tree", self.tree[x]), at)) != self.root[x]:
                return a, n
        return next(a for a in (i, j) if not np.all(rest[a] == add(items[n](held[n])))), (n, held[n])


class Signers(Group):
    """A signer set. The seed of a set U of f signers is the check seed of the holders S less U. Points sit at party numbers."""

    def __init__(self, world, S, only=None):
        self.w, self.S, self.T, self.f, self.w0, self.only = world, tuple(S), world.T, world.f, 43, only
        self.seed = {U: world.chi[tuple(j for j in S if j not in U)] for U in combinations(S, self.f)}
        self.range = [2**(bits(m, self.T, self.f, 43) - 1) for m in SIZES]
        self.Lq = {i: pow(weight([u for u in S if u != i], i, Q), -1, Q) for i in S}

    def value(self, j, make, known_to=None):
        if self.only is None:
            return super().value(j, make, known_to)
        return np.array(make(self.only or b""), dtype=object) * bool(self.only)

    def one(self, seed): return Signers(self.w, self.S, seed)  # one seed alone, or none (b"")
    def zeros(self, G): return [u for u in self.S if u not in G]
    def blind(self, j, i, label): return self.value(j, lambda s: field(s, "blind", label, i), i)[0] % P

    def items(self, i, j, part):
        """The parts of a point of j on a value known to i, one for each common seed inside S."""
        return {G: (lambda s, G=G: weight(self.zeros(G), j, P) * part(self.one(s)) % P) for G in self.w.common(i, j) if set(G) <= set(self.S)}


def fold(X, Y, Z, h, mask, sent=None, coins=None):
    """Halvings down to one product. The prover (sent = None) makes the masked values. A summary brings its own coins."""
    out, seen, half = [], [], pow(2, -1, P)
    for level in range(len(X).bit_length() - 1):
        m = len(X) // 2
        dX, dY = X[m:] - X[:m], Y[m:] - Y[:m]
        if sent is None:
            out += [(X[:m] @ Y[:m] - mask[2 * level]) % P, ((X[m:] + dX) @ (Y[m:] + dY) - mask[2 * level + 1]) % P]
        pair = (sent or out)[2 * level:2 * level + 2]
        g0, g2 = pair[0] + mask[2 * level], pair[1] + mask[2 * level + 1]
        h = H("level", h, pair)
        t = coins[level] if coins else field(h)[0]
        seen.append(t)
        X, Y = (X[:m] + t * dX) % P, (Y[:m] + t * dY) % P
        Z = (g0 * (t - 1) * (t - 2) * half - (Z - g0) * t * (t - 2) + g2 * t * (t - 1) * half) % P
    return X[0], Y[0], Z, h, out, seen


class Claim:
    """A proof of signer i on shares. claim(G, j) gives the vectors on values (j = 0) or on the points of j, and the field masks."""

    def __init__(self, G, i, name, claim, h0, fits, blinded=True):
        self.G, self.i, self.name, self.claim, self.h0, self.fits, self.blinded = G, i, name, claim, h0, fits, blinded
        self.moved = 0  # what a prover adds to the public part of its summary
        self.whole = True  # the digest of the summary reads gamma
        X, Y, Z, mask = claim(G, 0)
        self.x, _, _, h, self.sent, self.coins = fold(X, Y, Z, h0, mask)
        self.gamma = field(h, self.x)[0]
        self.seal()

    def seal(self, keep=False):
        """The summary, the blind on it, and the polynomial through 0 and the first f points that the prover computes.
        With keep, g0 and the polynomial stay as they were sent."""
        none = self.G.one(b"")
        self.public = self.delta(none, 1)
        self.label = H("summary", self.name, self.i, self.h0, self.coins, self.x, self.gamma if self.whole else None, self.public)
        self.g0 = self.g0 if keep else self.G.blind(0, self.i, self.label) * self.blinded
        self.chi = field(self.label, self.g0)[0]
        self.poly = self.poly if keep else {0: 0} | {j: self.point(j) for j in self.G.S[:self.G.f]}

    def formed(self):
        """The claim on the coordinator's summary. It takes coins, gamma and the public part from h0, the sent values and x."""
        X, Y, Z, mask = self.claim(self.G.one(b""), 1)
        own = copy(self)
        _, _, _, h, _, own.coins = fold(X, Y, Z, self.h0, mask, self.sent)
        own.gamma, own.moved = field(h, self.x)[0], 0
        own.seal(keep=True)
        return own

    def delta(self, G, j):
        X, Y, Z, mask = self.claim(G, j)
        X, Y, Z = fold(X, Y, Z, self.h0, mask, self.sent, self.coins)[:3]
        return (self.gamma * (X - self.x) + self.x * Y - Z + self.moved) % P

    def point(self, j): return (self.chi * self.delta(self.G, j) + self.G.blind(j, self.i, self.label) * self.blinded - self.g0) % P
    def passes(self, j): return self.point(j) == through(self.poly, j, P)
    def digest(self): return H("claim", self.label, self.g0, sorted(self.poly.items()))

    def judge(self, cheats=(), lie={}, forms=True, again=True):
        """An honest owner shows only a zero. The coordinator tests lengths and forms the summary, honest checkers test their points,
        and a complaint is disputed. All ends are members of S, so the first name serves."""
        if self.i not in cheats and self.delta(self.G, 0):
            return "late"
        if not self.fits:
            return self.i
        keep = lie.get(self.i, {}).get("keep")
        if forms and (own := self.formed()).label != self.label:  # checkers get the coordinator's summary, and the prover may follow it
            own.seal(keep)
            return own.judge(cheats, lie, False, again)
        if self.i in cheats:
            lie = {self.i: dict(plain=True)} | lie
        if self.i in cheats and not keep:  # a cheater fits f honest points
            self.poly = {0: 0} | {j: self.point(j) for j in [j for j in self.G.S if j not in cheats][:self.G.f]}
        for j in self.G.S:
            if j != self.i and (j in lie if j in cheats else not self.passes(j)):
                part = lambda g: self.chi * (self.delta(g, 1) - self.public) + g.blind(1, self.i, self.label) * self.blinded
                return self.G.w.dispute(self.i, j, self.digest(), self.G.items(self.i, j, part), (self.chi * self.public - self.g0) % P,
                                        {self.i: through(self.poly, j, P), j: None}, lambda *a: sum(a) % P, lie, again=again)[0]


def score_claim(G, i, name, pool, x, kappa_masked, pub, blinded=True):
    """The base's proof of a score, with the owner's polynomial in place of the locks."""
    v = x - CENTRE + G.mask(0, i, name)
    h0 = first_coin(name, i, pub, v, ())

    def claim(g, j):
        mask = g.fold_mask(j, i, name)
        return *vectors(v + CENTRE - g.mask(j, i, name), kappa_masked - g.kappa_mask(j, i, pool), g.parity(j, i, pub["coin"]),
                        mask[18], pub, field(h0, n=37)), mask
    c = Claim(G, i, name, claim, h0, all(abs(a) < b for a, b in zip(v, G.range)), blinded)
    c.v = v
    return c


def toss(G, label, cheats=(), lie={}, false=None):
    """The first f + 1 signers publish the polynomials of values known to them. Gives (the value, who is named)."""
    total = 0
    for i in G.S[:G.f + 1]:
        at = lambda g, j: g.value(j, lambda s: field(s, "toss", label, i), i)[0] % P
        poly = {j: (at(G, j) + (i == false and j == 0)) % P for j in (0,) + G.S[:G.f]}
        for j in G.S:
            if j != i and (j in lie if j in cheats else at(G, j) != through(poly, j, P)):
                return None, G.w.dispute(i, j, H("toss", label, i, sorted(poly.items())), G.items(i, j, lambda g: at(g, 1)), 0,
                                         {i: through(poly, j, P), j: None}, lambda *a: sum(a) % P, lie)[0]
        total += poly[0]
    return total % P, None


W0, _m = 46, rime("_mldsa")  # the masks of a nonce have eight times the base's step
times, mat_vec, ntt, intt, ZETAS, turn = _m.times, _m.mat_vec, _m.ntt, _m.intt, _m.ZETAS, rime("_steer").turn
dot = lambda a, b: (a * b % Q).sum(axis=-1) % Q
conj = lambda x: np.concatenate([x[..., :1], -x[..., :0:-1]], axis=-1)
assert pow(10, (Q - 1) // 2, Q) == Q - 1  # so X^8 - 10 is irreducible


def mul(a, b):
    """The product in F_q[X]/(X^8 - 10)."""
    full = np.convolve(np.array(a, dtype=object), np.array(b, dtype=object))
    return np.array((full[:8] + 10 * np.append(full[8:], 0)) % Q, dtype=np.int64)


def pair_mask(key, view): return residues(key, "response", view, n=1280)
def side(i, l): return 1 if i < l else -1
def add(*a): return sum(a) % Q


class Release:
    """The dispute on responses. Signer i enters its nonce y and its error e, proves their norms, and ties them to cells and response."""

    def __init__(self, G, ahat, view, c, shift, centre, m, chunks, sizes):
        self.G, self.ahat, self.view, self.c, self.shift, self.centre, self.m, self.chunks, self.sizes = G, ahat, view, c, shift, centre, m, chunks, sizes
        self.range = [2**(bits(s, G.T, G.f, W0) - 1) for s in sizes]

    def mask(self, g, j, i, name): return g.value(j, lambda s: pieces(self.sizes, W0, s, "nonce", name, i), i)

    def norms(self, i, name, x):
        v = x + self.mask(self.G, 0, i, name)
        h0 = H("norms", name, i, self.view, list(v))
        b = field(h0, n=len(self.chunks))
        sign = np.array([4 * w for w, (cut, _) in zip(b, self.chunks) for _ in range(cut.start, cut.stop)] + list(np.repeat(b, 4)), dtype=object)

        def claim(g, j):
            X, mask = v - self.mask(g, j, i, name), g.value(j, lambda s: field(s, "nonce fold", name, i, n=25), i) % P
            fill = np.zeros(4095 - len(X), dtype=object)
            Z = sum(w * (4 * top + 1) for w, (_, top) in zip(b, self.chunks)) % P
            return np.concatenate([X % P, [mask[24]], fill]), np.concatenate([sign * X % P, [0], fill]), Z, mask
        out = Claim(self.G, i, name, claim, h0, all(abs(a) < r for a, r in zip(v, self.range)))
        out.v = np.array([a % Q for a in v[:2816]], dtype=np.int64)
        return out

    def back(self, t):
        """The weights on y that the weights t on A y give."""
        hat = np.stack([ntt(conj(p) % Q, ZETAS) for p in t.reshape(6, 256)])
        return np.concatenate([conj(intt((self.ahat[:, s] * hat % Q).sum(axis=0) % Q, ZETAS)) for s in range(5)])

    def run(self, name, entries, cheats=(), lie={}, sketch={}, row={}, ask=None, common=False, outside={}, first=False):
        """The member of S that is named, or None. sketch and row are what cheaters add toward a peer, and outside[l] is the owner
        on whose tie the outsider l complains before it falls silent. ask, common and first drop a rule."""
        G, w = self.G, self.G.w
        proofs = {i: self.norms(i, name, entries[i]) for i in G.S}
        for i in G.S:
            if named := proofs[i].judge(cheats, lie):
                return named
        dl = H("ties", name, self.view, [(proofs[i].digest(), self.m[i].tobytes()) for i in G.S])
        omega = residues(dl, "response", n=8 * 1280).reshape(8, 1280)
        cells = lambda i: residues(dl, "cells", 0 if common else i, n=8 * 1536).reshape(8, 1536)
        r = lambda s, i, l: residues(s, "sketch", dl, min(i, l), max(i, l), n=8)
        sent = {}
        for i in G.S:
            for l in G.S:
                if l != i:
                    items = {g: (lambda s: -r(s, i, l) % Q) for g in w.common(i, l) if set(g) <= set(G.S)}
                    items["pair"] = lambda s: dot(omega, pair_mask(s, self.view))
                    sent[i, l] = add(*(f(w.common(i, l)[n]) for n, f in items.items()), sketch.get((i, l), lambda *a: 0)(omega, cells))
                    if l < i and not (sent[i, l] == sent[l, i]).all():
                        return w.dispute(l, i, ("sketch", dl), items, 0, {l: sent[l, i], i: sent[i, l]}, add, {a: {} for a in cheats} | lie)[0]
        found = []
        for i in G.S:
            on_y = (np.stack([turn(t, -self.shift[i]) for t in omega]) + np.stack([self.back(t) for t in cells(i)])) % Q
            on_entries, on_row = np.concatenate([on_y, cells(i)], axis=1), np.stack([times(conj(self.c), t) % Q * G.Lq[i] % Q for t in omega])
            held = {g: s for g, s in w.chi.items() if i in g}
            cover = lambda s: residues(s, "cover", dl, i, n=8)
            g1 = add(*map(cover, held.values()))
            public = add(dot(on_entries, proofs[i].v), -dot(cells(i), self.centre[i]), -dot(omega, self.m[i]), *(side(i, l) * sent[i, l] for l in G.S if l != i))
            sm = H("tie summary", dl, i, G.S, self.c.tobytes(), self.shift[i], list(g1), list(public))
            theta, blind = residues(sm, "theta", n=8), lambda s: residues(s, "tie blind", sm, i, n=8)
            g0 = add(*map(blind, held.values()))
            chi = residues(sm, list(g0), n=8)

            def term(s, g):
                inner = mul(theta, cover(s))
                if set(g) <= set(G.S):
                    own = np.array([a % Q for a in pieces(self.sizes, W0, s, "nonce", name, i)[:2816]], dtype=np.int64)
                    inner = add(inner, -dot(on_entries, own), *(side(i, l) * r(s, i, l) for l in G.S if l != i and l in g))
                return add(mul(chi, inner), blind(s))
            part, base = {g: term(s, g) for g, s in held.items()}, add(mul(chi, public - mul(theta, g1)), -g0)
            point = lambda l, F: add(base, mul(chi, dot(on_row, F)), *(weight(w.out[g], l, Q) * part[g] % Q for g in held if l in g))
            others = [l for l in ask or w.all if l != i]
            fit = (sorted(others, key=lambda l: l in cheats) if i in cheats else list(w.all))[:2 * G.f]  # a cheater fits honest points first
            poly = {0: np.zeros(8, np.int64)} | {l: point(l, w.row[i, l]) for l in fit}
            for l in others:
                F = (w.row[i, l] + row.get((l, i), 0)) % Q
                if (l, i) in row or outside.get(l) == i or l not in cheats and not (point(l, F) == through(poly, l, Q)).all():
                    items = {g: (lambda s, g=g: weight(w.out[g], l, Q) * term(s, g) % Q) for g in w.common(i, l) if g in held}
                    items["row"] = lambda s: mul(chi, dot(on_row, np.frombuffer(s[1], np.int64)))
                    ways = {l: dict(point=point(l, F), at=-1)} if (l, i) in row else {l: dict(silent=True)} if outside.get(l) == i else {i: {}}
                    found.append(w.dispute(i, l, H("tie", sm, list(g0), [list(p) for p in poly.values()]), items, base,
                                           {i: through(poly, l, Q), l: None}, add, ways | lie)[0])
                    if first:
                        return found[0]
        return next((a for a in found if a in G.S), None)
