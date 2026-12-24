"""Gyre on a log: what f members see of one honest dealing, with a mask, pad or key rule removed.

Run: python3 attacks-gyre-log-hiding-dealing.py
The dealing follows D1 to D6 and box P of specs/gyre-async.md over F_5 or F_7, with K of degree 1 to 3. Member 1 deals.
The view of the corrupt set C holds its points, streams and keys, Sigma, and the proof with its ends. Where a part is
removed it also holds the leaves at C of one honest member, as asks give them at T + 1 members (D10): slices, points of the
key and the total. Under all rules it holds more: the whole items, totals and points at C of all keys.
Hashes are ideal, and one linear claim stands for the commitment to a share.
Given the challenges, the view is affine in all fresh values once the values at 0 of F bar and G bar (P2) are fixed. So its
law is a mixture of cosets of one subspace, and two secrets have one law exactly if they give the same cosets as often.
A cell is a choice of Z and C. For each cell the script draws 4 or 6 lists of challenges, nonzero where a part is removed,
and 10 or 12 secrets, and compares the laws exactly. Each line counts the cells in which the laws part.
Removed: chi (D1); the pads of a column of rows in one item, or one pad serves two rows (D3); totals cover points in place
of items (D5); C gets one more point of a key (D10), or a hidden stream (D2); the last challenge is 1 (P2).
"""
import itertools
import random
import sys

import numpy as np

POWER = {(5, 1): [0], (5, 2): [2, 0], (5, 3): [4, 4, 0], (7, 1): [0], (7, 2): [3, 0]}  # X^e in K
lg = lambda x: max(x - 1, 0).bit_length()


class Field:
    def __init__(self, p, e):
        self.p, self.e, self.power, self.one = p, e, np.array(POWER[p, e]), np.eye(e, dtype=np.int64)[0]
        self.all = np.array(list(itertools.product(range(p), repeat=e)))

    def mul(self, a, b):
        a, b = np.broadcast_arrays(a, b)
        t = np.zeros(a.shape[:-1] + (2 * self.e - 1,), dtype=np.int64)
        for i, j in itertools.product(range(self.e), repeat=2):
            t[..., i + j] += a[..., i] * b[..., j]
        for k in range(2 * self.e - 2, self.e - 1, -1):
            t[..., k - self.e:k] += t[..., k:k + 1] * self.power
        return t[..., :self.e] % self.p

    def over(self, challenges, u):
        """The product of the challenges over the one bits of u."""
        out = self.one
        for k, x in enumerate(challenges):
            out = self.mul(out, x) if u >> len(challenges) - 1 - k & 1 else out
        return out


def left_kernel(M, p):
    A, r = np.concatenate([M % p, np.eye(len(M), dtype=np.int64)], 1), 0
    for c in range(M.shape[1]):
        rows = r + np.flatnonzero(A[r:, c])
        if len(rows):
            A[[r, rows[0]]] = A[[rows[0], r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
            column = A[:, c].copy()
            column[r] = 0
            A = (A - column[:, None] * A[r]) % p
            r += 1
    return A[r:, M.shape[1]:]


class Dealing:
    def __init__(self, p, e, m, f, Z, C, rows, bits, removed):
        self.K, self.p, self.e, self.m, self.f, self.Z, self.C = Field(p, e), p, e, m, f, list(Z), list(C)
        self.rows, self.bits, self.removed, self.others = rows, bits, removed, range(2, m + 1)
        self.rounds = max(lg(bits + 1), 1) if bits else 0
        masks = 2 * self.rounds + 4 if bits else 0
        values = [("chi", k) for k in range(e)] + [("row", k) for k in range(rows)]
        values += [("mask", j, k) for j in range(masks) for k in range(e)]
        uniform = len(values)
        values += [("share", 0)] * (bits > 0) + [("bit", k) for k in range(bits)]
        self.values, self.at = values, {x: u for u, x in enumerate(values)}
        cut = lambda a, b: [list(range(k, min(k + f + 1, b))) for k in range(a, b, f + 1)]
        self.columns = cut(e, uniform) + cut(uniform, len(values))
        first = next(l for l in self.others if l not in Z)
        self.sent = {l: [u for u in range(len(values)) if l not in Z and (l != first or u >= uniform)] for l in self.others}
        # The variables are the values at 0, the values of streams, and the keys at 0 to f.
        number = itertools.count(len(values))
        self.stream = {(l, u): next(number) for l in self.others for u in range(len(values)) if l in Z or u in self.sent[l]}
        self.key = {(l, j, k): next(number) for l in self.others for j in range(f + 1) for k in range(e)}
        self.count, self.hidden = next(number), [l for l in self.others if l not in C]
        self.secret = [u for u, x in enumerate(values) if x[0] in ("row", "share", "bit")]
        self.secret += [self.key[l, 0, k] for l in self.hidden for k in range(e)]
        self.listed = [self.at["mask", j, k] for j in (masks - 2, masks - 1) for k in range(e)] if masks else []
        self.free = [x for x in range(self.count) if x not in self.secret and x not in self.listed]
        self.full = next((l for l in self.hidden if self.at["row", 0] in self.sent[l]), None)

    def lagrange(self, xs):
        weight = lambda a, x: int(np.prod([(x - b) * pow(a - b, -1, self.p) for b in xs if b != a], dtype=object) % self.p)
        return np.array([[weight(a, x) for x in range(self.m + 1)] for a in xs])

    def challenges(self, rng):
        draw = lambda: self.K.all[rng.randrange(bool(self.removed), len(self.K.all)) * (bool(self.removed) or rng.random() > 0.15)]
        out = {name: [draw() for _ in range(n)] for name, n in (
            ("alpha", self.rounds), ("column", lg(len(self.columns) + 1)), ("score", lg(self.f + 1)), ("r", self.rounds))}
        zeta = next(z for z in (draw() for _ in itertools.count()) if (z != self.K.one).any())
        return dict(out, zeta=self.K.one if self.removed == "zeta" else zeta)

    def view(self, X, ch):
        K, p, e, f, removed, out = self.K, self.p, self.e, self.f, self.removed, []
        through = self.lagrange([0] + self.Z)
        P = np.stack([X[:, [u] + [self.stream[l, u] for l in self.Z]] @ through % p for u in range(len(self.values))], 1)
        P[:, :e] *= removed != "chi"
        stream = {l: np.stack([X[:, self.stream[l, u]] if (l, u) in self.stream else P[:, u, l]
                               for u in range(len(self.values))], 1) for l in self.others}
        for l in self.others:
            stream[l][:, :e] *= removed != "chi"
        if removed == "pads":
            stream[self.full][:, self.columns[0]] = 0
        if removed == "pad twice":
            stream[self.full][:, self.at["row", 1]] = stream[self.full][:, self.at["row", 0]]
        item = {l: (P[:, :, l] - stream[l]) % p for l in self.others}
        w = [K.over(ch["column"], u) for u in range(len(self.columns) + 1)]

        def total(A):
            t = [K.mul(A[:, :e], w[0])] + [np.zeros((len(X), e), dtype=np.int64)] * f
            for u, column in enumerate(self.columns):
                for g, x in enumerate(column):
                    t[g] = (t[g] + A[:, x:x + 1] * w[u + 1]) % p
            return t

        score = lambda t: sum(K.mul(t[g], K.over(ch["score"], g)) for g in range(f + 1)) % p
        for h in self.C:
            out += [P[:, :, h]] + ([stream[h]] if h != 1 else [])
        asked = self.full or self.hidden[0]
        for l in [l for l in self.others if not removed or l in self.C or l == asked]:
            sliced = [item[l][:, :e]] + [item[l][:, column] @ h ** np.arange(len(column)) for column in self.columns for h in self.C]
            out += (sliced if removed else [item[l]]) + total(P[:, :, l] if removed == "totals of items" and self.sent[l] else item[l])
            key = np.stack([X[:, [self.key[l, j, k] for j in range(f + 1)]] @ self.lagrange(range(f + 1)) % p for k in range(e)], 2)
            places = list(range(self.m + 1)) if l in self.C else list(self.C)
            if removed == "f points of a key" and l == asked:
                places.append(next(x for x in range(1, self.m + 1) if x not in self.C))
            out += [key[:, h] for h in places] + [stream[l]] * (removed == "hidden stream" and l == asked)
        out += [score(total(P[:, :, x])) for x in range(f + 1)]
        if self.bits:
            out += self.proof(P, ch)
        return np.concatenate([o.reshape(len(X), -1) for o in out], 1) % p

    def proof(self, P, ch):
        K, p, c = self.K, self.p, self.rounds
        value = lambda x: P[:, self.at[x], :, None] * K.one
        mask = lambda j: np.stack([P[:, self.at["mask", j, k]] for k in range(self.e)], 2)
        zero = 0 * mask(0)
        x = [value(("bit", k)) for k in range(self.bits)] + [zero] * ((1 << c) - self.bits)
        G = [(r - K.one) % p for r in x[:self.bits]] + x[self.bits:]
        claim = value(("share", 0)) + sum((k + 1) * x[k] for k in range(self.bits)) - 3 * K.one
        F, S = [K.mul(x[k], K.over(ch["alpha"], k)) for k in range(1 << c)], K.mul(claim, K.over(ch["alpha"], self.bits))

        def quadratic(a0, a1, a2, t):
            half, t1, t2 = pow(2, -1, p), t - K.one, t - 2 * K.one
            return (K.mul(a0, K.mul(t1, t2)) * half - K.mul(a1, K.mul(t, t2)) + K.mul(a2, K.mul(t, t1)) * half) % p

        def masked(k, low, high):
            """The masked g(0) and g(2) of a line from the pairs low to the pairs high, and the shared values for them."""
            g = lambda z: sum(K.mul(a[:, 0] + z * (a2 - a)[:, 0], b[:, 0] + z * (b2 - b)[:, 0]) for (a, b), (a2, b2) in zip(low, high))
            shown = [(g(z) - mask(2 * k + z // 2)[:, 0]) % p for z in (0, 2)]
            return shown, [shown[t][:, None] + mask(2 * k + t) for t in (0, 1)]

        out = []
        for k, r in enumerate(ch["r"]):
            h = len(F) // 2
            shown, (a0, a2) = masked(k, list(zip(F[:h], G[:h])), list(zip(F[h:], G[h:])))
            out, S = out + shown, quadratic(a0, S - a0, a2, r)
            F, G = [[(T[j] + K.mul(T[h + j] - T[j], r)) % p for j in range(h)] for T in (F, G)]
        bars = mask(2 * c + 2), mask(2 * c + 3)
        shown, (a0, a2) = masked(c, [bars], [(F[0], G[0])])
        ends = [(bar + K.mul(T[0] - bar, ch["zeta"])) % p for bar, T in zip(bars, (F, G))] + [quadratic(a0, S, a2, ch["zeta"])]
        assert (K.mul(ends[0][:, 0], ends[1][:, 0]) == ends[2][:, 0]).all()
        return out + shown + [end[:, :self.f + 1] for end in ends]

    def secrets(self, rng, most):
        share = lambda b: [(3 - sum((k + 1) * x for k, x in enumerate(b))) % self.p] * (self.bits > 0)
        keys = lambda on: [on * (1 + j % (self.p - 1)) for j in range(len(self.hidden) * self.e)]
        out = [list(rows) + share(b) + list(b) + keys(on) for rows in itertools.product(range(self.p), repeat=self.rows)
               for b in itertools.product((0, 1), repeat=self.bits) for on in (0, 1)]
        return np.array(out[:1] + rng.sample(out[1:], min(most, len(out)) - 1))

    def one_law(self, ch, secrets):
        listed = np.array(list(itertools.product(range(self.p), repeat=len(self.listed)))).reshape(self.p ** len(self.listed), -1)
        base = np.zeros((len(self.free) + 1, self.count), dtype=np.int64)
        base[:, self.secret] = secrets[0]
        base[np.arange(1, len(base)), self.free] = 1
        V = self.view(base, ch)
        X = np.zeros((len(secrets), len(listed), self.count), dtype=np.int64)
        X[:, :, self.secret], X[:, :, self.listed] = secrets[:, None], listed[None]
        cosets = self.view(X.reshape(-1, self.count), ch) @ left_kernel((V[1:] - V[0]).T, self.p).T % self.p
        return len({tuple(sorted(map(bytes, a.astype(np.uint8)))) for a in cosets.reshape(len(secrets), len(listed), -1)}) == 1


def line(p, e, m, f, bits, removed, draws, most):
    rng, cells, parted = random.Random(1), 0, 0
    for Z, C in itertools.product(itertools.combinations(range(2, m + 1), f), itertools.combinations(range(1, m + 1), f)):
        d = Dealing(p, e, m, f, Z, C, 2, bits, removed)
        if 1 not in C and (d.full or not removed.startswith("pad")):
            secrets = d.secrets(rng, most)
            cells, parted = cells + 1, parted + any(not d.one_law(d.challenges(rng), secrets) for _ in range(draws))
    print(f"{removed or 'all rules':18} | F_{p}, degree {e}, {m} members, f = {f}, bits of an opening: {bits} | laws part in {parted} of {cells} cells", flush=True)
    if (parted > 0) != bool(removed):
        sys.exit("unexpected result")


for size in ((5, 1, 3, 1, 1), (5, 1, 4, 1, 2), (5, 2, 4, 1, 1), (5, 3, 4, 1, 0), (7, 1, 5, 2, 2), (7, 2, 5, 2, 0)):
    line(*size, "", 6, 10)
for removed in ("chi", "pads", "pad twice", "totals of items", "f points of a key", "hidden stream", "zeta"):
    for size in ((5, 1, 4, 1, 1), (5, 2, 4, 1, 1)) if removed == "zeta" else ((5, 1, 4, 1, 1), (5, 3, 4, 1, 0), (7, 1, 6, 2, 0), (7, 2, 6, 2, 0)):
        line(*size, removed, 4, 12)
