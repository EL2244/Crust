#!/usr/bin/env python3
"""Faults at honest parties of unaided Moulin (proofs/moulin-unaided-faults.md).

Run: python3 moulin-unaided-faults.py
Part 1 is a linear model of loading: the adversary gets linear forms in the key, the shares, the masks and the streams of pairs,
and Gaussian elimination says whether the key is among their combinations. It has no engine, tags or KEM: the replay of an old
identifier is taken as passed, and a known pairwise key as shown. Part 2 plays three attacks on numbers at the true moduli.
Each attack drops one duty of the guard, and controls keep all duties. Only the standard library is used.
"""
import random

q = 8380417
P = 240 * q * 2**13 + 1
ok = True


def line(text, got, want):
    global ok
    ok &= got == want
    print(("pass " if got == want else "FAIL ") + text)


def mul(a, b):
    d = len(a)
    out = [0] * d
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j < d:
                    out[i + j] += x * y
                else:
                    out[i + j - d] -= x * y
    return out


def centre(x, m):
    x %= m
    return x - m if x > m // 2 else x


# Part 1. The linear model. A form is a dict from names of unknowns to factors modulo P.
def add(*terms):
    out = {}
    for c, f in terms:
        for k, v in f.items():
            out[k] = (out.get(k, 0) + c * v) % P
    return {k: v for k, v in out.items() if v}


class View:
    def __init__(self, T, C):
        self.T, self.C, self.rows, self.open_pairs = T, set(C), {}, set()
        for j in C:
            self.show(self.share("sh", j))
            self.show(self.share("sq", j))

    def share(self, kind, i):  # both sharings hold the key at 0
        return add((1, {"key": 1}), *[(pow(i, k, P), {(kind, k): 1}) for k in range(1, self.T)])

    def reduce(self, f):
        f = dict(f)
        while True:
            hit = [k for k in f if k in self.rows]
            if not hit:
                return f
            f = add((1, f), (-f[hit[0]], self.rows[hit[0]]))

    def show(self, f):
        f = self.reduce(f)
        if f:
            k = max(f, key=lambda x: (x != "key", repr(x)))
            self.rows[k] = add((pow(f[k], -1, P), f))

    def pad(self, i, S, label, given, lost=None):
        out = {}
        for j in S:
            if j != i and (label, j) != lost:
                edge = {(label, min(i, j), max(i, j), given): 1}
                if i in self.C or j in self.C or (min(i, j), max(i, j)) in self.open_pairs:
                    self.show(edge)
                out = add((1, out), (1 if i < j else -1, edge))
        return out

    def key_shows(self):
        return not self.reduce({"key": 1})


def weights(S):
    out = {}
    for i in S:
        w = 1
        for j in S:
            if j != i:
                w = w * j * pow(j - i, -1, P) % P
        out[i] = w
    return out


def load(view, i, S, dg, used, hashed, pads=("load", "share"), lost=None):
    """The two answers of the call Load: the padded share of K and the kept share."""
    given = (dg, tuple(sorted(hashed.items())))
    return [add((used[i], view.share(kind, i)), (1, view.pad(i, S, label, given, lost) if label in pads else {}))
            for kind, label in (("sh", "load"), ("sq", "share"))]


def batch(view, sid, S, faulty, dg=None, pads=("load", "share"), lost=None):
    """Intact signers send their padded share less a mask. Faulty signers show both answers of Load."""
    L = weights(S)
    for i in S:
        if i in view.C:
            continue
        if i in faulty:
            for f in load(view, i, S, dg or sid, L, L, pads, lost):
                view.show(f)
        else:
            view.show(add((1, load(view, i, S, sid, L, L)[0]), (-1, {("mask", i, sid): 1})))


def many(seed, T, N, C):
    rng, view = random.Random(seed), View(T, C)
    honest = [i for i in range(1, N + 1) if i not in C]
    for b in range(40):
        H = rng.sample(honest, rng.randint(max(2, T - len(C)), len(honest)))
        S, faulty = sorted(C + H), H[1:]
        batch(view, f"b{b}", S, faulty)
        false = {j: rng.randrange(P) for j in S}  # one false list for all, so that edges between faulty parties cancel
        for i in faulty:  # further calls: the false list, which enters lw, and a digest off the path of the sound signer
            for dg, lst in ((f"b{b}", false), (f"b{b}-side", weights(S))):
                for f in load(view, i, S, dg, lst, lst):
                    view.show(f)
    return view.key_shows()


shows = lambda plays: (lambda v: [play(v) for play in plays] and v.key_shows())(View(3, [1, 2]))
S4 = [1, 2, 3, 4]
line("control: 40 batches, all honest signers but one faulty in each, sets and sound signers change: the key stays hidden",
     any(many(s, T, N, C) for s in range(3) for T, N, C in ((3, 5, [1, 2]), (3, 6, [1]), (4, 7, [1, 2, 3]))), False)
line("no sound signer: the key shows", shows([lambda v: batch(v, "a", [1, 2, 3], [3])]), True)
line("control: one sound signer", shows([lambda v: batch(v, "a", S4, [3])]), False)
line("the pad load is dropped: the key shows", shows([lambda v: batch(v, "a", S4, [3], pads=("share",))]), True)
line("the pad share is dropped: the key shows", shows([lambda v: batch(v, "a", S4, [3], pads=("load",))]), True)
for label in ("load", "share"):
    line(f"under {label} only the stream with the sound signer is lost: the key shows",
         shows([lambda v: batch(v, "a", S4, [3], lost=(label, 4))]), True)
    line("control: the stream with a corrupt signer is lost", shows([lambda v: batch(v, "a", S4, [3], lost=(label, 1))]), False)
line("a stuck digest at two parties, in two batches: the key shows",
     shows([lambda v: batch(v, "a", S4, [3], dg="stuck"), lambda v: batch(v, "b", S4, [4], dg="stuck")]), True)
line("control: true digests", shows([lambda v: batch(v, "a", S4, [3]), lambda v: batch(v, "b", S4, [4])]), False)


def replay(v):  # a later run of party 3 takes the list of nonces of batch a, where it was the sound signer
    for f in load(v, 3, S4, "a", weights(S4), weights(S4)):
        v.show(f)


line("a later run follows an old identifier: the key shows", shows([lambda v: batch(v, "a", S4, [4]), replay]), True)
line("the stored key with the sound signer is known: the key shows",
     shows([lambda v: v.open_pairs.add((3, 4)), lambda v: batch(v, "a", S4, [3])]), True)


def two_weights(v):
    L = weights(S4)
    for used in (L, {**L, 3: L[3] + 1}):
        for f in load(v, 3, S4, "a", used, L):
            v.show(f)


line("two weights under one lw: the key shows", shows([two_weights]), True)


# Part 2. Attacks on numbers, at 3 of 5 with parties 1 and 2 corrupt, party 3 faulty and party 4 sound.
def at_zero(i, C, m):  # the factor of f(0) in f(i), given the points of C
    w = 1
    for j in C:
        w = w * (i - j) * pow(-j, -1, m) % m
    return w


def false_key(right):
    """A weight that cancels K in the loading. One value of the key, with chi in the prime field."""
    rng = random.Random(1)
    s, chi = rng.randrange(-4, 5) % P, rng.randrange(P)
    K = [s, chi, chi * s % P]
    poly = [[k, rng.randrange(P), rng.randrange(P)] for k in K]
    sh = {i: [(a + b * i + c * i * i) % P for a, b, c in poly] for i in S4}
    L = weights(S4)
    used = L[3] if right else (L[3] - pow(at_zero(3, [1, 2], P), -1, P)) % P
    M = [rng.randrange(P) for _ in range(3)]
    honest = [(used * sh[3][k] + L[4] * sh[4][k] - M[k]) % P for k in range(3)]  # the sum that closes
    part = lambda i, k: (sh[1][k] * i * (i - 2) * pow(-1, -1, P) + sh[2][k] * i * (i - 1) * pow(2, -1, P)) % P
    wrong = (L[3] - pow(at_zero(3, [1, 2], P), -1, P)) % P
    chosen = [0, 5, 0]
    D = [(honest[k] - wrong * part(3, k) - L[4] * part(4, k) + chosen[k]) % P for k in range(3)]
    loaded = [(M[k] + D[k]) % P for k in range(3)]
    return loaded == chosen and (loaded[1] * loaded[0] - loaded[2]) % P == 0


line("a false weight modulo P loads a key of the adversary's choice, and the key row is zero", false_key(False), True)
line("control: the true weight", false_key(True), False)


def solve_mod_9(c, targets):
    d = len(c)
    col = lambda k: [-x for x in c[d - k:]] + c[:d - k]
    cols = [col(k) for k in range(d)]
    rows = [[cols[k][i] % 9 for k in range(d)] + [t[i] for t in targets] for i in range(d)]
    for k in range(d):
        piv = next(i for i in range(k, d) if rows[i][k] % 3)
        rows[k], rows[piv] = rows[piv], rows[k]
        inv = pow(rows[k][k], -1, 9)
        rows[k] = base = [x * inv % 9 for x in rows[k]]
        for i in range(d):
            f = rows[i][k]
            if i != k and f:
                rows[i] = [(x - f * y) % 9 for x, y in zip(rows[i], base)]
    return [[centre(rows[i][d + t], 9) for i in range(d)] for t in range(len(targets))]


def one_response(seed, step):
    """A weight modulo q that adds step times s1 to the shares. An accepted response is centred, of width 70,600."""
    rng = random.Random(seed)
    s1 = [[rng.randrange(-4, 5) for _ in range(256)] for _ in range(5)]
    c = [0] * 256
    for k in rng.sample(range(256), 49):
        c[k] = rng.choice((-1, 1))
    noise = lambda: sum(rng.randint(-17650, 17650) for _ in range(48))
    z = [[(noise() + step * x) % q for x in mul(c, s)] for s in s1]
    found = solve_mod_9(c, [[(18 * x + q) // (2 * q) % 9 for x in poly] for poly in z])
    return sum(a == b for f, s in zip(found, s1) for a, b in zip(f, s))


got = [one_response(s, q // 9) for s in range(2)]
line(f"a false weight modulo q: one accepted response gives {got} of 1,280 coefficients of s1", got, [1280, 1280])
got = one_response(0, 0)
line(f"control: the true weight gives {got}, near the 142 of a guess", got < 200, True)


def stuck_bit(before_pad):
    """Bit 43 is stuck at 0 on the weighted share less a chosen mask. The test on the key rows passes just if nothing changed."""
    rng = random.Random(2)
    a, lo, hi, batches = rng.randrange(P), 0, P, 0
    while hi - lo > 1:
        mid = (lo + hi) // 2 if hi - lo <= 2**43 else lo + 2**43
        mask = (mid - 2**43) % P  # a - mask lies below 2^43 just if a lies in [mid - 2^43, mid)
        value = (a - mask + (0 if before_pad else rng.randrange(P))) % P
        lo, hi = (lo, mid) if value < 2**43 else (mid, hi)
        batches += 1
    return lo == a, batches


hit, batches = stuck_bit(True)
line(f"a stuck bit before the pad: {batches} batches, of 44 at most, give one value of the weighted share", hit and batches <= 44, True)
line("control: the stuck bit after the pad", stuck_bit(False)[0], False)
print("all checks pass" if ok else "A CHECK FAILED")
