"""The check of proofs/pingo.md at its true sizes: seeds, masks, the relation, the folding and the lock."""
import hashlib
from itertools import combinations

import numpy as np

from _pingo import ENTRIES, KAPPA, NORM, bits
from _shared_fixed import HIGH, START, M

P, SCALE = 2**255 - 19, 2**63
BOUND = [t - 1 for t in START[:16]]
SIZES = [m for m, n in ENTRIES.values() for _ in range(n)]
PLACE, at = {}, 0
for name, (_, n) in ENTRIES.items():
    PLACE[name], at = slice(at, at + n), at + n
CENTRE = [0] * at
for name, value in dict(rank=M // 2, radius=2**16, pad=2**19, carry=1).items():
    CENTRE[PLACE[name].start] = value


def H(*parts, size=64):
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in (repr(p).encode() for p in parts))).digest(size)


def field(*label, n=1):
    s = H(*label, size=32 * n)
    return [int.from_bytes(s[32 * j:32 * j + 32], "little") % 2**255 % P for j in range(n)]


def pieces(sizes, w0, *label):
    """Mask pieces: the step times a count of 32 fair bits, plus two uniform values below the step."""
    s, out = H(*label, size=36 * len(sizes)), []
    for j, m in enumerate(sizes):
        x, step = int.from_bytes(s[36 * j:36 * j + 36], "little"), 2**(m + w0)
        out.append(step * ((x % 2**32).bit_count() - 17) + (x >> 32) % step + (x >> 160) % step + 1)
    return out


class Group:
    """T signers 1..T, one seed for each set U of f of them, held by the others."""

    def __init__(self, T, f, w0, rng):
        self.T, self.f, self.w0, self.S = T, f, w0, range(1, T + 1)
        self.seed = {U: rng.bytes(32) for U in combinations(self.S, f)}
        self.pair = {x: rng.bytes(32) for x in combinations(self.S, 2)}
        self.L = {j: np.prod([u * pow(u - j, -1, P) for u in self.S if u != j], dtype=object) % P for j in self.S}
        self.range = [2**(bits(m, T, f, w0) - 1) for m in SIZES]

    def value(self, j, make, known_to=None):
        """Party j's point (j = 0: the value itself) of the sum of make(seed) over the sets without known_to."""
        total = 0
        for U, seed in self.seed.items():
            if j not in U and known_to not in U:
                weight = 1 if j == 0 else np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object) % P
                total = total + weight * np.array(make(seed), dtype=object)
        return total if j == 0 else total % P

    def mask(self, j, i, name): return self.value(j, lambda s: pieces(SIZES, self.w0, s, "mask", name, i), i)
    def kappa_mask(self, j, i, pool): return self.value(j, lambda s: pieces([KAPPA[0]] * 128, self.w0, s, "kappa", pool, i), i)
    def parity(self, j, i, name): return self.value(j, lambda s: [b & 1 for b in H(s, "bits", name, i, size=13)], i)
    def rho(self, i, name): return sum(int(x) % 2 << l for l, x in enumerate(self.parity(0, i, name)))
    def fold_mask(self, j, i, name): return self.value(j, lambda s: field(s, "fold", name, i, n=19), i) % P

    def pad(self, j, label):
        return sum((1 if j < l else -1) * field(self.pair[min(j, l), max(j, l)], "pad", label)[0] for l in self.S if l != j)


def spin(x, c):
    """The ring element x times the sparse element c."""
    return sum(int(c[e]) * np.concatenate([-x[256 - e:], x[:256 - e]]) for e in np.flatnonzero(c))


def ring(kappa, c):
    """kappa times c, for the symmetric kappa with these 128 coefficients."""
    return spin(np.concatenate([kappa, [0], -kappa[:0:-1]]), c)


def vectors(x, kappa, parity, x0, pub, b, drop=()):
    """The batch of all relations as one claim <X, Y> = Z. It is linear in x, kappa, parity and x0, values or points alike."""
    g = lambda *names: np.concatenate([x[PLACE[name]] for name in names])
    b = dict(zip("norm rank radius pad1 pad2 product gap bound".split(), b)) | dict(shell=b[8:24], bit=b[24:37])
    for name in drop:
        b[name] = 0
    a, (rad, pad, f, gap, z) = g("direction"), g("radius", "pad", "product", "gap", "gap_rest")
    kc, c = ring(kappa, pub["c"]), pub["c"]
    form = spin(kc, np.concatenate([c[:1], -c[:0:-1]]))[:128] * np.array([1] + [2] * 127)  # <kappa, form> is the squared norm of kappa c
    e = np.concatenate([[1 - g("shell").sum()], g("shell")])
    beta = parity - 2 * g("parity")
    r = g("rank")[0] + pub["shift"] - M * g("wrap")[0]
    n = pub["o"] + sum(beta[l] << l for l in range(13)) - 2**13 * g("carry")[0]
    squares = g("norm_squares", "rank_root", "rank_squares", "radius_squares", "pad_squares", "gap", "gap_root", "gap_second")
    sign = np.repeat(np.array([b["norm"], -b["rank"], -b["radius"], b["pad1"], -b["pad2"], b["bound"]], dtype=object), [3, 4, 3, 3, 3, 3])
    X = np.concatenate([a, kappa, [pad], squares, e, beta, [r, rad, x0]])
    Y = np.concatenate([4 * b["norm"] * a + b["product"] * (np.append(kc, pad) @ pub["O"]), 4 * (b["pad1"] + b["pad2"]) * np.append(form, pad),
                        sign * squares, np.array(b["shell"], dtype=object) * e, np.array(b["bit"], dtype=object) * beta,
                        [4 * b["rank"] * (e @ BOUND - r), 4 * b["radius"] * (e @ HIGH - rad) + b["gap"] * f, 0]])
    B2 = pub["B"]**2
    Z = (b["norm"] * (4 * (NORM + 8)**2 + 1) - b["rank"] - b["radius"] + b["pad1"] * (4 * B2 + 1) + b["pad2"] * (4 * B2 - 8 * pad - 1)
         + b["product"] * f + b["gap"] * (gap - SCALE * n - pub["half"]) + b["bound"] * (pub["tol"]**2 - z)
         + np.array(b["shell"], dtype=object) @ e + np.array(b["bit"], dtype=object) @ beta)
    fill = np.zeros(512 - len(X), dtype=object)
    return np.concatenate([X % P, fill]), np.concatenate([Y % P, fill]), Z % P


def first_coin(name, i, pub, v, rules):
    late = [] if "hash" in rules else list(v)
    return H("batch", name, i, pub["view"], pub["o"], list(v[:258]), late)


def fold(X, Y, Z, h, mask, sent=None):
    """Nine halvings. The prover (sent = None) makes the 18 masked values; a verifier reads them."""
    out, half = [], pow(2, -1, P)
    for level in range(9):
        m = len(X) // 2
        dX, dY = X[m:] - X[:m], Y[m:] - Y[:m]
        if sent is None:
            out += [(X[:m] @ Y[:m] - mask[2 * level]) % P, ((X[m:] + dX) @ (Y[m:] + dY) - mask[2 * level + 1]) % P]
        pair = (sent or out)[2 * level:2 * level + 2]
        g0, g2 = pair[0] + mask[2 * level], pair[1] + mask[2 * level + 1]
        h = H("level", h, pair)
        t = field(h)[0]
        X, Y = (X[:m] + t * dX) % P, (Y[:m] + t * dY) % P
        Z = (g0 * (t - 1) * (t - 2) * half - (Z - g0) * t * (t - 2) + g2 * t * (t - 1) * half) % P
    return X[0], Y[0], Z, h, out


def prove(G, i, name, pool, x, kappa, pub, rules=()):
    v = x - CENTRE + G.mask(0, i, name)
    h, mask = first_coin(name, i, pub, v, rules), G.fold_mask(0, i, name)
    X, _, _, _, sent = fold(*vectors(x, kappa, G.parity(0, i, pub["coin"]), mask[18], pub, field(h, n=37), rules), h, mask)
    return dict(v=v, sent=sent, x=X)


def point(G, j, i, name, pool, proof, kappa_masked, pub, rules=()):
    """Party j's point of the check value of prover i, or None if a masked entry is out of range."""
    if "range" not in rules and any(abs(a) >= b for a, b in zip(proof["v"], G.range)):
        return None
    h, mask = first_coin(name, i, pub, proof["v"], rules), G.fold_mask(j, i, name)
    x, kappa = proof["v"] + CENTRE - G.mask(j, i, name), kappa_masked - G.kappa_mask(j, i, pool)
    X, Y, Z, h, _ = fold(*vectors(x, kappa, G.parity(j, i, pub["coin"]), mask[18], pub, field(h, n=37), rules), h, mask, proof["sent"])
    return (field(h, proof["x"])[0] * (X - proof["x"]) + proof["x"] * Y - Z) % P


def lock_key(G, i, label): return G.value(0, lambda s: field(s, "key", label, i), i)[0] % P


def lock_share(G, j, i, label, delta, stream=None):
    """Party j's message toward the key of keeper i: its weighted point of key + blind times delta, under pads on the view."""
    key = G.value(j, lambda s: field(s, "key", stream or label, i), i)[0]
    blind = G.value(j, lambda s: field(s, "blind", stream or label, i))[0]
    return (G.L[j] * (key + blind * delta) + G.pad(j, (label, i))) % P
