#!/usr/bin/env python3
# The check by columns in a run of the extension (Lemma P2 (b) of proofs/glaze-vole.md): every lie on small fields, and a toy at the true sizes.
# Trees are taken as ideal. A column holds bits y and bytes v, and the key's holder has w = v + Delta y.
# Run: python3 vole_columns.py   (needs numpy; about two minutes)
import itertools, math, random
import numpy as np

POLY = {2: 0b111, 3: 0b1011, 4: 0b10011, 8: 0x11B}


def table(k):
    """The multiplication table of GF(2^k)."""
    q, t = 1 << k, np.zeros((1 << k, 1 << k), dtype=np.int64)
    for a in range(q):
        for b in range(q):
            x, y, r = a, b, 0
            while y:
                r ^= x * (y & 1)
                x, y = x << 1, y >> 1
                x ^= POLY[k] * (x >> k)
            t[a, b] = r
    return t


def bound(k, m, n):
    q = 2.0 ** k
    return q ** -m * max(math.comb(g, 2) * q ** (2 - g) for g in range(2, n + 1)) + math.comb(n, 3) * q ** (-2 * m)


def images(cols):
    """R y for every vector of bits y. A column of R is an element of GF(2^k)^m, written as km bits."""
    img = np.zeros(1 << len(cols), dtype=np.int64)
    for j, c in enumerate(cols):
        img[1 << j:2 << j] = img[:1 << j] ^ c
    return img


def most_keys(k, m):
    """For each d in GF(2^k)^m, the largest number of keys delta with d delta = e, over all e, by listing them."""
    t, q, out = table(k), 1 << k, []
    for d in range(q ** m):
        seen = {}
        for delta in range(q):
            e = tuple(t[(d >> k * i) & (q - 1), delta] for i in range(m))
            seen[e] = seen.get(e, 0) + 1
        out.append(max(seen.values()))
    return np.array(out)


def best_lie(k, m, h, n, binary=False, weights_first=False):
    """The largest chance, over all columns fixed before the weights and all replies after them, that the check passes
    while two columns whose keys it leaves free differ on a row in use. Column 0 is zero, as only differences count."""
    q, keys = 1 << k, most_keys(k, m)
    ys = [np.zeros(1, dtype=np.int64)] + list(np.meshgrid(*[np.arange(1 << (h + k * m))] * (n - 1), indexing="ij"))
    ys = [np.broadcast_to(y, ys[1].shape).ravel() for y in ys]
    used = [y & ((1 << h) - 1) for y in ys]
    entries = [sum(b << k * i for i, b in enumerate(bits)) for bits in itertools.product((0, 1), repeat=m)] if binary else range(q ** m)
    total, count, first = np.zeros(len(ys[0])), 0, 0.0
    for X in itertools.product(entries, repeat=h):
        img = images(list(X) + [1 << j for j in range(k * m)])
        im, best = [img[y] for y in ys], np.zeros(len(ys[0]))
        for a in range(n):              # a reply x that fits no column leaves no key free
            passing = [keys[im[i] ^ im[a]] for i in range(n)]
            wrong = np.any([(passing[i] > 1) & (used[i] != used[a]) for i in range(n)], axis=0)
            best = np.maximum(best, wrong * np.prod([p / q for p in passing], axis=0))
        total, count, first = total + best, count + 1, first + best.max()
    return first / count if weights_first else total.max() / count


def hides(k, m, h, masks):
    """True if, for all weights on the rows in use, the distribution of R y over the mask bits is the same for all bits in use."""
    for X in itertools.product(range(1 << k * m), repeat=h):
        img = images(list(X) + masks).reshape(-1, 1 << h)
        if any(sorted(img[:, u]) != sorted(img[:, 0]) for u in range(1 << h)):
            return False
    return True


print("1. Every lie, four columns: field, rows of the check, rows in use | best chance | q^-m | bound | controls: weights of bits, weights seen first")
for k, m, h in ((3, 1, 2), (4, 1, 2), (2, 2, 2)):
    b, got, c1, c2 = bound(k, m, 4), best_lie(k, m, h, 4), best_lie(k, m, h, 4, binary=True), best_lie(k, m, h, 4, weights_first=True)
    say = lambda x: "%.4f %s" % (x, "within" if x <= b else "over")
    base = [1 << j for j in range(k * m)]
    print("   GF(%d), %d, %d | %s | %.4f | %.4f | %s, %s | hides: %s; one mask fewer: %s"
          % (1 << k, m, h, say(got), 2.0 ** (-k * m), b, say(c1), say(c2), hides(k, m, h, base), hides(k, m, h, base[:-1])))

# 2. The true sizes: 32 columns, 20 rows over GF(2^8), 160 masks whose weights are 1, w, ..., w^7 in each row.
T, rng = table(8).astype(np.uint8), np.random.default_rng(1)
N, M, H = 32, 20, 96
B = np.zeros((M, 8 * M), dtype=np.uint8)
for j in range(8 * M):
    B[j // 8, j] = 1 << (j % 8)
apply = lambda R, v: np.bitwise_xor.reduce(T[R, v[None, :]], axis=1)
bits = lambda e: np.array([(e[j // 8] >> (j % 8)) & 1 for j in range(8 * M)], dtype=np.uint8)   # the mask bits whose image is e


def run(lie, guess, masks=8 * M):
    """One run. lie(R or None) gives the errors of the columns; guess says whether the guessed bytes are right.
    Returns (passed, outputs fit one vector as the simulator reads it, the reply x, R, the prover's bits)."""
    L = H + masks
    u, v = rng.integers(0, 2, L, dtype=np.uint8), rng.integers(0, 256, (N, L), dtype=np.uint8)
    delta = rng.integers(0, 256, N, dtype=np.uint8)
    R = np.concatenate([rng.integers(0, 256, (M, H), dtype=np.uint8), B[:, :masks]], axis=1)
    y = np.array([u ^ e for e in lie(R)])
    w = v ^ T[y, delta[:, None]]
    x, tip = apply(R, u), delta.copy()
    if not guess:
        tip ^= rng.integers(1, 256, N, dtype=np.uint8)
    z = [apply(R, v[i]) ^ T[apply(R, y[i]) ^ x, tip[i]] for i in range(N)]
    passed = all((apply(R, w[i]) == z[i] ^ T[x, delta[i]]).all() for i in range(N))
    fit = [i for i in range(N) if (apply(R, y[i]) == x).all()]
    star = y[fit[0]]
    vstar = [v[i] if i in fit else v[i] ^ T[y[i] ^ star, tip[i]] for i in range(N)]
    right = all((w[i][:H] == (vstar[i] ^ T[star, delta[i]])[:H]).all() for i in range(N))
    return passed, right, x, R, u


def errors(pairs, L=H + 8 * M):
    out = np.zeros((N, L), dtype=np.uint8)
    for i, e in pairs:
        out[i] = e
    return out


pad = lambda used, mask: np.concatenate([used, mask]).astype(np.uint8)
e1 = lambda c: np.array([c] + [0] * (M - 1), dtype=np.uint8)
none, row0 = np.zeros(H, dtype=np.uint8), np.eye(1, H, dtype=np.uint8)[0]
honest = lambda R: errors([])
on_masks = lambda R: errors([(3, pad(none, bits(e1(1)))), (7, pad(none, bits(e1(2))))])
in_use = lambda R: errors([(i, pad(rng.integers(0, 2, H) | row0, rng.integers(0, 2, 8 * M))) for i in (2, 5, 30)])
seen = lambda R: errors([(i, pad(row0, bits(R[:, 0]))) for i in range(16, N)])
print("2. True sizes, 40 runs each: passes, and passes whose outputs fit one vector")
kernel = np.zeros(8 * M, dtype=np.uint8)
kernel[0], kernel[1] = 2, 1
print("   the masks have a kernel over GF(2^8): (w, 1, 0, ...) maps to zero: %s; its dimension is %d" % (not apply(B, kernel).any(), 8 * M - M))
for name, lie, guess in (("honest", honest, True), ("lies on masks only in two columns, images e_1 and w e_1, bytes right", on_masks, True),
                         ("the same, bytes wrong", on_masks, False), ("lies on rows in use in three columns, bytes right", in_use, True),
                         ("the same, bytes wrong", in_use, False), ("control, weights seen first, no byte known", seen, False)):
    r = [run(lie, guess) for _ in range(40)]
    print("   %-72s %2d, %2d" % (name, sum(p for p, *_ in r), sum(p and g for p, g, *_ in r)))
for masks in (8 * M, 8 * M - 1):
    hit = 0
    for _ in range(400):
        _, _, x, R, u = run(lambda R: errors([], H + masks), True, masks)
        hit += (x[-1] >> 7) == (apply(R[:, :H], u[:H])[-1] >> 7)
    print("   %d masks: the top bit of the reply equals a parity of the bits in use in %d of 400 runs" % (masks, hit))

lg = math.log2
pair, three, nofit = -160 + lg(max(math.comb(g, 2) * 256.0 ** (2 - g) for g in range(2, 33))), lg(math.comb(32, 3)) - 320, -256
print("3. Terms: two values fit 2^%.1f; three values have one image 2^%.1f; no column fits 2^%d; a plain union over pairs 2^%.1f"
      % (pair, three, nofit, lg(math.comb(32, 2)) - 160))
