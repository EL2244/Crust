"""What time shows if one block of a run's stream is read as words and as strings (proofs/seed-engine-cipher.md, section 2).

Run: python3 yedoma-refused-strings.py      (about six minutes on one core)
Part 1 forms the layout of check 1 by sections 6 (Yedoma) and 11 (engine) of the specifications, with the ranges for classes dropped,
so that all regions of a position lie in one row.
Part 2 plays the move on values, for any 7 of 10 holders with three corrupt. The engine is ideal but for the masks of the last level:
the player sees the true sums, and the refused ten-bit strings in the one hidden piece of each such mask.
"""
import random
from functools import reduce
from math import ceil, comb, prod

import numpy as np

p, G, MOD = 1021, 523776, (1 << 256) | (1 << 10) | (1 << 5) | (1 << 2) | 1
PARTS = ((1536, 26, 1024 / G, 0), (768, 17, 2**-10, 1), (512, 15, 2**-10, 1))      # places, slots, chance of a near value, distance in an empty slot
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def counts(n, levels):
    levels, b = min(levels, n.bit_length()), 2
    while b**levels <= n: b += 1
    out = [b] * levels
    for i in range(levels):
        if out[i] > 2 and prod(out) // out[i] * (out[i] - 1) > n: out[i] -= 1
    return out


def layout(single):
    """Block counts, and the blocks that masks in K and modulo p fill at the position of check 1."""
    n = {"K": 3 * 58, "P": 128 + 26 * 24 + 17 * 24 + 15 * 16}
    last = {"K": 7, "P": 6 if single else 7}
    least = {r: next(l for l in range(1, 9) if 8**l > n[r]) for r in n}
    ro = max(last[r] + least[r] + 1 for r in n)
    b = {r: counts(n[r], ro - 1 - last[r]) for r in n}
    k, s = (sum(2 * x - 2 for x in b[r]) + 1 for r in "KP")
    return b, (0, 2 * k), (2 * k, 2 * k + ceil(26 * s / 12))


def mul(a, b):
    t, r = [0, a], 0
    for i in range(2, 16): t.append(t[i >> 1] << 1 ^ (a if i & 1 else 0))
    for i in range(252, -1, -4): r = r << 4 ^ t[b >> i & 15]
    for _ in range(2):
        h = r >> 256; r = r & (1 << 256) - 1 ^ h ^ h << 2 ^ h << 5 ^ h << 10
    return r


def inv(a):
    u, v, g, h = a, MOD, 1, 0
    while u != 1:
        j = u.bit_length() - v.bit_length()
        if j < 0: u, v, g, h, j = v, u, h, g, -j
        u ^= v << j; g ^= h << j
    return g


def weights(b, z, memo={}):
    """Lagrange weights at z over the nodes 0 to b - 1."""
    out = []
    for k in range(b):
        if (b, k) not in memo:
            d = 1
            for i in range(b):
                if i != k: d = mul(d, k ^ i)
            memo[b, k] = inv(d)
        x = memo[b, k]
        for i in range(b):
            if i != k: x = mul(x, z ^ i)
        out.append(x)
    return out


def mask(rng, extra):
    """The number n of a slot and the sum of the residues of three leaders and their set."""
    v = [rng.randrange(p) for _ in range(4)]; t = sum(v) + extra
    return (t & 1023) + 3 * (t >> 10) + 3, sum(v) % p


def second_name():
    one = np.ones(p); t = np.convolve(np.convolve(one, one), np.convolve(one, one)); out = []
    for extra in (513, 512):
        hi, all_ = np.zeros(p), np.zeros(p)
        for x, w in enumerate(t):
            n = ((x + extra) & 1023) + 3 * ((x + extra) >> 10) + 3
            all_[n % p] += w; hi[n % p] += w * (n >= p)
        out.append(hi / all_)
    return out


def times(c, s):
    full = np.convolve(c, s); full[:255] -= full[256:]
    return full[:256]


def challenge(rng):
    c = np.zeros(256, dtype=np.int64)
    for i in rng.sample(range(256), 49): c[i] = rng.choice((-1, 1))
    return c


E, PAR = np.arange(-72, 73), np.array([[bin(u & t).count("1") & 1 for t in range(256)] for u in range(256)])
NAME, START = second_name(), (0, 78, 129)
PRIOR = [[comb(n, k) * q**k * (1 - q)**(n - k) for k in range(J + 1)] for n, J, q, _ in PARTS]


def attempt(rng, shifts, shown):
    """One attempt. The reply to each Shift is 729, so row 15 alone is not constant, and the replies to Mark are zeros."""
    pieces = [rng.getrandbits(256) for _ in range(5)]                  # the hidden pieces under G(6), ..., G(10)
    seen = [rng.getrandbits(256) for _ in range(5)] if not shown else pieces
    hits = [(m, 32 * w + 10 * t + 2) for m in range(5) for w in range(8) for t in range(3) if seen[m] >> (32 * w + 10 * t) & 1023 >= p]
    if not hits: return None
    m, at = hits[0]; x, y, v = {174: rng.getrandbits(256)}, [], []
    for i, (n, J, q, empty) in enumerate(PARTS):
        near = sorted(k for k in range(n) if rng.random() < q)[:J]; v.append([])
        for j in range(J):
            A, place = (rng.randrange(1024), near[j]) if j < len(near) else (512, 0)
            num, xi = mask(rng, A + 1 - empty)
            v[i].append((-(xi + 3 + 513 - 2 * empty) + shifts[i][place]) % p)
            if num % 32 < 9: y.append(START[i] + j)
            if j < len(near) and A >= 3 and num >> 5 == 15: x[START[i] + j] = rng.getrandbits(256)
    z = [rng.getrandbits(256) for _ in range(3)]
    l1, l2, l3, ln = weights(5, z[0]), weights(6, z[1]), weights(6, z[2]), weights(6, 6 + m)
    fold = lambda i, last: mul(mul(l1[i // 35], l2[i % 35 // 6]), last[i % 35 % 6])
    total = lambda items, last: reduce(lambda a, b: a ^ b, (mul(w, fold(i, last)) for i, w in items), 0)
    opened, g = total(x.items(), l3), mul(total(x.items(), ln), total([(i, 1) for i in y], ln))
    reply = g ^ pieces[m]                                              # known pieces are taken off
    left = mul(mul(opened, inv(l3[4])), ln[4])                         # the player reads X at this node as if only the last mask stood in it
    return (reply >> at & 255) ^ 255, [[mul(left, fold(START[i] + j, ln)) >> at & 255 for j in range(J)] for i, (_, J, _, _) in enumerate(PARTS)], v


def likelihood(obs, t, v):
    w = []
    for i, (_, J, _, empty) in enumerate(PARTS):
        tail, rows = np.ones((256, len(E))), [None] * (J + 1)
        for j in range(J, -1, -1):
            if j < J:
                r = (empty + E - v[i][j]) % p; two = NAME[empty][r]
                one = (1 - two) * (r % 32 < 9) + two * ((r + p) % 32 < 9)
                tail = tail * (1 - 2 * np.outer(PAR[:, t[i][j]], one))
            rows[j] = tail
        head, out = np.ones(256), 0
        for k in range(J + 1):
            out = out + PRIOR[i][k] * head[:, None] * rows[k]
            if k < J: head = head * (1 - 2 * PAR[:, t[i][k]] * 9 / 32)
        w.append(out)
    both = (w[1][:, :, None] * w[2][:, None, :]).reshape(256, -1)
    return 0.85 * np.clip((w[0] * (1 - 2 * PAR[:, obs])[:, None]).T @ both, 0, None) / 256 + 0.15 / 256


def play(rng, key, shown, most):
    c = challenge(rng); shifts = [np.concatenate([times(c, s) for s in part]) for part in key]
    g = -E**2 / (2 * 49 * 20 / 3); post = g[:, None] + (g[:, None] + g[None, :]).reshape(1, -1); truth = tuple(int(s[0]) for s in shifts)
    for n in range(1, most + 1):
        a = attempt(rng, shifts, shown)
        if a is None: continue
        post = post + np.log(likelihood(*a)); post -= post.max()
        if 1 / np.exp(post).sum() > 0.999: break
    i = int(post.argmax()); found = (int(E[i // len(E)**2]), int(E[i // len(E) % len(E)]), int(E[i % len(E)]))
    return n, found == truth, 1 / np.exp(post).sum() > 0.999


if __name__ == "__main__":
    print("1. The stream of masks at the position of check 1, in blocks")
    one, more = layout(True), layout(False)
    for name, (b, k, s) in (("one attempt", one), ("several attempts", more)): print("%s: counts %s; K fills %d to %d, strings modulo p fill %d to %d" % (name, b, k[0], k[1] - 1, s[0], s[1] - 1))
    check("blocks 46 to 57 are words under one request and strings under the other", (more[2][0], one[1][1]) == (46, 58))
    check("they hold the masks of the values at nodes 6 to 10 of the last level, and the last mask", one[0]["K"] == [5, 6, 6] and 46 // 2 == 8 + 10 + 5)
    print("a string of the five masks is refused in %.0f%% of the attempts" % (100 * (1 - (1 - 3 / 1024)**120)))
    print("\n2. Coefficient 0 of c s in each of the three parts, for one challenge that the coordinator keeps")
    rng = random.Random(1)
    poly = lambda k: [np.array([rng.randrange(-4, 5) for _ in range(256)]) for _ in range(k)]
    key = (poly(6), poly(3), poly(2))
    check("field arithmetic", all(mul(a, inv(a)) == 1 for a in (3, rng.getrandbits(256))))
    runs = [play(rng, key, True, 1500) for _ in range(12)]
    print("attempts until one triple has 99.9% of the mass:", [n for n, _, _ in runs])
    check("this triple is the true one in %d of 12 plays" % sum(ok for _, ok, _ in runs), sum(ok for _, ok, _ in runs) >= 11)
    mean = sum(n for n, _, _ in runs) / 12
    print("mean %.0f, so 256 challenges take about 2^%.1f attempts" % (mean, np.log2(256 * mean)))
    rows = [np.concatenate([c[:1], -c[:0:-1]]) for c in (challenge(rng) for _ in range(256))]
    check("256 challenges give 256 independent equations on a polynomial", np.linalg.matrix_rank(np.array(rows, dtype=float)) == 256)
    runs = [play(rng, key, False, 700) for _ in range(3)]
    check("control: if the strings lie in blocks of their own, no play finds the triple in 700 attempts", not any(ok for _, ok, _ in runs))
    raise SystemExit(1 if bad else 0)
