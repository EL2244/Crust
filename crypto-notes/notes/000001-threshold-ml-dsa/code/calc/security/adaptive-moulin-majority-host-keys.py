#!/usr/bin/env python3
"""Lasting KEM keys open a recorded resharing or key generation of majority Moulin, or a resharing of helped Moulin, with no stored share.

Run:  python3 adaptive-moulin-majority-host-keys.py      (needs numpy; a few minutes)
Expected: each control and each line on "other sets" ends in "nothing", and each further line in "key".

The script plays the steps that matter at full size: pairwise keys from two ciphertexts, run keys, the deal of the
masks modulo P (Algorithm 1) and the public difference of key and masks (Algorithm 14 step 4, or Keep in Algorithm 4 step 3).
The key has ML-DSA-65's shape and distribution. Hashed ElGamal stands in for ML-KEM: the attack uses only that a
decapsulation key opens a recorded ciphertext. The attacker gets the messages, t, A and some decapsulation keys.
Each line counts the relations that the attacker forms and those that a judge finds true. With too few keys no dealer has
f + 1 open links, so no polynomial is fixed and there is no relation. Under new keys the relations are false.
Where there are under 1,280 relations, the attacker lists small values. A relation on a group takes at most 8 prod (1 + u) + 1
values, over the unread dealers u, and at most P. So with one relation a group (f + 1 keys in a resharing) the unread dealers
must have high indices. The attacker reads the lowest dealers, and as coordinator it also names the dealers, which it needs at
7 of 10. The lines on other sets show where this listing fails. With two relations a group both extreme sets serve.
"""
import hashlib, itertools, random
from math import log2, prod
import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
GP, GEN = 2**127 - 1, 43
rnd = random.Random(1)


def xof(*parts, n=64): return hashlib.shake_256(repr(parts).encode()).digest(n)
def keygen(): return (lambda dk: (pow(GEN, dk, GP), dk))(rnd.randrange(GP - 1))
def encaps(ek): return (lambda r: (pow(GEN, r, GP), xof(pow(ek, r, GP))))(rnd.randrange(GP - 1))
def decaps(dk, ct): return xof(pow(ct, dk, GP))
def run_key(i, j, kij, kji): return xof("run", bytes(a ^ b for a, b in zip(xof("pair", kij, i, j), xof("pair", kji, j, i))))


def stream(label, key, i, j, count):
    data = xof(label, key, i, j, n=8 * count)
    return [int.from_bytes(data[8 * g:8 * g + 8], "little") % P for g in range(count)]


def lag(points, x):
    out = []
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = w * (x - b) * pow(a - b, -1, P) % P
        out.append(w)
    return out


def mix(ws, vectors): return [sum(w * v for w, v in zip(ws, column)) % P for column in zip(*vectors)]


polys = np.array([[rnd.randrange(q) for _ in range(256)] for _ in range(30)], dtype=np.int64).reshape(6, 5, 256)
A = np.zeros((1536, 1280), dtype=np.int64)
for r, c, k in itertools.product(range(6), range(5), range(256)):
    A[256 * r:256 * r + 256, 256 * c + k] = np.concatenate([(-polys[r, c, 256 - k:]) % q, polys[r, c, :256 - k]])
s = np.array([rnd.randrange(-4, 5) for _ in range(2816)], dtype=np.int64)
t = (A @ s[:1280] + s[1280:]) % q


def record(dealers, receivers, f, old_keys, new_keys, same_place):
    """Dealers are ("old", i) and receivers ("new", j). In key generation a party has one place and no link to itself."""
    width = len(dealers) - f
    count, tape, total = -(-2816 // width), {"ct": {}, "entry": {}}, {}
    for k, i in enumerate(dealers):
        ring = dealers if same_place else receivers
        seeded = [ring[(k + 1 + a) % len(ring)] for a in range(f + 1)]
        keys = {}
        for j in receivers:
            if not (same_place and i == j):
                (c1, kij), (c2, kji) = encaps(new_keys[j][0]), encaps(old_keys[i][0])
                tape["ct"][i, j], keys[j] = (c1, c2), run_key(i, j, kij, kji)
        values = [stream("point", keys[j], i, j, count) for j in seeded]
        for j in set(keys) - set(seeded):
            tape["entry"][i, j] = [(a + b) % P for a, b in zip(mix(lag(seeded, j), values), stream("pad", keys[j], i, j, count))]
        total[i] = mix(lag(seeded, 0), values)
    masks = [sum(pow(i, h, P) * total[i][g] for i in dealers) % P for g in range(count) for h in range(width)]
    tape.update(d=[(int(a) - m) % P for a, m in zip(s, masks)], dealers=dealers, f=f, width=width, count=count)
    return tape


def relations(tape, dks):
    """Rows (a, g, v) with sum_h a[h] s[width g + h] = v over the integers."""
    f, width, count, total = tape["f"], tape["width"], tape["count"], {}
    for i in (i for i in dks if i in tape["dealers"]):
        js = [j for j in dks if (i, j) in tape["ct"]][:f + 1]
        if len(js) == f + 1:
            points = []
            for j in js:
                key = run_key(i, j, decaps(dks[j], tape["ct"][i, j][0]), decaps(dks[i], tape["ct"][i, j][1]))
                entry = tape["entry"].get((i, j))
                points.append([(a - b) % P for a, b in zip(entry, stream("pad", key, i, j, count))] if entry else stream("point", key, i, j, count))
            total[i] = mix(lag(js, 0), points)
    base = [1]
    for u in (i for i in tape["dealers"] if i not in total):
        base = [x - u * y for x, y in zip([0] + base, base + [0])]
    rows = []
    for e in range(width - len(base) + 1):
        a = [0] * e + base + [0] * (width - len(base) - e)
        at = {i: sum(c * i**h for h, c in enumerate(a)) for i in total}
        for g in range(2816 // width):
            v = (sum(at[i] * total[i][g] for i in total) + sum(c * tape["d"][width * g + h] for h, c in enumerate(a))) % P
            rows.append((a, g, v - P if v > P // 2 else v))
    return rows


def listed(rows, width):
    """The groups in which one vector with entries in [-4, 4] meets the first two relations (meet in the middle)."""
    groups, h, out = 2816 // width, width // 2, []
    if len(rows) > groups:      # a second relation joins the first under a factor that keeps both apart
        B = 8 * sum(map(abs, rows[0][0])) + 1
        rows = [([x + B * y for x, y in zip(a, b)], g, v + B * w) for (a, g, v), (b, _, w) in zip(rows, rows[groups:2 * groups])]
    a = rows[0][0]
    left, right = (np.array(list(itertools.product(range(-4, 5), repeat=n))) for n in (h, width - h))
    sl, sr = left @ np.array(a[:h]), right @ np.array(a[h:])
    order = np.argsort(sr)
    for _, g, v in rows:
        if abs(v) <= 4 * sum(map(abs, a)):
            lo, hi = np.searchsorted(sr[order], v - sl, "left"), np.searchsorted(sr[order], v - sl, "right")
            if (hi - lo).sum() == 1:
                k = np.nonzero(hi - lo)[0][0]
                out += [([width * g + r], [1], int(x)) for r, x in enumerate([*left[k], *right[order[lo[k]]]])]
    return out


def solve(equations):
    """Linear algebra mod q in s1, with s2 = t - A s1."""
    M = np.zeros((len(equations), 1281), dtype=np.int64)
    for k, (places, factors, v) in enumerate(equations):
        M[k, 1280] = v % q
        for i, c in zip(places, factors):
            if i < 1280:
                M[k, i] = (M[k, i] + c) % q
            else:
                M[k] = (M[k] - c % q * np.append(A[i - 1280], t[i - 1280])) % q
    for c in range(1280):
        found = np.nonzero(M[c:, c])[0]
        if len(found) == 0:
            return None
        M[[c, c + found[0]]] = M[[c + found[0], c]]
        M[c] = M[c] * pow(int(M[c, c]), -1, q) % q
        rows = c + 1 + np.nonzero(M[c + 1:, c])[0]
        M[rows, c:] = (M[rows, c:] - M[rows, c][:, None] * M[c, c:]) % q
    if M[1280:, 1280].any():
        return None
    x = M[:1280, 1280].copy()
    for c in range(1279, 0, -1):
        x[:c] = (x[:c] - M[:c, c] * x[c]) % q
    return (x + q // 2) % q - q // 2


def attack(name, tape, dks):
    rows, width = relations(tape, dks), tape["width"]
    values = listed(rows, width) if rows and len(rows) < 1280 else []
    fixed = {places[0] // width for places, _, _ in values}
    equations = [(range(width * g, width * g + width), a, v) for a, g, v in rows if g not in fixed] + values
    found = solve(equations[:1600]) if len(equations) >= 1280 else None
    true = sum(sum(c * int(x) for c, x in zip(a, s[width * g:])) == v for a, g, v in rows)
    print(f"  {name}: {len(rows)} relations, {true} true, {len(values)} values listed: {'key' if found is not None and (found == s[:1280]).all() else 'nothing'}", flush=True)


for T, N in ((3, 5), (7, 10), (17, 25), (67, 100)):
    f, keys, fresh = (T - 1) // 2, {i: keygen() for i in range(1, N + 1)}, {i: keygen() for i in range(1, N + 1)}
    S, everyone = list(range(N - T + 1, N + 1)), list(range(1, N + 1))
    some = lambda n, parties=S: {i: keys[i][1] for i in parties[:n]}
    print(f"{T} of {N}, f = {f}: resharing to the same parties, from parties {S[0]} to {S[-1]}")
    tape = record(S, everyone, f, keys, keys, False)
    if f <= 8:
        attack(f"f + 1 = {f + 1} keys", tape, some(f + 1))
    if f > 1:
        attack(f"2f = {2 * f} keys", tape, some(2 * f))
    if 1 < f <= 8:
        low = everyone[:T] if f == 3 else everyone[T - 1::-1]
        attack(f"other sets, from parties 1 to {T}, keys {min(low[:f + 1])} to {max(low[:f + 1])}", record(everyone[:T], everyone, f, keys, keys, False), some(f + 1, low))
    attack(f"control, f = {f} keys", tape, some(f))
    attack("control, new keys for the new committee and 2f old keys", record(S, everyone, f, keys, fresh, False), some(2 * f))
    if 1 < f <= 8:
        print(f"{T} of {N}: key generation")
        tape, D = record(everyone[:2 * f + 1], everyone, f, keys, keys, True), everyone[:2 * f + 1]
        attack(f"f + 2 = {f + 2} keys of dealers, 1 to {f + 2}", tape, some(f + 2, D))
        if f == 8:
            attack("10 keys of dealers, 8 to 17", tape, some(10, D[::-1]))
            attack("13 keys of dealers, 5 to 17, by linear algebra alone", tape, some(13, D[::-1]))
        attack(f"control, f + 1 = {f + 1} keys of dealers", tape, some(f + 1, D))
print("log2 of the candidates for a group, and of the values of one relation with the f highest of N or of T dealers unread")
for T, N in ((7, 10), (17, 25), (25, 37), (27, 40), (67, 100)):
    f = (T - 1) // 2
    room = lambda top: log2(min(P, 8 * prod(range(top - f + 2, top + 2)) + 1))
    print(f"  {T} of {N}: {(f + 1) * log2(9):.1f}; {room(N):.1f}, {room(T):.1f}")
for T, N, f in ((3, 5, 2), (17, 25, 12)):      # Algorithm 5 of specs/moulin-helped.md deals its masks in the same way
    keys, fresh = {i: keygen() for i in range(1, N + 1)}, {i: keygen() for i in range(1, N + 1)}
    S, everyone = list(range(N - T + 1, N + 1)), list(range(1, N + 1))
    some = lambda n: {i: keys[i][1] for i in S[:n]}
    print(f"helped Moulin, {T} of {N}, f = {f}: resharing to the same parties, from parties {S[0]} to {S[-1]}")
    tape = record(S, everyone, f, keys, keys, False)
    attack(f"f + 1 = {f + 1} keys", tape, some(f + 1))
    if f == 12:
        attack("other sets, from parties 1 to 17, keys 5 to 17", record(everyone[:T], everyone, f, keys, keys, False), {i: keys[i][1] for i in range(5, 18)})
    attack(f"control, f = {f} keys", tape, some(f))
    attack(f"control, new keys for the new committee and all {T} old keys of dealers", record(S, everyone, f, keys, fresh, False), some(T))
