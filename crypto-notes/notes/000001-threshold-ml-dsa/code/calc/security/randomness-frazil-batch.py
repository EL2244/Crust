"""Frazil under a copy in a batch (security/randomness-seeds.md): two models on values, and what gates add to key generation (proofs/resets-seeds.md section 8).

Run:  python3 randomness-frazil-batch.py   (about two minutes)

Part 1 models Open of a check that folds, at an eighth of the size: each resumption shows 32 sums modulo 2^22 of the left factors, under one mask.
Coefficients are uniform, and no party sends a message. Control: a fresh mask for each view. randomness-frazil-open.py plays the first case at full size.
Part 2 forms the values that Mask shows by the formulas of proofs/frazil.md, among three holders and at full size. The solver is given the nonces and o - E_lo modulo 2^20,
which copies in batches show (code/frazil/tests/copies_batch.rs). Nonces are rounded normal, challenges are uniform among the admitted ones, and no list is played.
The key must sign a new message for the verifier of the package cryptography. Controls: hidden masks, and too few nonces.
Part 3 counts what gates add to key generation. Control: with set-up, Join and Verdict the shape gives the stored rows of the crate in benchmarks/rows, plain and sealed.
"""
import functools
import json
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as M

ok = True


def solve2(a, b):
    """The solution of a x = b modulo 2, or None if it is not unique or does not exist."""
    n = a.shape[1]
    rows = [int.from_bytes(np.packbits(np.append(r, y), bitorder="little").tobytes(), "little") for r, y in zip(a.astype(np.uint8), b.astype(np.uint8))]
    piv = {}
    for r in rows:
        while r:
            low = (r & -r).bit_length() - 1
            if low not in piv: piv[low] = r; break
            r ^= piv[low]
    if n in piv or len(piv) < n: return None
    x = 0
    for i in range(n - 1, -1, -1):
        r = piv[i]; x |= ((r >> n ^ bin(r & x).count("1")) & 1) << i
    return np.array([x >> i & 1 for i in range(n)], dtype=np.int64)


def play(key_left, views, fresh, seed):
    """Unknowns enter at their power of two. Lifted values are known up to a bit, with an odd slope. The key has four bits."""
    g, m, w = np.random.default_rng(seed), 1 << 22, 32
    lifts = [5] * 320 + [6] * (160 + 384) + [7] * 352 + [8] * 352 + [9] * 192 + [10] * 192
    bits = g.integers(0, 2, len(lifts)); s1, s2 = g.integers(-4, 5, 160), g.integers(-4, 5, 192)
    level = np.array(lifts + ([5] * 160 + [6] * 192 if key_left else []))
    value = np.concatenate([bits] + ([s1 + 4, s2 + 4] if key_left else []))
    c = g.integers(0, m, (views + 1, w, len(level))); mask = g.integers(0, m, (views + 1 if fresh else 1, w))
    shown = ((c * (value << level) % m).sum(2) + mask) % m
    a, b = ((c[1:] - c[0]) % m).reshape(views * w, -1), ((shown[1:] - shown[0]) % m).reshape(-1)
    got = np.zeros(len(level), dtype=np.int64)
    for at in range(5, 9 if key_left else 11):
        digit = at - level
        now = np.where((digit == 0) | ((np.arange(len(level)) >= len(lifts)) & (digit >= 0) & (digit < 4)))[0]
        x = solve2(a[:, now] & 1, b >> at & 1)
        if x is None: return False
        got[now] += x << digit[now]; b = (b - (a[:, now] @ x << at)) % m
    return bool((got[len(lifts):len(lifts) + 160] == s1 + 4).all()) if key_left else bool((got == bits).all())


print("1. Open on one slot, a batch of one nonce")
for name, left, n in (("the key in the left factors: s1", True, 28), ("the key in the right factors: the nonce", False, 17)):
    r = [sum(play(left, v, False, s) for s in range(4)) for v in (n - 1, n, n + 1)]; c = sum(play(left, n + 1, True, s) for s in range(4))
    ok &= r[0] == 0 and r[2] == 4 and c == 0
    print("   %s in %d, %d and %d of 4 plays after %d, %d and %d resumptions; control, fresh masks: %d of 4" % (name, *r, n - 1, n, n + 1, c))


def turned(c):
    i = np.arange(256); return c[(i[:, None] - i[None, :]) % 256] * np.where(i[:, None] >= i[None, :], 1, -1)


P, G0 = 60392640 * M.Q + 1, 58520
scaled = lambda x, to, of: (2 * to * int(x) + of) // (2 * of)      # to x / of, rounded


def masks(nonces, lists, known, seed):
    """What Mask shows in row 3: D = <c, u^> + <cc*, g0 Gamma> + r^ modulo P, with a new kit for each value. Gives the public key, t and the view of the solver."""
    g = np.random.default_rng(seed); key = M.Key(g); s = np.concatenate([key.s1, key.s2])
    gamma = sum((1 if l < 5 else 12) * (turned(s[l]).T @ s[l]) for l in range(11))[:128]
    x, hat, view = [], [], []
    for _ in range(nonces):
        x.append(np.concatenate([np.rint(g.normal(0, (8 / 3) ** .5, (5, 256))), 2 * np.rint(g.normal(0, 8 ** .5, (6, 256)))]).astype(np.int64))
        r = g.integers(0, 1 << 17, (3, 256)); e = (sum(turned(s[l]).T @ x[-1][l] for l in range(11)) - r.sum(0)) % (1 << 17)
        hat.append([sum(scaled(v, P, 1 << 17) for v in (*r[:, i], e[i])) % P for i in range(256)])
    while len(view) < nonces * lists:
        c = np.zeros(256, dtype=np.int64); c[g.choice(256, 49, replace=False)] = g.choice([-1, 1], 49)
        cc = turned(c).T @ c
        if (cc[1:128] ** 2).sum() > 1250: continue
        r, v = (list(map(int, g.integers(0, P, 3))) for _ in range(2)); o, low = int(g.integers(1 << 22)), int(g.integers(1 << 15))
        e = (o - low - sum(((a << 22) + b) // P for a, b in zip(r, v))) % (1 << 22)
        d = sum(int(c[i]) * hat[len(view) % nonces][i] for i in np.flatnonzero(c)) + G0 * int(49 * gamma[0] + 2 * cc[1:128] @ gamma[1:]) + sum(r) + scaled(e, P, 1 << 22)
        view.append((x[len(view) % nonces], c, d % P, (o - low) % (1 << 20) if known else 0))
    return key.pk, key.t, view


def squares(view, row):
    """Each value gives <c, u> plus a term in Gamma modulo 2^15. Values near the ends may have wrapped and are left out. Least squares gives the unknowns of row, rounded."""
    a, b = [], []
    for k, (x, c, d, mask) in enumerate(view):
        m = turned(c); v = ((d * (1 << 22) / P - mask) / 32 + 2 ** 14) % 2 ** 15 - 2 ** 14
        if abs(v) < 12000: a.append(np.concatenate([row(k, x, c, m), [49 / 8], (m.T @ c)[1:128] / 4])); b.append(v)
    a = np.array(a)
    return np.rint(np.linalg.solve(a.T @ a + 1e-9 * np.eye(a.shape[1]), a.T @ np.array(b))[:-128]).astype(np.int64)


def alone(pk, t, view, nonces):
    """The unknowns are the coefficients of the key."""
    return squares(view, lambda k, x, c, m: (x @ m).reshape(-1))[:1280].reshape(5, 256)


def with_t(pk, t, view, nonces):
    """The unknowns are those of u for each nonce. With s2 = t - A s1 each u is one equation on s1 in R_q. Unknowns that stay free are set to zero."""
    u = squares(view, lambda k, x, c, m: np.outer(np.arange(nonces) == k % nonces, c).reshape(-1)).reshape(nonces, 256)
    a, x = M.expand_a(pk[:32]), M.ntt(M.conjugate(np.array([view[k][0] for k in range(nonces)])))
    left, right = (x[:, :5] - (x[:, 5:, None] * a % M.Q).sum(1)) % M.Q, (M.ntt(M.conjugate(u)) - (x[:, 5:] * M.ntt(t) % M.Q).sum(1)) % M.Q
    used = min(nonces, 5); s = np.zeros((5, 256), dtype=np.int64)
    for i in range(256): s[:used, i] = M.solve(left[:, :used, i], right[:, i])[0]
    return M.centre(M.intt(s))


def signs(pk, s1):
    """Whether s1 signs a new message under pk, for a stock verifier."""
    g, a, t1, mu = np.random.default_rng(0), M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, b"never approved")
    for _ in range(300):
        y = g.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)); w1 = M.high(M.apply(a, y)); ct, c = M.challenge(mu, w1)
        if sig := M.finish(a, t1, w1, ct, c, y + M.zmul(c, s1)):
            try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, b"never approved"); return True
            except InvalidSignature: return False
    return False


won = lambda solver, nonces, lists, known, plays: sum(signs(run[0], solver(*run, nonces)) for run in (masks(nonces, lists, known, seed) for seed in range(plays)))
r = won(alone, 15, 200, True, 4), won(alone, 15, 200, False, 1); ok &= r == (4, 0)
print("2. 3,000 Masks on 15 known nonces, with no use of t: the key signs in %d of 4 plays; control, hidden masks: %d of 1" % r)
r = won(with_t, 5, 285, True, 4), won(with_t, 5, 285, False, 1), won(with_t, 4, 400, True, 2); ok &= r == (4, 0, 0)
print("   1,425 Masks on 5 known nonces, beside t: the key signs in %d of 4 plays; control, hidden masks: %d of 1; control, 1,600 Masks on 4 nonces: %d of 2" % r)


def keygen(n, f):
    """Places as (round, first sender, senders, bytes), the pieces and Gamma first. Among 2f + 1 the check adds five levels and Open."""
    by, wide, out = (lambda k, bits: -(-k * bits // 8)), 2 * f + 1, []
    piece = lambda c, k: c * (k + 1) // n - c * k // n
    for k in range(n):
        out += [(1, k, wide, by(piece(5632, k), 49)), (2, k, wide, by(piece(5632, k), 49)), (3, k, f + 1, by(piece(2816, k), 49)), (15, k, f + 1, by(piece(1536, k), 23))]
    out += [(3, wide, wide, 784), (1, 0, wide, by(134, 49)), (4, 0, wide, 7), (5, 0, wide, 37), (6, 0, f + 1, 13), (13, 0, wide, 7), (14, 0, f + 1, 32)]
    out += [(r, 5 * (r - 1), wide, by(k, 49)) for r, k in ((2, 42), (3, 18), (4, 6), (7, 188), (8, 92), (9, 44), (10, 20), (11, 12), (12, 4))]
    return out + ([(r, 0, wide, by(6 * k, 49)) for r, k in ((16, 14), (17, 14), (18, 14), (19, 14), (20, 6))] + [(21, 0, f + 1, 37)] if n == wide else [])


def gates(n, f, least):
    """What each holder sends, and what it adds if each round with a panel under least is sealed or widened, whichever costs its worst holder less."""
    places, add = keygen(n, f), [0] * n
    sends = lambda p, j: (j - p[1]) % n < p[2]
    for r in range(2, 22):
        small = [p for p in places if p[0] == r and p[2] < least]
        wider = [sum(p[3] for p in small if not sends(p, j)) for j in range(n)]
        who = [any(sends(p, j) for p in small) for j in range(n)]
        seal = [32 * (sum(who) - who[j]) for j in range(n)]
        add = [x + y for x, y in zip(add, seal if max(wider) > max(seal) else wider)]
    plain = [sum(p[3] for p in places if sends(p, j)) for j in range(n)]
    return plain, max(x + y for x, y in zip(plain, add)) - max(plain)


@functools.cache
def set_up(n, f, slots):
    """Salt, ciphertexts, MACs, and seeds and keys for covers from their makers."""
    sent = [64 + (1568 + 32) * (n - 1)] * n
    held = [tuple(j for j in range(n) if j not in u) for u in combinations(range(n), f)]
    if slots > 1:
        groups = (n - f - 1) // (slots - 1); top = f + groups * (slots - 1) + 1
        held += {tuple(sorted(a + (j,))) for g in range(groups) for a in combinations(range(g, top, groups), slots) for j in range(n) if j not in a}
    for b in held: sent[b[(n * (n - 1) // 2 - sum(b)) % len(b)]] += 32 * (len(b) - 2)
    return sent


def busiest(n, f, slots, sealed):
    """Set-up, salt, Join, rounds and Verdict on three rings. In the sealed form of specs/frazil.md section 11 pieces and Gamma are sealed from round 2 on, and all send the rest."""
    places, sends = keygen(n, f), lambda p, j: (j - p[1]) % n < p[2]
    sent = [x + 64 + (32 + 101) * (n - 1) for x in set_up(n, f, slots)]
    for j in range(n):
        sent[j] += sum(p[3] for i, p in enumerate(places) if sends(p, j) or sealed and i > 4 * n)
        for r in (2, 3, 15) * sealed: sent[j] += 32 * sum(any(sends(p, l) for p in places[:4 * n + 1] if p[0] == r and p[2] < n) for l in range(n) if l != j)
    return max(sent)


def stored(name):
    rows = map(json.loads, (Path(__file__).resolve().parents[3] / "benchmarks" / "rows" / name).read_text().splitlines())
    return {(r["setting"]["n"], r["setting"]["f"], r["setting"]["slots"]): r["value"] for r in rows if r["what"] == "bytes-keygen" and "degree" not in r["setting"]}


TIGHT, SPARE = [(n, n // 2, 1) for n in (3, 5, 9, 13, 17)], [(n, n // 3, n // 3 + 1) for n in (4, 7, 10, 13, 19, 25)]
plain, sealed = stored("frazil.jsonl"), stored("frazil-sealed.jsonl")
same = [busiest(*x, False) == plain[x] for x in TIGHT + SPARE if x in plain], [busiest(*x, True) == sealed[x] for x in TIGHT + SPARE]; ok &= all(same[0] + same[1])
print("3. Key generation. Control, the stored bytes of the crate: %d of %d plain rows and %d of %d sealed ones are met" % (sum(same[0]), len(same[0]), sum(same[1]), len(same[1])))
adds = lambda rows, by: ", ".join("%d at %d" % (by(*x), x[0]) for x in rows)
built, each = lambda *x: busiest(*x, True) - busiest(*x, False), lambda n, f, k: gates(n, f, n)[1]
print("   bytes that the busiest holder adds by the specified rule, N = 2f + 1:", adds(TIGHT, built), "| N = 3f + 1:", adds(SPARE, built))
print("   by the smaller addition in each round, with the set-up left out, N = 2f + 1:", adds(TIGHT, each), "| N = 3f + 1:", adds(SPARE, each))
print("   the same for panels of f + 1 alone, N = 3f + 1:", adds(SPARE, lambda n, f, k: gates(n, f, f + 2)[1]))
sys.exit(0 if ok else 1)
