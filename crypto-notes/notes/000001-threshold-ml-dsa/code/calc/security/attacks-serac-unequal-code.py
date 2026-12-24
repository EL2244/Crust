"""Serac (proofs/serac.md, limit 5): what follows if one honest signer computes a rounding in another way.

Run:  python3 attacks-serac-unequal-code.py   (about three minutes)

Part 1 plays Mask and Release of the second kind among five signers, two of them corrupt, on pieces from seeds for all sets of two.
Top and low part are true, so their keys open and are left out. The number T is drawn from its law, and the cells of a kit are dealt.
Part 2 computes, for honest signers that round the centre of their noise, the releases after which the bound passes the printed loss.
"""
import hashlib
import importlib
import sys
from itertools import combinations
from math import log, log2
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import numba  # noqa: F401
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
ring = importlib.import_module("_names_serac_group")

q, S, good = 8380417, (1, 2, 3, 4, 5), []
P, LEVEL, CIRCLE = 330 * 2**17 * q + 1, 9.05 / 51.83, 2**17 / (9 * 480 * q / 2**17)      # the level in circles, and the circle in nats
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(bool(ok))
def flow(n, *a): return hashlib.shake_256(repr(a).encode()).digest(n)


class Prime:
    size = 6
    add, sub, mul, inv = (lambda a, b: (a + b) % P), (lambda a, b: (a - b) % P), (lambda a, b: a * b % P), (lambda a: pow(a, -1, P))
    def draw(*a): b = flow(96, *a); return np.array([int.from_bytes(b[i:i + 16], "little") % P for i in range(0, 96, 16)], object)
class Eight:
    """GF(8). Vectors of 85 elements stand for the field of the keys."""
    size, T = 85, np.array([[(lambda x: x ^ (22 * (x >> 4 & 1)) ^ (11 * ((x ^ 22 * (x >> 4 & 1)) >> 3 & 1)))((a * (b & 1)) ^ (a * (b & 2)) ^ (a * (b & 4))) for b in range(8)] for a in range(8)], np.uint8)
    add = sub = lambda a, b: a ^ b
    def mul(a, b): return Eight.T[a, b]
    def inv(a): return int(np.flatnonzero(Eight.T[a] == 1)[0])
    def draw(*a): return np.frombuffer(flow(85, *a), np.uint8) & 7
def weight(F, at, j, others):
    """The value at the point at of the polynomial that is 1 at j and 0 at the others."""
    out = 1
    for l in others: out = int(F.mul(out, F.mul(F.sub(at, l), F.inv(F.sub(j, l)))))
    return out
phi, lag = (lambda F, U, j: weight(F, j, 0, U)), (lambda F, j: weight(F, 0, j, set(S) - {j}))
def total(F, xs):
    out = 0
    for x in xs: out = F.add(out, x)
    return out
def point(F, seeds, j, get, without=0): return total(F, (F.mul(phi(F, U, j), get(k)) for U, k in seeds.items() if j not in U and without not in U))
first = lambda D: -(-64 * (D + int(LEVEL * P)) // P)
half = lambda r, up: 330 * q * r + (r >= 2**16 if up else r > 2**16)      # P r / 2^17, with the tie at r = 2^16 up or down
masks = lambda seed, n: np.random.default_rng([seed, n]).integers(0, 2**17, 49)      # pieces of r at the 49 places of the challenge


def release(j, seeds, pair, view, D, own, cells, z):
    """The honest code of a signer: two values toward each keeper, and the response."""
    def pad(F, *label): return total(F, (F.draw(pair[min(j, l), max(j, l)], view, label) if j < l else F.sub(0, F.draw(pair[min(j, l), max(j, l)], view, label)) for l in S if l != j))
    wire, out = {Prime: (own - D) % P, Eight: total(Eight, [1] + [cells[(first(D) + i) % 64] for i in range(33)])}, {}
    for i in S[:3]:
        for F in wire:
            key, blind = point(F, seeds, j, lambda k: F.draw(k, view, "key", i), i), point(F, seeds, j, lambda k: F.draw(k, view, "blind", i))
            out[i, F] = F.add(F.mul(lag(F, j), F.add(key, F.mul(wire[F], blind))), pad(F, i))
    z = Prime.add(z, pad(Prime, "response"))
    if j in S[:3]:
        keys = [total(F, (F.draw(k, view, "key", j) for U, k in seeds.items() if j not in U)).tolist() for F in wire]
        for i in S[:3]: out[i, Eight] = out[i, Eight] ^ Eight.draw("wrap", view, j, i, keys[0])
        z = Prime.add(z, Prime.draw("lock", view, j, keys))
    return out, z


def play(rng, C, A, unequal):
    """The cheaters wait for a tie in a piece that signer A holds and they know, and the coordinator then reports a false D."""
    seeds, pair = {U: int(rng.integers(2**62)) for U in combinations(S, 2)}, {x: int(rng.integers(2**62)) for x in combinations(S, 2)}
    known, c = {U: k for U, k in seeds.items() if U != C}, 1 - 2 * rng.integers(0, 2, 49)
    n, err = 0, 0
    while not err: n += 1; err = -sum(phi(Prime, U, A) * int(c @ (masks(k, n) == 2**16)) for U, k in known.items() if A not in U) % P
    size, kit = (647 / 30690)**2, lambda k: int(Prime.draw(k, "kit", n)[0])      # the squared shift of a mean key, in steps
    T = int((rng.normal(0, 3 * size**.5) + size / 2) / 9 / CIRCLE * P) % P; rest = T - sum(int(a) * half(int(r), True) for k in seeds.values() for a, r in zip(c, masks(k, n)))
    own = {j: (rest + point(Prime, seeds, j, lambda k: sum(int(a) * half(int(r), j != A or not unequal) for a, r in zip(c, masks(k, n))) + kit(k))) % P for j in S}
    coin = rng.exponential() / CIRCLE; coin = coin if coin < .5 else .5 + rng.random() / 4096
    cell = int(64 * ((sum(map(kit, seeds.values())) % P / P + coin) % 1)); true = (T + sum(map(kit, seeds.values()))) % P
    slope = rng.integers(0, 8, (2, 64)); cells = {j: [int(i == cell) ^ int(Eight.mul(j, slope[0, i] ^ Eight.mul(j, slope[1, i]))) for i in range(64)] for j in S}
    z = {j: Prime.draw("z", seeds[C], j) for j in S}
    shown = total(Prime, (lag(Prime, j) * own[j] for j in S))      # the sum at Mask
    guess = (shown - lag(Prime, A) * err) % P; D = (guess + lag(Prime, A) * phi(Prime, C, A) * err) % P; view = (n, D)
    sent = {j: release(j, {U: k for U, k in seeds.items() if j not in U}, pair, view, D, own[j], cells[j], z[j]) for j in S}
    keys = {}
    for i in S[:3]:
        blind = lambda k: Prime.draw(k, view, "blind", i); seen = total(Prime, (sent[j][0][i, Prime] for j in S))
        keys[i] = (seen - (guess - D) * total(Prime, map(blind, known.values())) - lag(Prime, A) * err * point(Prime, known, A, blind)) % P
    last = {i: total(Eight, [sent[j][0][i, Eight] for j in S] + [Eight.draw("wrap", view, j, i, keys[j].tolist()) for j in S[:3]]) for i in S[:3]}
    got = (total(Prime, (sent[j][1] for j in S)) - total(Prime, (Prime.draw("lock", view, i, [keys[i].tolist(), last[i].tolist()]) for i in S[:3]))) % P
    passes = lambda x: (cell - first(x)) % 64 < 33
    return n, D != true, passes(true), passes(D), bool((got == total(Prime, z.values())).all())


for unequal, text in ((True, "one honest signer breaks the tie downward"), (False, "control, one rule at all signers")):
    rng = np.random.default_rng(1); runs = [play(rng, C, A, unequal) for C in combinations(S, 2) for A in S if A not in C for _ in range(24)]
    false = [x for x in runs if x[1]]; due, opened, refused = sum(x[3] for x in false), sum(x[4] for x in false), sum(x[4] and not x[2] for x in false)
    check("1. %s: a tie in a piece after %d tests in the mean; %d of %d reports are false; %d pass on the false D, and %d locks open, among them %d of the %d responses that the test refuses" % (
        text, np.mean([x[0] for x in runs]), len(false), len(runs), due, opened, refused, sum(not x[2] for x in false)), (due - 4 < opened <= due and refused > 0) if unequal else opened == 0 < due)


def spread(k, slopes, offsets):
    """The mean square of the score of the longest shift. A signer that rounds has a share of k x with this slope in x, at these offsets."""
    x, z, step, out = np.arange(-28, 29), np.arange(-360, 361) / 8, k * q / 2**17, []
    p, var = np.exp(-x**2 / 18), 1.7 + 32 * 1183**2 / step**2
    for at in offsets:
        parts = [q * (k * (int(o) + s * x) % 2**17) % 2**17 / 2**17 for o, s in zip(at, slopes)]; centre = x + sum(np.rint(v) - v for v in parts) / step
        g = p * np.exp(-(z[:, None] - centre)**2 / (2 * var)); mass = g.sum(1); out.append(mass @ ((g * (-x / 9 + (z[:, None] - centre) / var)).sum(1) / mass)**2 / mass.sum())
    return np.mean(out) * (843 / step)**2
def loss(n, chi):
    """The bound of the theorem for n releases at an advantage of 2^-128, with the constants of Lemma 4 and a term for this spread."""
    return min(1.01 * n * (2 * a * 2**-81.5 + 2**-68.7 + a * 2**-83 * (1 + .92 / .16) + (a - 1) * chi) / log(2) + 128 / a for a in range(2, 1025, 2))
void, some = lambda chi: next(e / 4 for e in range(80, 264) if loss(2.**(e / 4), chi) > .31), lambda n, h: rng.integers(0, 2**17, (n, h))
got = [void(spread(k, [1], np.arange(4096)[:, None])) for k in (320, 384, 480)]
check("2. a lone honest signer at the scales 320, 384 and 480, over all offsets: the loss passes 0.31 bit by 2^%g, 2^%g and 2^%g releases" % tuple(got), 36 < min(got) and max(got) < 40)
for f in (4, 8):
    T, one, every = tuple(range(1, 2 * f + 2)), [], []
    for _ in range(12):
        C = tuple(sorted(rng.choice(T, f, replace=False).tolist())); slopes = [int(ring.RR.mul(ring.lag(ring.RR, 0, j, T), ring.lag(ring.RR, j, 0, (0,) + C))[0]) for j in T if j not in C]
        one += [spread(480, [s], some(40, 1)) for s in slopes]; every.append(spread(480, slopes, some(200, len(slopes))))
    got = void(np.mean(one)), void(np.mean(every)), void(max(every))
    check("   %d signers with %d corrupt, on weights in the Galois ring and 12 corrupt sets: by 2^%g if one honest signer rounds, and by 2^%g if all do (2^%g on the worst set)" % (len(T), f, *got), 30 < got[2] <= got[1] <= got[0] < 37)
check("   control, exact centres: the spread lies under 2^-70, and the loss at 2^65 releases is %.3f bit" % loss(2.**65, 0), spread(480, [], [[]]) < 2**-70 and loss(2.**65, 0) < .31)
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
