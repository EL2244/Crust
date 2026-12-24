"""Light signers of Verglas: a share cut to three of its five residues shows exact equations on the FHE key.

Run: python3 attacks-verglas-cut-share.py   (three to five minutes on four cores, 2 GB)
Models: the step of _verglas_gate.py, for 3 of 5, with a sound proof of the evaluation, so all ciphertexts are true.
The rule that is dropped, "whole share": stored shares, of sk and of each Delta_h sk, keep their residues modulo all
five primes. Without it the product with a share runs over three primes, and the residues modulo the other two stay
those of the public factor. All honest signers of the set must hold cut shares, and no attempt signs on them.
Move, by the coordinator and one corrupt signer beside two honest ones. The corrupt signer chose the MAC key Y^0, so
lanes 1 to 20 of its tag hold no plaintext. It adds its own part on the first three primes and cancels the public
values on the last two. Lane l then shows the fraction (e_l g mod Q1) / Q1 to about 2^-43, where e_l is the error of
the public ciphertext (b, a) at coefficient l, Q1 is the product of three primes and g the inverse of the other two.
A closest vector in two dimensions gives e_l, and b_l + (a sk)_l = e_l is an exact equation on sk. Elimination modulo
one prime gives sk from 16,384 of them. With sk the adversary decrypts x and u of eleven public attempts, solves for
s1 and signs a fresh message.
Controls: whole shares; one honest signer with whole shares; a MAC key that the dealer drew.
"""
import math
from concurrent.futures import ThreadPoolExecutor

import numpy as np

import _mldsa65 as ml
from _verglas_gate import *

SIGNERS, CORRUPT = [1, 2, 3], 3
Q1 = math.prod(PRIMES[:3])
G = pow(BIG // Q1, -1, Q1)
NOISE, BOUND = 20, 2**25  # bounds on the signers' noise in units of the wire, and on the error


def reduced_basis():
    """Gauss reduction of the lattice of (e w, WIRE (e g - k Q1)), where w balances the two bounds."""
    w = NOISE * Q1 // BOUND
    u, v = (w, WIRE * G), (0, WIRE * Q1)
    dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
    while True:
        u, v = sorted((u, v), key=lambda a: dot(a, a))
        k = (2 * dot(u, v) + dot(u, u)) // (2 * dot(u, u))
        if k == 0:
            return w, u, v
        v = (v[0] - k * u[0], v[1] - k * u[1])


W, U, V = reduced_basis()


def error_from(seen):
    """All e within the bound whose fraction lies within the noise of the value seen."""
    det, target = U[0] * V[1] - U[1] * V[0], seen * Q1
    i, j = round(-target * V[0] / det), round(target * U[0] / det)
    near = [((i + a) * U[0] + (j + b) * V[0], (i + a) * U[1] + (j + b) * V[1]) for a in range(-3, 4) for b in range(-3, 4)]
    return [x // W for x, y in near if abs(x // W) <= BOUND and abs(y - target) <= NOISE * Q1]


def equations(world, honest, secret, cut, count):
    """Asks for answers. Gives rows and right sides modulo the first prime, and the errors that the adversary read."""
    p, rows, read = PRIMES[0], np.zeros((count * 20, RING + 1), dtype=np.int32), []
    for n in range(count):
        attempt, at = world.attempt(), SIGNERS.index(CORRUPT) * LANES
        sums = [sum(col) for col in zip(*(party.answer(SIGNERS, attempt["number"])[at:at + LANES] for party in honest))]
        b, a = scalar_ciphertext(world.record, attempt)
        own = (a * weight(CORRUPT, SIGNERS) % COL * secret["tags"][CORRUPT] + b * ntt(np.pad(secret["delta"], (0, RING - LANES)))) % COL
        own[3:] = (-a * sum(weight(i, SIGNERS) for i in cut) % COL)[3:]
        masks = mask(CORRUPT, secret["pairs"], SIGNERS, digest(b, a), len(SIGNERS) * LANES + 1)[at:at + LANES]
        a0, b0 = intt(a)[0], intt(b)[0]
        turned = np.concatenate([a0[::-1], p - a0[::-1]])
        for lane, (total, x, m) in list(enumerate(zip(sums, crt(intt(own)[:, :LANES]), masks)))[1:]:
            found = error_from((total + (x + m) % BIG * WIRE // BIG) % WIRE)
            read.append((b, a, lane, found) if n < 10 else (None, None, lane, found))
            rows[20 * n + lane - 1, :RING] = turned[RING - 1 - lane:2 * RING - 1 - lane]
            rows[20 * n + lane - 1, RING] = ((found[0] if len(found) == 1 else 0) - b0[lane]) % p
    return rows, read


def product(a, b, p):
    """a b modulo p below 2^28, by two products in floating point that stay exact below 2^53."""
    a, high = a.astype(np.float64) - p * (a > p // 2), (b >> 14).astype(np.float64)
    cut = lambda x: x - p * np.floor(x / p)
    return cut(cut(a @ high) * 2**14 + a @ (b & 16383).astype(np.float64)).astype(np.int64) % p


def invert(m, p):
    n = len(m)
    if n == 1:
        return np.array([[pow(int(m[0, 0]), -1, p)]])
    h = n // 2
    first = invert(m[:h, :h], p)
    side, below = product(first, m[:h, h:], p), product(m[h:, :h], first, p)
    last = invert((m[h:, h:] - product(m[h:, :h], side, p)) % p, p)
    corner = -product(side, last, p) % p
    return np.block([[(first - product(corner, below, p)) % p, corner], [-product(last, below, p) % p, last]])


def solve_large(m, p, block=1024, strip=256):
    """Solves the first RING rows in place, by blocks. The last column is the right side."""
    for k in range(0, RING, block):
        top = product(invert(m[k:k + block, k:k + block].astype(np.int64), p), m[k:k + block, k + block:].astype(np.int64), p)
        m[k:k + block, k + block:] = top

        def clear(r):
            m[r:r + strip, k + block:] = (m[r:r + strip, k + block:] - product(m[r:r + strip, k:k + block], top, p)) % p
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(clear, range(k + block, RING, strip)))
    x = np.zeros((RING, 1), dtype=np.int64)
    for k in range(RING - block, -1, -block):
        known = sum(product(m[k:k + block, j:j + block], x[j:j + block], p) for j in range(k + block, RING, block))
        x[k:k + block] = (m[k:k + block, RING:] - known) % p
    return ml.centre(x[:, 0], p)


def true_errors(world, read):
    """The judge: how many of the values read are the error of the ciphertext at that coefficient."""
    right = 0
    for b, a, lane, found in read[:200]:
        e = crt(intt((b + a * world.sk_hat) % COL)[:, lane:lane + 1])[0]
        right += found == [e if e < BIG // 2 else e - BIG]
    return right


def start(cut, chosen=True):
    world = World(1, 3, 5, chosen_delta={CORRUPT: np.eye(LANES, dtype=np.int64)[0]} if chosen else None)
    honest = [Signer(world.deal(i), world.evaluation, np.random.default_rng([2, i]), ("whole share",) if i in cut else ()) for i in (1, 2)]
    for party in honest:
        party.load(world.record)
    return world, honest, world.deal(CORRUPT), cut


assert honest_run_opens(7, 3, 5) and not honest_run_opens(7, 3, 5, ("whole share",))
for text, how in (("whole shares", ((),)), ("one signer with whole shares", ((1,),)), ("cut shares, a MAC key from the dealer", ((1, 2), False))):
    world, *parties = start(*how)
    rows, read = equations(world, *parties, 10)
    ml.report("control", f"{text}, 10 requests: {true_errors(world, read)} of {len(read)} lanes give the true error; an exact equation", true_errors(world, read) > 0)
world, *parties = start((1, 2))
count = -(-RING // 20)
rows, read = equations(world, *parties, count)
print(f"cut shares, {count} requests: {sum(len(r[3]) == 1 for r in read)} of {len(read)} lanes give one value; of the first 200, {true_errors(world, read)} give the true error")
spare = rows[RING:].astype(object)
sk = solve_large(rows, PRIMES[0])
print(f"{int((sk == world.sk).sum())} of {RING} coefficients of sk right; {int(((spare[:, :RING] @ sk - spare[:, RING]) % PRIMES[0] == 0).sum())} of {len(spare)} spare equations hold")
s1 = signing_key(sk, [world.attempt(with_nonce=True) for _ in range(11)])
ml.report("event", f"cut shares, {count} requests: sk, then s1 and a forgery", (sk == world.sk).all() and ml.forges(world.key.pk, s1, np.random.default_rng(5)))
