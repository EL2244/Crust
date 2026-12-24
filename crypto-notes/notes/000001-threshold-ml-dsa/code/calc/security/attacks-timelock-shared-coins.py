"""A timelock whose slots share the coins of ML-KEM-768 opens at once to three crafted keys (proofs/seed-forms.md, Shared coins).

Run: python3 attacks-timelock-shared-coins.py
The idea: 25 parties announce keys t_i under one matrix A. A sender shares its message key at threshold 17 and puts share i
in slot i. All slots share the coins r and the first part u = A^T r + e1, and each keeps its second part
v_i = <t_i, r> + e2 + the share, in 128 bytes. The message should open once 17 parties have released their secrets.
The rule that this drops: each slot has coins of its own.
The move: three of the 8 corrupt parties announce t = 333 in coordinate j and 0 elsewhere, for j = 0, 1, 2. The second
part of such a slot is 333 r_j plus 1665 times a bit plus an error of at most 106, so r_j is read off. With r the
adversary takes <t_i, r> off each honest slot and reads all shares, before any release.
Real: K-PKE of FIPS 203, which is checked against pyca/cryptography, and the input check on keys.
Ideal: the common seed of A, and releases, which are taken as true.
Controls: coins for each slot, and shared coins beside well-formed keys.
"""
import hashlib
import random

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mlkem import MLKEM768PrivateKey, MLKEM768PublicKey

from _mldsa65 import lagrange, pack, report, unpack

Q, K, PARTIES, T, FIELD = 3329, 3, 25, 17, 2 ** 255 - 19
ROOTS = [pow(17, 2 * int(f"{i:07b}"[::-1], 2) + 1, Q) for i in range(128)]
FORWARD = np.array([[pow(g, j, Q) for j in range(128)] for g in ROOTS])
BACK = np.array([[pow(g, -j, Q) * pow(128, -1, Q) % Q for g in ROOTS] for j in range(128)])


def transform(a, table):
    out = np.empty_like(a)
    out[..., 0::2], out[..., 1::2] = a[..., 0::2] @ table.T % Q, a[..., 1::2] @ table.T % Q
    return out


def dot(a, b):
    """The sum of products along the last axis but one, on transformed polynomials."""
    out = np.empty(np.broadcast(a, b).shape, dtype=np.int64)
    out[..., 0::2] = a[..., 0::2] * b[..., 0::2] + a[..., 1::2] * b[..., 1::2] % Q * np.array(ROOTS)
    out[..., 1::2] = a[..., 0::2] * b[..., 1::2] + a[..., 1::2] * b[..., 0::2]
    return out.sum(-2) % Q


def matrix(rho):
    draw = lambda i, j: unpack(hashlib.shake_128(rho + bytes([j, i])).digest(840), 12)
    return np.array([[x[x < Q][:256] for x in (draw(i, j) for j in range(K))] for i in range(K)])


def small(seed, number):
    bits = unpack(hashlib.shake_256(seed + bytes([number])).digest(128), 1).reshape(256, 4)
    return bits[:, 0] + bits[:, 1] - bits[:, 2] - bits[:, 3]


compress = lambda x, d: ((x % Q << d) + Q // 2) // Q % (1 << d)
expand = lambda x, d: (x * Q + (1 << d - 1)) >> d


def keygen(rho, sigma):
    s, e = (transform(np.array([small(sigma, n + at) for n in range(K)]) % Q, FORWARD) for at in (0, K))
    return pack((dot(matrix(rho), s) + e) % Q, 12) + rho, s


def first_part(rho, coins):
    r = transform(np.array([small(coins, n) for n in range(K)]) % Q, FORWARD)
    u = transform(dot(matrix(rho).transpose(1, 0, 2), r), BACK) + [small(coins, K + n) for n in range(K)]
    return pack(compress(u, 10), 10), r


def second_part(key, r, noise, m):
    v = transform(dot(unpack(key[:-32], 12).reshape(K, 256), r), BACK) + noise + expand(unpack(m, 1), 1)
    return pack(compress(v, 4), 4)


def decrypt(s, u, v):
    w = expand(unpack(v, 4), 4) - transform(dot(s, transform(expand(unpack(u, 10), 10).reshape(K, 256), FORWARD)), BACK)
    return pack(compress(w, 1), 1)


def agrees_with_the_library(seed):
    stock, g = MLKEM768PrivateKey.from_seed_bytes(seed), hashlib.sha3_512(seed[:32] + bytes([K])).digest()
    key, s = keygen(g[:32], g[32:])
    shared, ct = stock.public_key().encapsulate()
    m = decrypt(s, ct[:960], ct[960:])
    again = hashlib.sha3_512(m + hashlib.sha3_256(key).digest()).digest()
    u, r = first_part(g[:32], again[32:])
    return key == stock.public_key().public_bytes_raw() and again[:32] == shared and u + second_part(key, r, small(again[32:], 2 * K), m) == ct


def seal(rho, keys, secret, rng, shared):
    """The sender. Gives the first and second part of each slot."""
    for key in keys:
        MLKEM768PublicKey.from_public_bytes(key)  # the input check, which raises an error on a malformed key
    poly, coins, slots = [secret] + [rng.randrange(FIELD) for _ in range(T - 1)], rng.randbytes(32), []
    for i, key in enumerate(keys, 1):
        u, r = first_part(rho, coins if shared else rng.randbytes(32))
        share = sum(a * pow(i, k, FIELD) for k, a in enumerate(poly)) % FIELD
        slots.append((u, second_part(key, r, small(rng.randbytes(32), 0), share.to_bytes(32, "little"))))
    return slots


def join(shares):
    places = list(shares)[:T]
    return sum(w * int.from_bytes(shares[i], "little") for w, i in zip(lagrange(places, 0, FIELD), places)) % FIELD


def adversary(keys, slots, aimed):
    candidates = np.array([(333 * coin + 1665 * bit, coin) for coin in range(-2, 3) for bit in (0, 1)])
    r = []
    for i in aimed:
        gap = (expand(unpack(slots[i][1], 4), 4)[:, None] - candidates[:, 0] + Q // 2) % Q - Q // 2
        r.append(candidates[np.abs(gap).argmin(1), 1])
    r = transform(np.array(r) % Q, FORWARD)
    read = lambda i: expand(unpack(slots[i][1], 4), 4) - transform(dot(unpack(keys[i][:-32], 12).reshape(K, 256), r), BACK)
    return join({i + 1: pack(compress(read(i), 1), 1) for i in range(PARTIES)})


def play(seed, shared, crafted):
    rng = random.Random(seed)
    rho, secret = rng.randbytes(32), rng.randrange(FIELD)
    keys, secrets = map(list, zip(*(keygen(rho, rng.randbytes(32)) for _ in range(PARTIES))))
    aimed = range(PARTIES - K, PARTIES)
    for j, i in enumerate(aimed if crafted else ()):
        t = np.zeros((K, 256), dtype=np.int64)
        t[j, 0] = 333
        keys[i] = pack(transform(t, FORWARD), 12) + rho
    slots = seal(rho, keys, secret, rng, shared)
    opens = join({i + 1: decrypt(secrets[i], *slots[i]) for i in range(T)}) == secret
    assert opens
    size = sum(len(u) for u in {u for u, _ in slots}) + sum(len(v) for _, v in slots)
    return adversary(keys, slots, aimed) == secret, f"{size} bytes of slots, opens on 17 releases: {opens}"


assert all(agrees_with_the_library(bytes([n]) * 64) for n in range(5))
print("keys, ciphertexts and shared secrets equal those of the library on 5 seeds")
for kind, name, shared, crafted in (("event", "shared coins, three crafted keys", True, True), ("control", "coins for each slot, three crafted keys", False, True),
                                    ("control", "shared coins, well-formed keys", True, False)):
    for seed in range(3):
        got, text = play(seed, shared, crafted)
        report(kind, f"{name}, seed {seed}: {text}; message key with no release", got)
