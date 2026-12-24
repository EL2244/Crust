#!/usr/bin/env python3
"""Stored collisions of an iterated hash give many key lists one digest, and the flat check can then be passed late.

Command: python3 recursion-late-keys.py        (add the word full for ML-DSA's modulus: about 20 minutes and 2 GB)
The model keeps the byte layout of the key list and the formula for A_5 of specs/moraine-flat.md (section 5, step 4).
It hashes the list in one pass with no key, where the specification keys this call by a name, to end the string.
It cuts the chaining value and mu to 24 bits, so that collisions can be found, and by default takes a prime of 13 bits.
It stops at the values through which keys enter the check, and makes no proof. Logarithms are to base 2."""
import random
import sys
from hashlib import sha512, shake_256
from math import ceil, expm1, log, log2, pi, sqrt

import numpy as np

FULL = sys.argv[1:] == ['full']
Q, ROOT, NONRES = (8380417, 1753, 7) if FULL else (7681, pow(17, 15, 7681), 17)  # F = F_Q[X]/(X^6 - NONRES)
BITS, LEVELS, DEG, KEY = Q.bit_length(), 5, 6, 1952
PAIRS, HONEST = BITS << LEVELS, 3
rnd = random.Random(1)


def step(state, block):
    return sha512(state + block).digest()[:3]


def chain(label, key, body):
    """B0, head and body in blocks of 128 bytes, with the length in the last block."""
    data = (len(body) // 8).to_bytes(8, 'little') + body
    data += b'\x80' + bytes(-(len(data) + 17) % 128) + (8 * (128 + len(data))).to_bytes(16, 'big')
    state = step(b'', label.ljust(64, b'\0') + key.ljust(64, b'\0'))
    for at in range(0, len(data), 128):
        state = step(state, data[at:at + 128])
    return state


tr = lambda key: shake_256(key).digest(64)
mu = lambda key, message: shake_256(tr(key) + message).digest(3)
digest = lambda keys: chain(b'keys', b'', b''.join(keys))
name = lambda keys: chain(b'name', b'', b''.join(map(tr, keys)))


def store(places, cycle=False):
    """The work done ahead: for each place, two keys with one state of the chain and two messages with one mu.
    With cycle, the last of four keys ends in the head, after a block that leads back to the first state."""
    rho, head, first = rnd.randbytes(32), ((PAIRS + HONEST) * KEY // 8).to_bytes(8, 'little'), step(b'', b'keys'.ljust(128, b'\0'))
    state, pending, pairs, calls = first, head, [], 0
    for place in range(places):
        key = rho + rnd.randbytes(KEY - 32)
        at = -len(pending) % 128
        at += 128 * (at < 32)  # the first whole block that lies in t1
        pending += key[:at]
        for i in range(0, len(pending), 128):
            state = step(state, pending[i:i + 128])
        seen = {}
        while True:
            block, calls = rnd.randbytes(128), calls + 1
            out = step(state, block)
            if out in seen:
                break
            seen[out] = block
        if cycle and place == 3:
            state, n = out, 0
            for i in range(at + 128, KEY - 136, 128):
                state = step(state, key[i:i + 128])
            while step(state, n.to_bytes(128, 'little')) != first:
                n += 1
            key, calls = key[:-136] + n.to_bytes(128, 'little') + head, calls + n
        keys = [key[:at] + b + key[at + 128:] for b in (seen[out], block)]
        state, pending = out, key[at + 128:]
        whole = len(pending) // 128 * 128
        for i in range(0, whole, 128):
            state = step(state, pending[i:i + 128])
        pending = pending[whole:]
        seen, heads = ({}, {}), [shake_256(tr(k)) for k in keys]
        while True:
            side, message, calls = calls & 1, b'\0\0' + rnd.randbytes(8), calls + 1
            h = heads[side].copy()
            h.update(message)
            out = h.digest(3)
            if out in seen[1 - side]:
                break
            seen[side][out] = message
        messages = (message, seen[1][out]) if side == 0 else (seen[0][out], message)
        pairs.append(tuple(zip(keys, messages)))
    return pairs, calls


def mul(a, b):
    out = np.zeros(np.broadcast_shapes(a.shape, b.shape), dtype=np.int64)
    for i in range(DEG):
        for j in range(DEG):
            out[..., (i + j) % DEG] += a[..., i] * b[..., j] % Q * (NONRES if i + j >= DEG else 1)
    return out % Q


ONE = np.eye(DEG, dtype=np.int64)[0]


def eq_table(point):
    table = ONE[None, :]
    for u in point:
        table = np.concatenate([mul(table, (ONE - u) % Q), mul(table, u)])
    return table


def weights(known):
    """The point that the transcript draws, and the weights of slots and of coefficients of t1 in A_5."""
    raw = shake_256(known).digest(8 * DEG * 26)
    draws = (np.frombuffer(raw, dtype='<u8') % Q).astype(np.int64).reshape(26, DEG)
    xs, xu, rho = draws[:10], draws[10:18], draws[18:]
    zeta = [pow(ROOT, 2 * int(format(i, '08b')[::-1], 2) + 1, Q) for i in range(256)]
    om = eq_table(rho)
    for b in range(8):
        power = np.array([pow(z, 1 << b, Q) for z in zeta], dtype=np.int64)
        om = mul(om, (ONE - xu[b] + xu[b] * power[:, None]) % Q)
    powers = np.array([[pow(z, u, Q) for z in zeta] for u in range(256)], dtype=np.int64)
    return eq_table(xs), powers @ om % Q


def terms(keys, slots, coefficients):
    """The term of each slot in A_5."""
    bits = np.unpackbits(np.frombuffer(b''.join(k[32:] for k in keys), dtype=np.uint8), bitorder='little')
    t1 = bits.reshape(len(keys), 6, 256, 10).astype(np.int64) @ (1 << np.arange(10))
    rows = (-8192 * t1 % Q) @ coefficients % Q
    total = sum(mul(rows[:, k], np.eye(DEG, dtype=np.int64)[k]) for k in range(6)) % Q
    return mul(total, slots[:len(keys)])


def wagner(vectors, target):
    """Bits b with sum b_j vectors_j = target: 32 lists, one coordinate cancelled at each level and two at the last."""
    gen = np.random.default_rng(1)

    def node(level, i):
        if level == 0:
            sums = offsets[i][None, :].astype(np.int32)
            for v in vectors[BITS * i:BITS * (i + 1)].astype(np.int32):
                sums = np.concatenate([sums, (sums + v) % Q])
            return sums
        a, b = node(level - 1, 2 * i), node(level - 1, 2 * i + 1)
        count = np.bincount(b[:, 0], minlength=Q)
        start, order, need = np.cumsum(count) - count, np.argsort(b[:, 0], kind='stable'), (Q - a[:, 0]) % Q
        k = count[need]
        left = np.repeat(np.arange(len(a)), k)
        right = order[start[need][left] + np.arange(len(left)) - np.repeat(np.cumsum(k) - k, k)]
        return (a[left, 1:] + b[right, 1:]) % Q

    def meet(a, b, want):
        rest = (want[None, :] - b) % Q
        mix = gen.integers(1 << 62, size=len(want), dtype=np.uint64)  # one word for each row
        _, xs, ys = np.intersect1d(a.astype(np.uint64) @ mix, rest.astype(np.uint64) @ mix, return_indices=True)
        good = [(a[x].copy(), b[y].copy()) for x, y in zip(xs, ys) if (a[x] == rest[y]).all()]
        return good[0] if good else None

    def back(level, i, want):
        if level == 0:
            index = int(np.nonzero((node(0, i) == want).all(1))[0][0])
            return [index >> b & 1 for b in range(BITS)]
        a, b = meet(node(level - 1, 2 * i), node(level - 1, 2 * i + 1), np.concatenate([[0], want]).astype(np.int64))
        return back(level - 1, 2 * i, a) + back(level - 1, 2 * i + 1, b)

    for tries in range(1, 20):
        offsets = gen.integers(0, Q, size=(1 << LEVELS, DEG))
        offsets[0] = (offsets[0] - offsets.sum(0) - target) % Q
        found = meet(node(LEVELS - 1, 0), node(LEVELS - 1, 1), np.zeros(2, dtype=np.int64))
        if found:
            return back(LEVELS - 1, 0, found[0]) + back(LEVELS - 1, 1, found[1]), tries


def model(pairs, controls):
    honest = [(rnd.randbytes(KEY), b'\0\0never signed') for _ in range(HONEST)]  # made after the pairs were stored
    pick = lambda bits: [p[b] for p, b in zip(pairs, bits)] + honest
    keys = lambda entries: [k for k, _ in entries]
    lists = [keys(pick([rnd.getrandbits(1) for _ in pairs])) for _ in range(20)]
    count = lambda f: len({f(x) for x in lists})
    got = count(b''.join), count(digest), count(lambda x: digest(x[-1:] + x[:-1])), count(lambda x: digest(x[:-1]))
    assert got == (20, 1, 20, 20)
    print('  %d lists that end in new keys have %d digest; controls: a new key first gives %d, and one key fewer %d' % got)
    if controls:
        got = count(lambda x: chain(b'keys', name(lists[0]), b''.join(x))), count(lambda x: chain(b'keys', name(lists[0]), digest(x).ljust(8)))
        assert got == (20, 1)
        print('  a second call under one name gives %d if it reads the keys again, and %d if it reads the digest' % got)

    known = lambda entries: digest(keys(entries)) + b''.join(mu(k, m) for k, m in entries)
    base = pick([0] * PAIRS)
    proved = [k[:32] + rnd.randbytes(KEY - 32) for k in keys(base)]  # the forger's own keys, with the same rho in each slot
    slots, coefficients = weights(known(base))
    value = lambda ks, w=(slots, coefficients): terms(ks, *w).sum(0) % Q
    gaps = (terms(keys(pick([1] * PAIRS)), slots, coefficients) - terms(keys(base), slots, coefficients)) % Q
    bits, tries = wagner(gaps[:PAIRS], (value(proved) - value(keys(base))) % Q)
    late = pick(bits)
    same = (known(late) == known(base), [k[:32] for k in keys(late)] == [k[:32] for k in proved], bool((value(keys(late)) == value(proved)).all()))
    other = weights(known(base) + b'another point')
    wrong = (bool((value(keys(base)) == value(proved)).all()), bool((value(keys(late), other) == value(proved, other)).all()))
    assert same == (True, True, True) and wrong == (False, False) and late[PAIRS:] == honest
    print('  picked after the point is drawn, q = %d, 32 lists of 2^%d sums, found at try %d' % (Q, BITS, tries))
    print('  digest and each mu as in the transcript: %s; rho as in the proved list: %s; A_5 as for the proved list: %s' % same)
    print('  controls: A_5 agrees for the list before the pick: %s; at another point: %s' % wrong)


def prices():
    search, bits = log2(sqrt(pi / 2)), log2(8380417)
    once = lambda pairs: log2(pairs * 3) + search + 256  # a collision of the state, and a claw on mu at twice the price
    print('C. Prices at full size: a pair of entries takes 2^%.1f calls and four seeds of 64 bytes' % once(1))
    for what, degree, ks in (('category 1', 6, (5, 4, 3, 2, 1)), ('category 3', 9, (4, 3, 2))):
        for k in ks:
            each = ceil(degree * bits / (k + 1) - 0.01)
            print('  %s, %d bits, %2d lists: %d pairs, 2^%d steps, once 2^%.1f calls, %.0f kB'
                  % (what, round(degree * bits), 1 << k, each << k, each + k, once(each << k), (each << k) * 0.256))
    print('  63 pairs, for 64 slots: 2^%d new points at 2^%.1f steps each' % (round(6 * bits) - 63, 1 + 63 / 2))
    print('  with a digest, a common end of the two keys is varied until their addresses agree: 2^65 calls a pair')
    print('  one message for all: one search from capacity 0 back to 0, used six times, gives 2^258 keys with one tr: 2^%.1f calls on a permutation,'
          % (1 + 256 + 258 / 6 / 2))
    print('    and the collisions among them 2^%.1f, at 13 blocks a trial' % (log2(736 * 13) + search + 256))
    print('  no digest, no limit on work: four keys fill %d blocks; one preimage of 64 bytes and 4 pairs, %d bytes; 1 pair, %d bytes = 2^%.1f bits, at 184 places of %d keys'
          % (4 * KEY // 128, 64 + 4 * 256, 64 + 256, log2(8 * 320), 4 * 184))
    least = [next(i for i in range(1, 99) if i - 6 * bits - (6 + 17.2 + 1) > x) for x in (-148, -145)]
    print('  a new point costs 2^6 calls; with as many gates again for the pick, %d pairs (%.1f kB, 2^%.1f bits) pass an eighth of g 2^-145, and %d all of it'
          % (least[0], least[0] * 0.256, log2(least[0] * 2048), least[1]))
    print('  control: with no pair the chance per gate is 2^%.1f, under 2^-148' % (-6 * bits - 23.2))
    print('  counted work: Q0^2 2^-512 stays under 2^-53 up to Q0 = 2^%.1f' % ((512 - 53) / 2))
    depth, t = 31000, 0.048 / 31000  # blocks of name, digest, st and round 0 in the half form at 1,024 keys
    print('  the lemma on fresh cells once per block, t = theta = 0.048 / %d: factor %.2f, constant 2^%.1f'
          % (depth, 1.924 * (expm1(t) / (t * (1 - t))) ** depth, log2(2.07 * 2 * depth * log(2) / (t * t * (1 - t)))))
    print('  a name from 1,024 key hashes takes %d blocks, beside %d for the keys' % (ceil((8 + 64 * 1024 + 17) / 128), ceil((8 + 1952 * 1024 + 17) / 128)))


if __name__ == '__main__':
    assert pow(ROOT, 256, Q) == Q - 1 and all(pow(NONRES, (Q - 1) // p, Q) != 1 for p in (2, 3))
    stored, work = store(PAIRS)
    print('A. A pair of entries for each place, at 24 bits: %d pairs in 2^%.1f calls' % (PAIRS, log2(work)))
    model(stored, True)
    stored, work = store(4, True)
    print('B. Four pairs and one preimage, where keys may repeat: 2^%.1f calls' % log2(work))
    model(stored * (PAIRS // 4), False)
    prices()
