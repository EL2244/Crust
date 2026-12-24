#!/usr/bin/env python3
"""The quorum lock a second time, in the terms of the specification. It forms the test vectors again and compares them.

Run from code/: python3 quorum-lock/reference/lock.py
It needs the standard library only, and nothing here runs in constant time.
"""
import hashlib
import os
from functools import reduce

q, K, B = 8380417, 5, 10


MASK = (1 << 64) - 1


def rot(v, n):
    n %= 64
    return (v << n | v >> (64 - n)) & MASK


def rc(t):  # Algorithm 5, with R[i] as bit i
    r = 1
    for _ in range(t % 255):
        r <<= 1
        if r >> 8:
            r ^= 0x171
    return r & 1


def offsets():  # Algorithm 2
    off, x, y = [0] * 25, 1, 0
    for t in range(24):
        off[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return off


RHO = offsets()
RC = [sum(rc(j + 7 * i) << (2**j - 1) for j in range(7)) for i in range(24)]  # Algorithm 6
XY = [(x, y) for y in range(5) for x in range(5)]


def keccak(a):
    """Keccak-f[1600] of FIPS 202, with lane (x, y) at a[x + 5 * y]."""
    for i in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        a = [rot(a[x + 5 * y] ^ d[x], RHO[x + 5 * y]) for x, y in XY]  # theta, rho
        a = [a[(x + 3 * y) % 5 + 5 * x] for x, y in XY]  # pi
        a = [a[x + 5 * y] ^ ~a[(x + 1) % 5 + 5 * y] & a[(x + 2) % 5 + 5 * y] for x, y in XY]  # chi
        a[0] ^= RC[i]  # iota
    return a


def stream(label, data):
    """The bytes of cSHAKE256 with an empty function name, for a label below 32 bytes."""
    label = b"quorum-lock/" + label
    data = (b"\x01\x88\x01\x00\x01" + bytes([8 * len(label)]) + label).ljust(136, b"\0") + data + b"\x04"
    data = bytearray(data.ljust(-(-len(data) // 136) * 136, b"\0"))
    data[-1] |= 128
    a = [0] * 25
    for at in range(0, len(data), 136):
        a = keccak([a[i] ^ int.from_bytes(data[at + 8 * i:at + 8 * i + 8], "little") if i < 17 else a[i] for i in range(25)])
    while True:
        yield from b"".join(x.to_bytes(8, "little") for x in a[:17])
        a = keccak(a)


def H(label, data, size): return bytes(b for b, _ in zip(stream(label, data), range(size)))


def elements(label, data, count):
    s, values = stream(label, data), []
    while len(values) < 9 * count:
        x = (next(s) + 256 * next(s) + 65536 * next(s)) % 2 ** 23
        values += [x] * (x < q)
    return [values[9 * m:9 * m + 9] for m in range(count)]


def add(a, b): return [(x + y) % q for x, y in zip(a, b)]
def scale(a, x): return [y * x % q for y in a]
def mul(a, b): return [sum(a[i] * b[(k - i) % 9] * (1 if i <= k else 10) for i in range(9)) % q for k in range(9)]
def total(terms): return reduce(add, terms)
def at(poly, x): return total(scale(c, pow(x, e, q)) for e, c in enumerate(poly))
def enc(a): return sum(x << 23 * k for k, x in enumerate(a)).to_bytes(26, "little")
def encs(v): return b"".join(map(enc, v))
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b))


def deal(n, seed, instance):
    f = (n - 1) // 3
    t, c = n - f, iter(elements(b"deal", seed + instance, (K + 1) * (n - f) * (f + 1)))
    phi = [[[next(c) for _ in range(f + 1)] for _ in range(t)] for _ in range(K + 1)]
    return [([[at([p[l][e] for l in range(t)], i) for e in range(f + 1)] for p in phi],
             [[at(p[l], i) for l in range(t)] for p in phi]) for i in range(1, n + 1)]


def lock(n, i, share, digest, payload, seed):
    alpha = [[1] + [0] * 8] + elements(b"multipliers", digest, K)
    row, column = ([total(mul(a, p[m]) for a, p in zip(alpha, polys)) for m in range(len(polys[0]))] for polys in share)
    salt = H(b"salt", seed + bytes([i]) + digest + payload, 16)
    head = digest + salt + bytes([i])
    return dict(salt=salt, check=H(b"check", head + enc(column[0]), 24), row=row,
                tags=[H(b"tag", head + bytes([j]) + enc(at(column, j)), B) for j in range(1, n + 1)],
                ciphertext=xor(payload, H(b"pad", head + enc(column[0]), len(payload))))


def vote_bytes(v): return v["salt"] + v["check"] + encs(v["row"]) + b"".join(v["tags"]) + v["ciphertext"]


def open_votes(n, digest, votes):
    """votes maps a party to its vote. It gives the keys, the payloads and the number of tests, or None."""
    f = (n - 1) // 3
    t, rho, tests = n - f, f // 2 + 1, []
    def head(i): return digest + votes[i]["salt"] + bytes([i])

    def test(w):
        j_set = sorted(w)[:t]
        tests.append(j_set)
        weight = {j: reduce(lambda a, m: a * m * pow(m - j, -1, q) % q, set(j_set) - {j}, 1) for j in j_set}
        phi = [total(scale(votes[j]["row"][e], weight[j]) for j in j_set) for e in range(f + 1)]
        good = [i for i in votes if H(b"check", head(i) + enc(at(phi, i)), 24) == votes[i]["check"]]
        pads = {i: H(b"pad", head(i) + enc(at(phi, i)), len(votes[i]["ciphertext"])) for i in good}
        return len(good) >= t and (phi, {i: xor(votes[i]["ciphertext"], pads[i]) for i in good}, len(tests))

    def conflicts(w, u): return {x for x in w if (x, u) in rej or (u, x) in rej}

    def trim(w):
        while len(w) >= t and (out := [u for u in sorted(w) if (u, u) in rej or len(conflicts(w, u)) > len(w) - t]):
            w = w - {out[0]}
        return w

    def finish(w):
        rest = {x for x in w if not any((x, j) in rej for j in w)}
        return len(rest) >= t and test(rest)

    if len(votes) < t:
        return None
    if kept := test(votes):
        return kept
    rej = {(i, j) for i in votes for j in votes
           if H(b"tag", head(i) + bytes([j]) + enc(at(votes[j]["row"], i)), B) != votes[i]["tags"][j - 1]}
    w = trim(set(votes))
    while len(w) >= t and (suspects := [u for u in sorted(w) if sum((x, u) in rej for x in w) >= rho]):
        if kept := finish(trim(w - conflicts(w, suspects[0]))):
            return kept
        w = trim(w - {suspects[0]})
    return finish(w) or None


def main():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "vectors", "quorum-lock.txt")
    lines = iter([line.strip().split(" = ") for line in open(path) if not line.startswith("#")])

    def given(name):
        found, value = next(lines)
        assert found == name, found
        return int(value) if name == "parties" or name.startswith("tests") else bytes.fromhex(value)

    def expect(name, value):
        assert given(name) == (hashlib.shake_256(value).digest(32) if name.endswith("digest") else value), name

    instance = given("instance")
    digest = H(b"digest", instance + given("message"), 48)
    expect("digest of both", digest)
    expect("multipliers", encs(elements(b"multipliers", digest, K)))
    for _ in range(4):
        n = given("parties")
        f, shares, seeds, payloads = (n - 1) // 3, deal(n, given("seed of the dealer"), instance), given("seeds"), given("payloads")
        votes = {i: lock(n, i, shares[i - 1], digest, payloads[32 * i - 32:32 * i], seeds[32 * i - 32:32 * i])
                 for i in range(1, n + 1)}
        stored = [b"".join(map(encs, rows + columns)) for rows, columns in shares]
        stored = [s + H(b"stored", instance + bytes([i, n]) + s, 32) for i, s in enumerate(stored, 1)]
        if n == 4:
            expect("share 1", stored[0])
            expect("vote 1", vote_bytes(votes[1]))
        expect("shares digest", b"".join(stored))
        expect("votes digest", b"".join(map(vote_bytes, votes.values())))
        x = int.from_bytes(given("shift"), "little")
        shift, z = [x >> 23 * k & 2 ** 23 - 1 for k in range(9)], [1]
        for a in range(f + 1, 2 * f + 1):
            z = [(low - a * high) % q for low, high in zip([0] + z, z + [0])]
        for j in range(1, f + 1):
            votes[j]["row"] = [add(c, scale(shift, y)) for c, y in zip(votes[j]["row"], z)]
        keys, opened, tests = open_votes(n, digest, votes)
        assert b"".join(opened.values()) == payloads
        expect("keys", encs(keys))
        expect("tests", tests)
        for i in [*range(1, f + 1), *range(2 * f + 1, n - f // 2)]:
            head = digest + votes[i]["salt"] + bytes([i])
            for j in range(1, f + 1):
                votes[i]["tags"][j - 1] = H(b"tag", head + bytes([j]) + enc(at(votes[j]["row"], i)), B)
        again, opened, tests = open_votes(n, digest, votes)
        assert again == keys and b"".join(opened.values()) == payloads
        expect("tests with collisions", tests)
        print(f"N = {n}: the vectors agree")


main()
