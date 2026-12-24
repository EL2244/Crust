#!/usr/bin/env python3
"""Attack A1 of security/adaptive-attacks-unaided.md, on the key schedule of a resharing (specs/moulin-unaided.md, sections 3.2, 6.1, 9).

Run: python3 adaptive-moulin-unaided-refresh.py
In the form attacked here a host keeps one key for both committees, which the specification refuses.
The parties reshare a key to the same hosts, 3 of 5. The adversary records the wire, and later reads the long-term
decapsulation keys of three hosts and nothing else. Hashed ElGamal modulo the prime 2^521 - 1 stands in for ML-KEM and
SHAKE256 for the PRF, since the attack uses only correct decapsulation. The key has 64 coefficients modulo P, and only the
dealing of the masks and the opened difference of key and masks run. The controls lack the key of one signer, give
the new committee keys of its own as the specification asks, or add one-time keys, and must fail.
"""
import hashlib
import random

P = 16476570255361
M, GEN = 2**521 - 1, 3
T, N, LEN = 3, 5, 64
rng = random.Random(1)


def prf(key, *parts, n=32):
    return hashlib.shake_256(key + repr(parts).encode()).digest(n)


def stream(key, *parts):
    raw = prf(key, *parts, n=16 * LEN)
    return [int.from_bytes(raw[16 * k:16 * k + 16], "little") % P for k in range(LEN)]


def keygen():
    dk = rng.randrange(2, M - 1)
    return pow(GEN, dk, M), dk


def encaps(ek):
    r = rng.randrange(2, M - 1)
    return pow(GEN, r, M), hashlib.sha3_256(str(pow(ek, r, M)).encode()).digest()


def decaps(dk, ct):
    return hashlib.sha3_256(str(pow(ct, dk, M)).encode()).digest()


def pair_key(i, j, ct_ij, ct_ji, ss_ij, ss_ji):
    ctx = (ct_ij, ct_ji)
    return bytes(a ^ b for a, b in zip(prf(ss_ij, "pair", i, j, ctx), prf(ss_ji, "pair", j, i, ctx)))


def weights(points):
    out = {}
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = w * b * pow(b - a, -1, P) % P
        out[a] = w
    return out


def reshare(hosts, key, one_time, joined=None):
    """The old signers 1..T deal masks to the new parties 128 + j. It returns the wire alone."""
    wire, masks = {"ct": {}, "enc": {}, "once": {}}, []
    once = {j: keygen() for j in hosts} if one_time else {}
    for i in range(1, T + 1):
        poly = [[rng.randrange(P) for _ in range(LEN)] for _ in range(T)]
        masks.append(poly[0])
        for j in hosts:
            ct_ij, ss_ij = encaps((joined or hosts)[j][0])
            ct_ji, ss_ji = encaps(hosts[i][0])
            k = pair_key(i, 128 + j, ct_ij, ct_ji, ss_ij, ss_ji)
            if one_time:
                wire["once"][i, j], extra = encaps(once[j][0])
                k += extra
            point = [sum(c[v] * pow(j, d, P) for d, c in enumerate(poly)) % P for v in range(LEN)]
            wire["ct"][i, j] = (ct_ij, ct_ji)
            wire["enc"][i, j] = [(x + s) % P for x, s in zip(point, stream(k, "encrypt", i, 128 + j))]
    wire["D"] = [(key[v] - sum(m[v] for m in masks)) % P for v in range(LEN)]
    return wire


def attack(wire, dk):
    """It opens each link between two of its keys, and interpolates through up to T new parties."""
    points = {}
    for j in list(dk)[:T]:
        total = [0] * LEN
        for i in set(dk) & set(range(1, T + 1)):
            ct_ij, ct_ji = wire["ct"][i, j]
            k = pair_key(i, 128 + j, ct_ij, ct_ji, decaps(dk[j], ct_ij), decaps(dk[i], ct_ji))
            if wire["once"]:
                k += decaps(dk[j], wire["once"][i, j])  # the one-time key is erased, so this is a wrong guess
            total = [(t + e - s) % P for t, e, s in zip(total, wire["enc"][i, j], stream(k, "encrypt", i, 128 + j))]
        points[j] = total
    w = weights(list(points))
    return [(wire["D"][v] + sum(w[j] * points[j][v] for j in points)) % P for v in range(LEN)]


hosts = {j: keygen() for j in range(1, N + 1)}
key = [rng.randrange(-4, 5) % P for _ in range(LEN)]
dk = {j: hosts[j][1] for j in hosts}
wire = reshare(hosts, key, False)
show = lambda name, got: print("%-62s %s" % (name, "KEY RECOVERED" if got == key else "no key"))
show("three long-term keys, of the three signers", attack(wire, {j: dk[j] for j in (1, 2, 3)}))
show("control: two keys, of two signers", attack(wire, {j: dk[j] for j in (1, 2)}))
show("control: four keys, all but that of one signer", attack(wire, {j: dk[j] for j in (1, 2, 4, 5)}))
show("control: one-time keys in the run, all five long-term keys", attack(reshare(hosts, key, True), dk))
show("control: new keys for the new committee, all five old keys", attack(reshare(hosts, key, False, {j: keygen() for j in hosts}), dk))
