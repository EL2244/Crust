"""An independent model of the many-key KEM, with schoolbook products in Z_q[X]/(X^256+1).

It recomputes every value in vectors.txt. Then it checks that an address key, followed by
the network's matrix seed, is an ML-KEM-1024 key: OpenSSL encapsulates to it, and the
wallet's secret decrypts the result. Set OPENSSL to an OpenSSL 3.5 binary for that part.
"""
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from blake3 import blake3

Q = 3329
TAG = {t: blake3(b"", derive_key_context=f"many-key KEM {t}").digest()
       for t in ("ek", "coin", "nu", "pad", "mask", "fill")}
GAMMA = [pow(17, 2 * int(f"{i:07b}"[::-1], 2) + 1, Q) for i in range(128)]
CHECKS = [1 << b for b in range(8)]


def H(key, data, n=32):
    return blake3(data, key=key).digest(length=n)


def unpack(data, bits):
    x = int.from_bytes(data, "little")
    return np.array([x >> i & (1 << bits) - 1 for i in range(0, 8 * len(data), bits)], dtype=np.int64)


def pack(values, bits):
    x = sum(int(v) << bits * i for i, v in enumerate(values))
    return x.to_bytes(len(values) * bits // 8, "little")


def times(a, b):
    full = np.convolve(a, b)
    return (full[:256] - np.append(full[256:], 0)) % Q


def dot(a, b):
    return sum(times(x, y) for x, y in zip(a, b)) % Q


# The NTT form of f lists its remainders modulo X^2 - gamma_i.
POWERS = np.array([[pow(g, k, Q) for k in range(128)] for g in GAMMA], dtype=np.int64)
INVERSE = np.array([[pow(g, -k, Q) * pow(128, -1, Q) % Q for g in GAMMA] for k in range(128)],
                   dtype=np.int64)


def transform(f, matrix):
    out = np.empty(256, dtype=np.int64)
    out[0::2], out[1::2] = matrix @ f[0::2] % Q, matrix @ f[1::2] % Q
    return out


def uniform(rho, j, i):
    x = unpack(hashlib.shake_128(rho + bytes([j, i])).digest(840), 12)
    return x[x < Q][:256]


def cbd(nibbles):
    return (nibbles & 1) + (nibbles >> 1 & 1) - (nibbles >> 2 & 1) - (nibbles >> 3 & 1)


def noise(data):
    return cbd(unpack(data, 4)).reshape(64, 4, 4).transpose(1, 0, 2).reshape(4, 256)


def centered(x):
    return (x + Q // 2) % Q - Q // 2


def decompress(y, bits):
    return (Q * y + (1 << bits - 1)) >> bits


def encode(mu):
    c = list(unpack(mu, 1))
    for b in CHECKS:
        c[b] = sum(c[i] for i in range(256) if i & b) % 2
    c[0] = sum(c) % 2
    return np.array(c)


def decode(bits):
    bits = list(bits)
    position = sum(b for b in CHECKS if sum(bits[i] for i in range(256) if i & b) % 2)
    bits[position] ^= sum(bits) % 2
    return pack([0 if i & (i - 1) == 0 else x for i, x in enumerate(bits)], 1)


class Network:
    def __init__(self, rho):
        self.A = [[transform(uniform(rho, j, i), INVERSE) for j in range(4)] for i in range(4)]
        self.zu = [uniform(rho, i, 4) for i in range(4)]
        self.zv = uniform(rho, 4, 4)

    def u(self, coin):
        r, e1 = noise(coin[:512]), noise(coin[512:1024])
        x = [(dot([row[l] for row in self.A], r) + e1[l] + self.zu[l]) % Q for l in range(4)]
        return r, pack((2048 * np.concatenate(x) + Q) // (2 * Q) % 1024, 10)

    def pad(self, h, ad, u):
        return unpack(H(TAG["pad"], h + H(TAG["nu"], ad + u), 128), 4).reshape(4, 64).T.reshape(256)

    def enc(self, d, sg, ek, mu, ad):
        h = H(TAG["ek"], ek)
        coin = H(TAG["coin"], mu + ad + d + sg + h, 1280)
        r, u = self.u(coin)
        t = [transform(x, INVERSE) for x in unpack(ek, 12).reshape(4, 256)]
        x = (dot(t, r) + cbd(unpack(coin[1024:1152], 4)) + self.zv) % Q
        v = ((16 * x + unpack(coin[1152:], 4) + 1657) // Q + 8 * encode(mu) + self.pad(h, ad, u)) % 16
        return u + pack(v, 4) + xor(d, H(TAG["mask"], mu + ad, 16))

    def fill(self, seed):
        coin = H(TAG["fill"], seed, 1168)
        return self.u(coin)[1] + coin[1024:]


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


class Wallet:
    def __init__(self, net, dt, g):
        self.net, self.dt, self.g, self.sd = net, dt, g, H(dt, b"\3")
        self.s, self.ek = [], []
        for j in range(g):
            b = H(self.sd, b"\1" + j.to_bytes(2, "little"), 1024)
            s, e = noise(b[:512]), noise(b[512:])
            t = [transform((dot(net.A[l], s) + e[l]) % Q, POWERS) for l in range(4)]
            self.s.append(s), self.ek.append(pack(np.concatenate(t), 12))

    def scope(self, d):
        return int.from_bytes(H(self.sd, b"\2" + d, 2), "little") % self.g

    def tag(self, d):
        return H(self.dt, b"\4" + d)

    def dec(self, ct, ad):
        net, v = self.net, unpack(ct[1280:1408], 4)
        u = decompress(unpack(ct[:1280], 10), 10).reshape(4, 256) - net.zu
        rows = []
        for j in range(self.g):
            y = dot(self.s[j], u) + net.zv
            k = (v - net.pad(H(TAG["ek"], self.ek[j]), ad, ct[:1280])) % 16
            e = centered(2 * y - decompress(k % 8, 3)) ** 2
            rows.append((int(e[::4].sum()), j, int(e.sum()), abs(centered(y - decompress(k, 4))) > 832))
        four = sorted(rows, key=lambda x: x[:2])[:4]
        best = min(range(4), key=lambda f: four[f][2])
        j, mu = four[best][1], decode(four[best][3].astype(int))
        d = xor(ct[1408:], H(TAG["mask"], mu + ad, 16))
        ok = net.enc(d, self.tag(d), self.ek[j], mu, ad) == ct and self.scope(d) == j
        return [x for s64, i, s256, _ in four for x in (i, s64, s256)] + [best, int(ok)]


def openssl_agrees(wallet, rho):
    prefix = bytes.fromhex("30820632300b060960864801650304040303820621 00".replace(" ", ""))
    ek = wallet.ek[0] + rho
    with tempfile.TemporaryDirectory() as t:
        Path(t, "k").write_bytes(prefix + ek)
        subprocess.run([os.environ["OPENSSL"], "pkeyutl", "-encap", "-pubin", "-keyform", "DER",
                        "-inkey", f"{t}/k", "-out", f"{t}/c", "-secret", f"{t}/s"], check=True)
        c, secret = Path(t, "c").read_bytes(), Path(t, "s").read_bytes()
    u = decompress(unpack(c[:1408], 11), 11).reshape(4, 256)
    w = centered(decompress(unpack(c[1408:], 5), 5) - dot(wallet.s[0], u))
    m = pack((abs(w) > 832).astype(int), 1)
    return hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()[:32] == secret


lines = [x.split(" ", 1) for x in Path(__file__).with_name("vectors.txt").read_text().splitlines()]
rho = bytes.fromhex(lines[0][1])
net = Network(rho)
assert len(lines) == 31
for start in range(1, len(lines), 10):
    c = dict(lines[start:start + 10])
    dt, d, mu, ad, sg, ek, ct = (bytes.fromhex(c[k]) for k in ("dt", "d", "mu", "ad", "sg", "ek", "ct"))
    w = Wallet(net, dt, int(c["g"]))
    made = net.enc(d, sg, ek, mu, ad) if c["kind"] == "payment" else net.fill(mu)
    same = (w.tag(d), w.ek[w.scope(d)], made, w.dec(ct, ad)) == (sg, ek, ct, list(map(int, c["trace"].split())))
    print(f"{c['kind']}, {w.g} keys: {'agrees' if same else 'DIFFERS'}")
    if not same:
        raise SystemExit(1)
if "OPENSSL" in os.environ:
    good = sum(openssl_agrees(w, rho) for _ in range(20))
    print(f"ML-KEM-1024 encapsulations by OpenSSL to an address key: {good} of 20 open")
    raise SystemExit(good != 20)
