"""An example of Schnorr signatures on P-521, with SHA-256 as the only hash function (Chapter 7).

It follows BIP 340, with two changes:
  - keys and nonces are hashed to the full width of the group order;
  - a point keeps the sign of y, in a spare bit of its 66 bytes, so the signer never negates anything.

A public key is a point. A signature is a point R and a 66-byte scalar s. The challenge hashes R, the key and
the message, and keeps BIP 340's 256 bits. Run vectors.py to test it.

As in BIP 340, this way of making nonces is for a single signer, and is unsafe in joint signing.
The arithmetic is not constant-time.
"""

from hashlib import sha256
from typing import NamedTuple


class Curve(NamedTuple):
    """y^2 = x^3 + ax + b modulo p, with a generator G of order n. None is the point at infinity."""

    p: int
    a: int
    b: int
    n: int
    G: tuple

    def add(self, P, Q):
        if P is None or Q is None:
            return P or Q
        (x1, y1), (x2, y2), p = P, Q, self.p
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        rise, run = (3 * x1 * x1 + self.a, 2 * y1) if P == Q else (y2 - y1, x2 - x1)
        slope = rise * pow(run, -1, p) % p
        x = (slope * slope - x1 - x2) % p
        return x, (slope * (x1 - x) - y1) % p

    def mul(self, k, P):
        result = None
        for bit in bin(k % self.n)[2:]:
            result = self.add(self.add(result, result), P if bit == "1" else None)
        return result

    def lift(self, x, odd):
        """The point with this x and this parity of y, or None if there is none."""
        square = (x**3 + self.a * x + self.b) % self.p
        y = pow(square, (self.p + 1) // 4, self.p)
        if x >= self.p or y * y % self.p != square:
            return None
        return x, y if y % 2 == odd else self.p - y


P521 = Curve(
    p=2**521 - 1,
    a=-3,
    b=int(
        "0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109"
        "e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00",
        16,
    ),
    n=int(
        "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        16,
    ),
    G=(
        int(
            "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3d"
            "baa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66",
            16,
        ),
        int(
            "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e66"
            "2c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650",
            16,
        ),
    ),
)
N, G = P521.n, P521.G


def tagged_hash(tag, data):
    return sha256(2 * sha256(tag.encode()).digest() + data).digest()


def hash_to_scalar(tag, data):
    """Join three differently tagged hashes, keep 521 bits, and reduce."""
    joined = b"".join(tagged_hash(f"P521/{tag}/{i}", data) for i in range(3))
    scalar = int.from_bytes(joined) % 2**521 % N
    if scalar == 0:
        raise ValueError("the scalar is zero")
    return scalar


def encode(point):
    """Six zero bits, the parity of y, and the 521 bits of x."""
    x, y = point
    return (y % 2 * 2**521 + x).to_bytes(66)


def decode(data):
    top, x = divmod(int.from_bytes(data), 2**521)
    return P521.lift(x, top) if len(data) == 66 and top < 2 else None


def keygen(seed):
    d = hash_to_scalar("key", seed)
    return d, encode(P521.mul(d, G))


def challenge(R, key, message):
    return int.from_bytes(tagged_hash("P521/challenge", R + key + message))


def sign(d, message, aux=bytes(32)):
    """aux is 32 bytes, fresh and random if possible, as in BIP 340."""
    if not 0 < d < N:
        raise ValueError("the secret key is out of range")
    key = encode(P521.mul(d, G))
    masked = d ^ hash_to_scalar("aux", aux)
    k = hash_to_scalar("nonce", masked.to_bytes(66) + key + message)
    R = encode(P521.mul(k, G))
    signature = R + ((k + challenge(R, key, message) * d) % N).to_bytes(66)
    if not verify(key, message, signature):  # a fault in the computation could leak the key
        raise RuntimeError("the signature does not verify")
    return signature


def verify(key, message, signature):
    """R is not decoded. Comparing its bytes with an encoded point refuses every other string."""
    P, R, s = decode(key), signature[:66], int.from_bytes(signature[66:])
    if P is None or len(signature) != 132 or s >= N:
        return False
    expected = P521.add(P521.mul(s, G), P521.mul(-challenge(R, key, message), P))
    return expected is not None and encode(expected) == R
