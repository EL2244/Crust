"""cSHAKE256 and KMACXOF256 of NIST SP 800-185, on the sponge KECCAK-KMAC-256 of OpenSSL 3."""
import hashlib

RATE = 136


def left_encode(x):
    n = max(1, (x.bit_length() + 7) // 8)
    return bytes([n]) + x.to_bytes(n, "big")


def right_encode(x):
    n = max(1, (x.bit_length() + 7) // 8)
    return x.to_bytes(n, "big") + bytes([n])


def encode_string(s):
    return left_encode(8 * len(s)) + bytes(s)


def bytepad(x, w):
    z = left_encode(w) + x
    return z + bytes(-len(z) % w)


def cshake256_state(x, name, custom):
    """A hash object whose digest(n) gives the first n bytes of cSHAKE256(x, name, custom), if name or custom is not empty."""
    h = hashlib.new("KECCAK-KMAC-256")
    h.update(bytepad(encode_string(name) + encode_string(custom), RATE))
    h.update(x)
    return h


def kmacxof256_state(key, x, custom):
    return cshake256_state(bytepad(encode_string(key), RATE) + x + right_encode(0), b"KMAC", custom)
