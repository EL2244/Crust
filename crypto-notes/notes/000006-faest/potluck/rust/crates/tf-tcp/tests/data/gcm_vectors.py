"""Prints gcm_vectors.txt, using OpenSSL's AES-GCM through the cryptography package.

Each line has the lengths of the associated data and the plaintext, the tag, and a hash of the
ciphertext. The inputs are the SHAKE128 stream of the two lengths as they are printed.
"""
from hashlib import shake_128
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

for n in [0, 1, 15, 16, 17, 127, 128, 129, 255, 256, 257, 1000, 4079, 4096, 65536, 1100001]:
    for a in [0, 12, 33]:
        stream = shake_128(f"{a} {n}".encode()).digest(28 + a + n)
        sealed = AESGCM(stream[:16]).encrypt(stream[16:28], stream[28 + a:], stream[28:28 + a])
        print(a, n, sealed[n:].hex(), shake_128(sealed[:n]).hexdigest(16))
