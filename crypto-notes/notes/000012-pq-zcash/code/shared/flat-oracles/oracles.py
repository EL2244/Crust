# oracles.py: the oracles of oracles.h, from hashlib and the blake3 package. BLAKE2B_CHAIN=1 in the environment selects the BLAKE2b chain.
import hashlib, os
from blake3 import blake3
BLAKE2B_CHAIN = os.environ.get('BLAKE2B_CHAIN', '0') not in ('', '0')

def chain(a, label, d, n):
    """The first n bytes of the chain's answer for the oracle's byte a, a 40-byte label and the input d."""
    assert len(label) == 40 and len(d) < 80 << 32
    k = max(len(d) - 1, 0) // 80; r = len(d) - 80 * k; slot = label
    head = lambda i, num: bytes([a, (i == 0) + 2 * (i == k), r if i == 0 else 0, 0]) + num.to_bytes(4, 'little')
    data = lambda i: d[r + 80 * (i - 1):r + 80 * i] if i else d[:r].ljust(80, b'\0')
    for i in range(k): slot = hashlib.blake2b(head(i, i) + slot + data(i)).digest()[:40]
    return b''.join(hashlib.blake2b(head(k, j) + slot + data(k)).digest() for j in range((n + 63) // 64))[:n]

def keyed(a, text, d, n, use_chain):
    label = text.ljust(40).encode()
    return chain(a, label, d, n) if use_chain else blake3(d, key=label[:32]).digest(n)

def g(role, d, n=32, use_chain=BLAKE2B_CHAIN): return keyed(1, 'pq ledger G ' + role, d, n, use_chain)
def g_key(role, d, n=32, use_chain=BLAKE2B_CHAIN): return keyed(3, "pq ledger G'' " + role, d, n, use_chain)
def g_long(place, d, use_chain=BLAKE2B_CHAIN): return chain(2, place.ljust(40), d, 32) if use_chain else hashlib.blake2b(d, digest_size=32, person=place).digest()
def g_short(person, block): assert len(block) == 128; return hashlib.blake2b(block, person=person).digest()
