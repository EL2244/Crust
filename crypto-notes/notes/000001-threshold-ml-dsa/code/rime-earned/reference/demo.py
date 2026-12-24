"""A key on a row for tests and one signature, which OpenSSL verifies. A response may wait for credit first. Usage: python3 demo.py [ROW]"""
import os

from cryptography.hazmat.primitives.asymmetric import mldsa

from check import *

P = row(int(sys.argv[1]) if sys.argv[1:] else 202)
seed, quiet = seeds(os.urandom(32).hex()), lambda *_: None
keys = {FIXED: fixed_set.make, PIECES: pieces.make, GROUPS: groups.make_by_rounds}[P.kind](P, seed, quiet)[0]
w = World(keys, seed, [], quiet)
w.indices = best_indices
sig = w.sign(tuple(P.parties[:P.T]), 0, b"", b"a message")
getattr(mldsa, f"MLDSA{P.format}PublicKey").from_public_bytes(w.g.pk).verify(sig, b"a message")
print(f"{P.T} of {P.N} signed in {w.begun} sessions with {w.waits} waits, and OpenSSL accepts {len(sig)} bytes.")
