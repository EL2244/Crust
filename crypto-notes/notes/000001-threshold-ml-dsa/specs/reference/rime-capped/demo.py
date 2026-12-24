"""A key and sessions at a short row until one signs: python3 demo.py [row]. Two verifiers test the signature."""
import sys
from hashlib import shake_256

from party import *


def fresh(label, size=32): return shake_256(label.encode()).digest(size)


P = row(int(sys.argv[1]) if sys.argv[1:] else 255)
seeds = {i: fresh(f"identity/{i}") for i in range(1, P.T + 1)}
description = describe(P.number, b"test", [identity(s)[0] for s in seeds.values()])
data = KeyGen(description, seeds, {i: fresh(f"run/{i}") for i in seeds})
parties = [Party(Recover(s, description, data)) for s in seeds.values()]
print("draws", [x.key.r for x in parties])
for s in range(200):
    sig = session(parties, fresh(f"session/{s}"), [fresh(f"commit/{i}/{s}", 48) for i in seeds], b"context", b"message")
    print("session", s, "att", parties[0].counts.att, "res", parties[0].counts.res, flush=True)
    if sig:
        break
pk = parties[0].g.pk
assert fips.verify(65, pk, b"context", b"message", sig) and not fips.verify(65, pk, b"context", b"massage", sig)
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
MLDSA65PublicKey.from_public_bytes(pk).verify(sig, b"message", b"context")
print("signed and verified")
try:  # The same sessions again, on a message that the parties do not approve.
    for s in range(s + 1):
        session([Party(x.key) for x in parties], fresh(f"session/{s}"), [fresh(f"commit/{i}/{s}", 48) for i in seeds], b"context", b"message", approved=b"other")
    sys.exit("an unapproved message was served")
except Abort:
    print("an unapproved message is refused")
