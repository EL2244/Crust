"""A key and sessions at a short row until each of two signer sets signs: python3 demo.py [row]. Two verifiers test the signatures."""
import sys
from hashlib import shake_256

from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from rows import TESTS
from signer import *


def fresh(label, size): return shake_256(label.encode()).digest(size)


P = row(int(sys.argv[1]) if sys.argv[1:] else max(TESTS))
parties, _ = group(P, {i: fresh(f"seed/{i}", 64) for i in range(1, P.N + 1)}, {i: fresh(f"run/{i}", 32) for i in range(1, P.N + 1)})
pk = parties[1].g.pk
for x in parties.values():
    x.approves = lambda *asked: asked == (parties[1].g.gid, b"context", b"message")
for S in sets(P, P.T)[0], sets(P, P.T)[-1]:
    for s in range(200):
        sig = session([parties[i] for i in S], fresh(f"session/{S}/{s}", 32), [fresh(f"commit/{S}/{i}/{s}", 48) for i in S], b"context", b"message")
        print("set", S, "session", s, "att", parties[S[0]].counts.att, "res", parties[S[0]].counts.res, flush=True)
        if sig:
            break
    assert fips.verify(65, pk, b"context", b"message", sig) and not fips.verify(65, pk, b"context", b"massage", sig)
    MLDSA65PublicKey.from_public_bytes(pk).verify(sig, b"message", b"context")
print("signed and verified")
