"""The verifier of _mldsa65.py against the test cases of common/mldsa.

Run: python3 randomness-verifier.py
The other randomness-*.py scripts call a forgery valid if this verifier accepts it.
"""
from pathlib import Path

from _mldsa65 import verify

cases = Path(__file__).resolve().parents[2] / "common/mldsa/vectors/cases.txt"
lines = [line.split() for line in cases.read_text().splitlines() if line and not line.startswith("#")]
named = {f[1]: f[2] for f in lines if f[0] == "key"}
value = lambda x: b"" if x == "-" else bytes.fromhex(named[x[1:]] if x[0] == "@" else x)
for f in lines:
    if f[:2] == ["verify", "65"]:
        pk, ctx, message, sig = map(value, f[3:7])
        got = verify(pk, message, sig, ctx)
        assert got == (f[7] == "1")
        print(f[2], "accepted" if got else "refused")
        if got:
            for name, place in (("hash", 0), ("response", 100), ("hint", 3250)):
                changed = sig[:place] + bytes([sig[place] ^ 1]) + sig[place + 1:]
                assert not verify(pk, message, changed, ctx)
                print(f"  control: one bit of the {name} changed, refused")
