#!/usr/bin/env python3
"""Known answers for the code that reference.py loads, test vectors first, then keys, signatures and refusals.

The stateless trees are cut down, so that keys are quick to make. The refusals are tested on shrincs.py alone.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 answers.py    (a few seconds)
"""

import csv
from hashlib import sha256, sha384

from reference import load

S = load()
csv.field_size_limit(2**20)
for name in "verify.csv", "verify_long.csv":
    rows = list(csv.reader(open("../vectors/" + name)))[1:]
    for row in rows:
        key, message, ctx, signature = map(bytes.fromhex, row[:4])
        assert S.shrincs_verify(message, signature, ctx, key) == (row[4] == "TRUE"), row[5]
    print(f"{name}: {len(rows)} vectors have the results listed")

SMALL = dict(SPHX_LAYER_COUNT=7, SPHX_XMSS_HEIGHT=3, SPHX_FORS_HEIGHT=3)
S, OURS = load(**SMALL), load(open("shrincs.py").read(), **SMALL)
SEED, short = sha384(b"answers").digest(), lambda data: sha256(data).hexdigest()[:32]


def refused(function, *arguments):
    try:
        return function(*arguments) is None
    except ValueError:
        return True


for shape, depth in (0, 1), (0, 3), (0, 255), (1, 1), (1, 3):
    secret, public = S.shrincs_keygen(SEED, bytes([shape, depth]))
    assert S.shrincs_pubkey_from_seckey(secret) == public
    count = 2**depth if shape else depth + 1
    made = []
    for state, ctx, random in [(s, b"c" * (s % 3), None) for s in sorted({*range(min(count, 8)), count - 1})] + [
        (None, b"", None),
        (None, b"c" * 255, SEED[:16]),
    ]:
        made.append(S.shrincs_sign(b"message", ctx, secret, state, random))
        assert S.shrincs_verify(b"message", made[-1], ctx, public)
    assert all(refused(OURS.shrincs_sign, b"", b"", secret, state, None) for state in (-1, count, count + 1))
    assert all(refused(OURS.shrincs_sign, b"", bytes(256), secret, state, None) for state in (0, None))
    print(f"shape {shape}, depth {depth}: key {short(secret)}, {len(made)} signatures {short(b''.join(made))}")

for seed, structure in [(SEED, bytes(s)) for s in ((0, 0), (1, 0), (1, 65), (2, 1))] + [(SEED[1:], b"\0\1"), (SEED + b"\0", b"\0\1")]:
    assert refused(OURS.shrincs_keygen, seed, structure), structure
print("Used-up trees, long contexts, unknown structures and seeds of other lengths are refused.")
