#!/usr/bin/env python3
"""The values that unit tests of pingo hold as literals, formed again by the scripts behind the proofs.

Run: python3 pins.py claim     src/relation.rs, vector_of_the_claim, from vectors of calc/variants/_shared_proof.py
     python3 pins.py late      src/relation/late.rs, both vectors, from _adaptive_proof.py and _adaptive.py
     python3 pins.py squares   src/squares.rs, vector_of_squares, from three and four of _shared_fixed.py
Each printed line lists words that stand in a row in the file, and tools/reference.py looks for them there.
The scripts share no code with the crate. They follow the proofs and not the specifications, and they fix the same
order of places as the crate does. The inputs are those of the tests, written here again.
"""
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.append(str(Path(__file__).resolve().parents[3] / "calc" / "variants"))
P = 2**255 - 19
many = lambda values: np.array(list(values), dtype=object)
text = lambda v: (int(v) % P).to_bytes(32, "little").hex()
at_three = lambda v: sum(int(a) * pow(3, i, P) for i, a in enumerate(v))


def claim(vectors, entries, weights, b):
    """X, Y and Z on the inputs of the tests, for a row with this B."""
    from _shared_fixed import row
    x = many((1 - 2 * (i % 2)) * (i * i + 1) * 3 ** (i % 40) for i in range(entries))
    kappa, sums = many(7 * t * t - 900 for t in range(128)), many(5 * l + 2 for l in range(13))
    c = np.zeros(256, dtype=object)
    for e in range(49):
        c[5 * e + e % 3] = -1 if e % 3 == 0 else 1
    rotation = many([(i * j * 31 + 7 * i + j) % 2**25 - 2**24 for j in range(257)] for i in range(257))
    bound, half, theta = (int(v) for v in row(Fraction(b)))
    public = dict(c=c, O=rotation, shift=123456789, o=4321, B=bound, half=half, tol=theta)
    return vectors(x, kappa, sums, 77, public, [pow(i + 2, 50, P) for i in range(weights)])


part = sys.argv[1]
if part == "claim":
    import _shared_proof as proof
    x, y, z = claim(proof.vectors, len(proof.SIZES), 37, "0.0845")
    print(text(at_three(x)), text(at_three(y)), text(z))
elif part == "late":
    import _adaptive_proof as proof
    x, y, z = claim(proof.vectors, len(proof.SIZES), 38, "0.0845")
    print(text(at_three(x)), text(at_three(y)), text(z))
    assert proof.CENTRE[257] == 2**31 and proof.CENTRE[274] == 0
    print("want", *proof.CENTRE[258:274])
    sizes = proof.SIZES[256:275]
    assert len(set(sizes[3:17])) == 1
    print(*sizes[:3], sizes[3], 14, *sizes[17:], "concat")
    print("ENTRIES", sum(proof.SIZES), len(proof.SIZES))
elif part == "squares":
    from _shared_fixed import TRIES, four, three
    print("three 305977 NORM three 13287913 PAD", *three(305977, 20), *three(13287913, 24))
    print("three 4 64000 1579 1 RADIUS", *three(4 * 64000 * 1579 + 1, 34, TRIES["radius"]))
    print("four 4294967295 4294967295", *four(4294967295**2))
    first, *others = four(2**60 + 1)
    print("four 1 60 1", 1 if first & (first - 1) == 0 else first, first.bit_length() - 1, *others)
else:
    sys.exit(__doc__)
