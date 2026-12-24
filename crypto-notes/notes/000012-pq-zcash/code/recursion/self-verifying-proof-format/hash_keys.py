"""Count the hash keys of section 6 and Appendix B, for ranks 0 to 3, and test that
they are distinct, as Theorem 3 requires. Usage: hash_keys.py [REGISTRY_KEY_IN_HEX]"""

import sys
from blake3 import blake3

word = lambda x: x.to_bytes(8, "little")
derive = lambda context, data, n=32: blake3(data, derive_key_context=context).digest(n)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
cl = lambda i: derive("pq shielded test proof class", word(i))

# tag, steps of the transcript, greatest height of a tree
SHAPES = {"Pool": (1, 78, 13), "Big": (2, 130, 11), "Seal": (3, 72, 14), "Mid": (4, 113, 12)}
# id: rank, children, index bits, hiding
# fmt: off
FOLDS = {
    2: (0, 2, 42, 1), 4: (0, 1, 42, 1), 9: (0, 1, 54, 1), 10: (1, 1, 54, 1), 11: (2, 1, 54, 1), 6: (2, 2, 54, 1),
    7: (2, 1, 54, 1), 16: (2, 64, 54, 0), 17: (2, 8, 54, 0), 18: (2, 1, 54, 0), 19: (2, 1, 54, 1), 65: (3, 1, 54, 0),
}
# fmt: on


def uses():
    """(the word that derive_key takes, the half of its output, the offsets used with it)"""
    for tag, steps, height in SHAPES.values():
        for rank in range(4):
            w = 2**54 + 2**40 + 2**32 * tag + 2**12 * rank
            yield w, 0, [*range(height), 31]
            yield w, 1, range(1, steps + 1)
    for i, (rank, n, m, hiding) in FOLDS.items():
        first = -(-(11 * n + 19 * hiding) // 124)
        yield 6 * 2**54 + 2**40 + 2**32 * i + 2**12 * rank, 1, range(1, first + m + 1)


count = 3 + sum(len(offsets) for _, _, offsets in uses())
print("hash keys in use:", count)
print("offsets cl(0) to cl(130) distinct:", len({cl(i) for i in range(131)}) == 131)
if len(sys.argv) > 1:
    key = bytes.fromhex(sys.argv[1])
    keys = {derive("pq shielded test" + name, b"") for name in ("agg", "fp", "fc")}
    for w, half, offsets in uses():
        k = derive("pq shielded test proof keys", word(w) + key, 64)[32 * half : 32 * half + 32]
        keys |= {xor(k, cl(i)) for i in offsets}
    print("distinct under the registry key", sys.argv[1] + ":", len(keys) == count)
