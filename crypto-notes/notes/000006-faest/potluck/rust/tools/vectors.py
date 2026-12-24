#!/usr/bin/env python3
"""Print known-answer vectors made by the Python signer in faest.py.

The output with the default options is crates/faest/tests/vectors.txt. Each
line is "variant set k x y rho digest message", with the values in hexadecimal.
The digest is 32 bytes of SHAKE128 of the signature, and "-" is the empty
message.
"""

import argparse
import hashlib
import itertools

import faest

# The vectors of each variant and set cycle through an empty message, a short one, and one
# that is longer than a 168-byte block of SHAKE128.
MESSAGE_LENGTHS = (range(1), range(1, 65), range(169, 425))


def make_vector(seed, variant, name, index):
    """Return one line. The first vector of each variant and set has rho = 0."""
    def sample(purpose, length):
        label = f"{variant} {name} {index} {purpose} {seed}"
        return hashlib.shake_128(label.encode()).digest(length)

    candidates = (sample(f"k{attempt}", 16) for attempt in itertools.count())
    k = next(k for k in candidates if k[0] & 3 != 3)
    x = sample("x", 16)
    rho = sample("rho", 16) if index > 0 else bytes(16)
    lengths = MESSAGE_LENGTHS[index % len(MESSAGE_LENGTHS)]
    message = sample("message", lengths[sample("length", 1)[0] % len(lengths)])

    p = faest.PARAMETER_SETS[name]
    pk = faest.public_key(p, k, x)
    signature = faest.sign(variant, p, k, pk, message, rho)
    if not faest.verify(variant, p, pk, message, signature):
        raise AssertionError(f"{variant} {name} {index} does not verify")
    digest = hashlib.shake_128(signature).digest(32)
    values = (k, x, pk[16:], rho, digest, message)
    return " ".join([variant, name] + [value.hex() or "-" for value in values])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", default="0",
                        help="any text; it determines all inputs (default: 0)")
    parser.add_argument("--count", type=int, default=3,
                        help="vectors for each variant and set (default: 3)")
    arguments = parser.parse_args()

    print("# variant set k x y rho SHAKE128(signature) message")
    for variant, name, index in itertools.product(
            faest.VARIANTS, faest.PARAMETER_SETS, range(arguments.count)):
        print(make_vector(arguments.seed, variant, name, index), flush=True)


if __name__ == "__main__":
    main()
