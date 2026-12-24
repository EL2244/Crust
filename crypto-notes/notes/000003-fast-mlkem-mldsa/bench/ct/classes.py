import os, random
import inputs

FEW = "random", "0", "-1", "one-bit", "fixed"


def classes(set, op, name, size, r):
    some = lambda c, *names: {k: c[k] for k in names}
    if name == "S2" and os.environ.get("OTHER"):  # for word.py: other values of c t0 under the same challenge
        real, q = classes(set, op, "S1", size, r), random.Random(5)
        one = bytes(q.randint(-4, 4) % 256 for _ in range(size))
        return real | {"random": lambda: bytes(x if i % 32 > 3 else y for i, (x, y) in enumerate(zip(real["random"](), one)))}
    if name == "S":  # the private vector of ML-KEM, as NTT
        return some(inputs.vectors(0, 3328, size // 2, 2, r), "random", "0", "high", "middle", "ends", "sparse", "equal", "fixed")
    if name in ("S1", "S2"):
        eta = 4 if set == "mldsa65" else 2
        return some(inputs.vectors(-eta, eta, size, 1, r), "random", "0", "low", "high", "ends", "sparse", "fixed")
    if name == "T0":
        return some(inputs.vectors(-4095, 4096, size // 2, 2, r), "random", "0", "low", "high", "ends", "sparse")
    if name == "Seed":
        return some(inputs.octets(size, r), "random")
    if set == "sha3":  # also words that have the form of low and of high addresses
        words = lambda f: lambda: b"".join(f(r.getrandbits(47)).to_bytes(8, "little") for _ in range(size // 8 + 1))[:size]
        return inputs.octets(size, r) | {"low-addresses": words(lambda x: x), "high-addresses": words(lambda x: 2 ** 64 - 1 - x)}
    return some(inputs.octets(size, r), *FEW, *["0101", "bytes-equal", "words-equal", "sparse", "high-half-zero"] * (name == "M"))


def relations(set, op, plain, r):
    """Valid ciphertexts of chosen messages."""
    if not op.startswith("decaps"):
        return {}
    valid = lambda m: lambda: (lambda a: [b"\1"] + a[1:3] + [m] + a[4:])(plain())
    return {"valid-m-0": valid(bytes(32)), "valid-m-ones": valid(b"\xff" * 32), "valid-m-fixed": valid(r.randbytes(32))}
