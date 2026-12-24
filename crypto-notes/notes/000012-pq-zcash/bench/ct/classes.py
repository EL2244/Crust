"""Classes for the inputs of the adapters (tools/ct/inputs.py)."""
import inputs


def classes(set, op, name, size, r):
    if name == "Key":  # hashed before use, so special values give ordinary keys
        return {k: f for k, f in inputs.octets(size, r).items() if k in ("random", "fixed", "0")}
    if name == "Words":  # a sampler's words; a word of ones escapes to the pool, which is the last 384 bytes

        def escapes(count):
            x = bytearray(r.randbytes(size))
            for i in r.sample(range((size - 384) // 4), count):
                x[4 * i : 4 * i + 4] = bytes([254 | r.getrandbits(1), 255, 255, 255])
            return bytes(x)

        return inputs.octets(size, r) | {f"escapes-{n}": lambda n=n: escapes(n) for n in (1, 2, 11, 13, 16, 17, 200)}
    if name in ("Ends", "Pair"):  # centred coefficients modulo 3329, four to a word that an allocator may take for an address
        word = lambda top=(): b"".join(
            x.to_bytes(2, "little", signed=True) for x in [r.randint(-1664, 1664) for _ in range(4 - len(top))] + list(top)
        )
        each = lambda f: lambda: b"".join(f() for _ in range(size // 8))
        one = lambda f, i: lambda: b"".join(f() if i == j else word() for j in range(size // 8))
        if name == "Pair":
            top = lambda low, high: lambda: word((r.randint(low, high),))[4:]
            fixed = word()[4:]
            c = {"random": top(-1664, 1664), "fixed": lambda: fixed, "0": lambda: bytes(4), "top-zero": top(0, 0)}
            return c | {"positive": top(1, 1664), "negative": top(-1664, -1)}
        low, fixed = lambda: word((r.randint(0, 1664), 0)), each(word)()
        return {
            "random": each(word),
            "fixed": lambda: fixed,
            "0": lambda: bytes(size),
            "low": each(low),
            "high": each(lambda: word((r.randint(-1664, -1), -1))),
            "tagged": each(lambda: word((256 * r.randint(1, 6),))),
            "mapped": each(lambda: r.randbytes(6) + b"\xd5\xad"),
        } | {f"low-{i}": one(low, i) for i in range(size // 8)}
    if name == "Lam":  # what the decoder reads
        bound = 1 << 20 if op == "decode" and not set.startswith("D87") else 8380417
        return inputs.vectors(-bound, bound, 256, 4, r)
