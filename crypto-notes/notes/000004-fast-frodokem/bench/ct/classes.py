"""Classes of inputs for whole.rs and parts.rs (tools/ct/inputs.py at the root of the repository)."""
import numpy as np
import inputs

CDF = {640: (4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766),
       976: (5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766),
       1344: (9142, 23462, 30338, 32361, 32725, 32765)}
BITS = {640: (15, 2), 976: (16, 3), 1344: (16, 4)}  # D and B
level = lambda set: int(set.split("-")[0])
words = lambda v: np.asarray(v).astype("<u2").tobytes()
generator = lambda r: np.random.default_rng(r.getrandbits(64))


def noise(n, count, g):
    w = g.integers(0, 65536, count)
    return np.searchsorted(CDF[n], w >> 1) * (1 - 2 * (w & 1))


def small(n, count, r):
    """Matrices of noise: the reference follows the error distribution."""
    g, d = generator(r), len(CDF[n])
    fixed, at = noise(n, count, g), np.arange(count)
    c = {"random": lambda: noise(n, count, g), "fixed": lambda: fixed, "0": lambda: 0 * at, "1": lambda: 0 * at + 1, "-1": lambda: 0 * at - 1,
         "high": lambda: 0 * at + d, "low": lambda: 0 * at - d, "ends": lambda: d * g.choice((-1, 1), count),
         "uniform": lambda: g.integers(-d, d + 1, count), "positive": lambda: abs(noise(n, count, g)),
         "negative": lambda: -abs(noise(n, count, g)), "sparse": lambda: noise(n, count, g) * (g.random(count) < 1 / 16),
         "half-zero": lambda: noise(n, count, g) * (2 * at < count)}
    return {k: lambda f=f: words(f()) for k, f in c.items()}


def wide(count, r):
    """Long vectors of words modulo 2^16."""
    g, at = generator(r), np.arange(count)
    any, fixed = lambda: g.integers(0, 65536, count), g.integers(0, 65536, count)
    c = {"random": any, "fixed": lambda: fixed, "0": lambda: 0 * at, "-1": lambda: 0 * at - 1, "top": lambda: 0 * at + 32768,
         "equal": lambda: 0 * at + any()[0], "small": lambda: any() % 25 - 12, "half-zero": lambda: any() * (2 * at < count)}
    return {k: lambda f=f: words(f()) for k, f in c.items()}


def classes(set, op, name, size, r):
    n = level(set)
    if name == "Words":
        return pointers(n, size, r)
    if name == "St" and op == "excess":
        g = generator(r)
        out = lambda i: lambda: words(np.where(np.arange(size // 2) == i, 13, noise(n, size // 2, g)))
        return small(n, size // 2, r) | {"out-first": out(0), "out-last": out(size // 2 - 1), "any": lambda: r.randbytes(size)}
    if name in ("St", "E"):
        return small(n, size // 2, r)
    if size > 4096:
        return wide(size // 2, r)
    if name == "R":
        g, cdf = generator(r), np.array(CDF[n])
        near = lambda k: lambda: words(2 * (g.choice(cdf, size // 2) + k) + g.integers(0, 2, size // 2))
        return inputs.octets(size, r) | {"at-steps": near(0), "above-steps": near(1), "to-zero": lambda: words(g.integers(0, 2 * cdf[0], size // 2))}
    if name == "Draw":  # draws that are accepted: no 16 aligned zeros
        mend = lambda x: b"".join(x[i:i + 16] if any(x[i:i + 16]) else b"\1" + x[i + 1:i + 16] for i in range(0, size, 16))
        return {k: lambda f=f: mend(f()) for k, f in inputs.octets(size, r).items()}
    if name == "Tail":
        return tails(n, size, r)
    if "-" in set:  # whole operations hash these inputs first, and fewer classes give finer limits
        c = inputs.octets(size, r)
        return {k: c[k] for k in ("random", "fixed", "0", "-1", "one-bit", "0101", "low-half-zero", "words-equal")}


def pointers(n, size, r):
    """Words that an allocator may take for addresses. allocator.rs replaces those that end with add5 or add6."""
    g, fixed = generator(r), r.randbytes(size)
    each = lambda f: lambda: b"".join(f() for _ in range(size // 8))
    end = lambda x: each(lambda: r.randbytes(6) + x)
    return {"random": lambda: r.randbytes(size), "fixed": lambda: fixed, "0": lambda: bytes(size), "noise": lambda: words(noise(n, size // 2, g)),
            "mapped": end(b"\xd5\xad"), "mapped-48": end(b"\xd6\xad"), "low": each(lambda: (r.getrandbits(46) | 1 << 40).to_bytes(8, "little")),
            "high": end(b"\xff\xff"), "tagged": each(lambda: r.randbytes(6) + bytes([0, r.randrange(1, 128)]))}


def tails(n, size, r):
    """c2 and the salt of a ciphertext with c1 = 0. The call before decoded the message 0 with the salt 0."""
    d, b = BITS[n]
    salt = size - 8 * d
    pack = lambda m: sum(v << (d - b) << d * (63 - i) for i, v in enumerate(m)).to_bytes(8 * d, "big")
    fresh = lambda: pack([r.randrange(1 << b) for _ in range(64)])
    return {"random": lambda: fresh() + r.randbytes(salt), "same": lambda: bytes(size), "message": lambda: fresh() + bytes(salt),
            "salt": lambda: bytes(8 * d) + r.randbytes(salt), "first-bit": lambda: pack([1] + [0] * 63) + bytes(salt),
            "last-bit": lambda: pack([0] * 63 + [1]) + bytes(salt), "ones": lambda: pack([(1 << b) - 1] * 64) + bytes(salt)}


def relations(set, op, plain, r):
    flip = lambda x, i, bit=1: x[:i] + bytes([x[i] ^ bit]) + x[i + 1:]
    pair = lambda f: lambda: (lambda x: [x, f(x)])(plain()[0])
    if op in ("difference", "difference_long", "bytes_eq"):
        return {"equal": pair(lambda x: x), "first": pair(lambda x: flip(x, 0)), "last": pair(lambda x: flip(x, len(x) - 2)),
                "top": pair(lambda x: flip(x, len(x) - 1, 128)), "any": pair(lambda x: flip(x, r.randrange(len(x))))}
    if op == "decode":  # C - M is a message with noise, or lies where the rounding turns
        (d, b), g = BITS[level(set)], generator(r)
        less = lambda f: pair(lambda c: words(np.frombuffer(c, "<u2").astype(int) - f()))
        err, step = lambda: g.integers(-500, 500, 64), 1 << (d - b)
        return {"equal": less(lambda: 0), "message": less(lambda: g.integers(0, 1 << b, 64) * step + err()), "zero": less(err),
                "ones": less(lambda: err() - step), "below-turn": less(lambda: g.integers(0, 1 << b, 64) * step + step // 2 - 1),
                "at-turn": less(lambda: g.integers(0, 1 << b, 64) * step + step // 2)}
    if op == "select":
        return {"equal": lambda: (lambda x: [x[0], x[1], x[1]])(plain())}
    return {}
