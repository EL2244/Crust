"""Classes of inputs for the adapter (tools/ct/inputs.py). The name of an input ends in its kind (tools/ct/src/lib.rs)."""
import inputs

Q = {"q31": 2146959361, "q48": 281255933378561}
P = 0x2c32c4c5806ce44f3d7db68df09fb7b963718c7769964d9bf4b583e3f46c08832b00fddeaed35ad896df11fb1ece06cf70644b00fe7e374c66dd73133d71eb832916c055c244d10bbeefa98c5e7d52548f7a01
UNDO = pow(2, -29 * 24, P)  # an element is held as x 2^(29 * 24), so this factor gives the limbs the pattern
FEW = "random", "fixed", "0", "high", "-1", "ends", "sparse", "limbs:-1", "small", "address"


def long(op):
    return op.startswith(("step_", "api_", "app_", "x86_", "key", "load", "client", "server", "nizk")) or op in ("pw_harden", "pw_door", "tok_client", "fp_inv", "fp_all")


def field(count, r):
    c = {k: f for k, f in inputs.patterns(P, r).items() if k in ("random", "1", "-1", "1/2")} | {"0": lambda: 0}
    c |= {"limbs:" + k: lambda f=f: f() * UNDO % P for k, f in inputs.patterns(P, r, (29,)).items() if k != "random"}
    c = {k: lambda f=f: b"".join(f().to_bytes(96, "little") for _ in range(count)) for k, f in c.items()}
    return c | {"fixed": lambda one=c["random"](): one}


def every(kind, size, r):
    if kind == "change":  # added to a valid key
        return {"random": lambda: bytes(size), "one-bit": lambda: b"\1" + bytes(size - 1)} | {f"other-{i}": lambda: r.randbytes(size) for i in range(4)}
    if kind == "near":  # the first byte that differs
        at = lambda i: lambda: bytes(i) + b"\1" + r.randbytes(size - i - 1)
        return {"random": at(0), "0": lambda: bytes(size), "second": at(1), "middle": at(size // 2)}
    if kind == "field":
        return field(size // 96, r)
    if kind == "bytes" or size == 8 and kind == "words":
        return inputs.octets(size, r)
    low, high = {"words": (0, 2 ** 64 - 1), "s17": (-2 ** 16, 2 ** 16 - 1), "s48": (-2 ** 47, 2 ** 47 - 1)}.get(kind) or (0, Q[kind] - 1)
    c = inputs.vectors(low, high, size // 8, 8, r)
    if kind in Q:  # short vectors, as in witnesses
        c["small"] = lambda: b"".join((r.randint(-2, 2) % Q[kind]).to_bytes(8, "little") for _ in range(size // 8))
    if kind in ("q48", "words"):  # words that look like pointers (prepare in src/lib.rs)
        c["address"] = lambda: b"".join(r.randbytes(6) + b"\xd5\xad" for _ in range(size // 8))
    if kind not in Q or size > 8192:  # faster; the case reduces
        c["random"] = lambda: r.randbytes(size)
    if low == 0:
        del c["low"]
    return c


def classes(set, op, name, size, r):
    c = every(name[1:], size, r)
    return {k: f for k, f in c.items() if k in FEW or name[1:] in ("near", "change")} if long(op) else c


def relations(set, op, plain, r):
    """All secrets are zero at once; the first two are equal or, in F_p, opposite."""
    sizes = [len(x) for x in plain()]
    c = {"zeros": lambda: [bytes(n) for n in sizes]} if len(sizes) > 1 and not op.startswith(("api_", "app_")) else {}
    second = lambda f: lambda: (lambda x: [x[0], f(x[0])] + x[2:])(plain())
    if sizes[:1] == sizes[1:2] and "near" not in op:
        c["equal"] = second(lambda a: a)
    if op in ("fp_add", "fp_mul"):
        c["opposite"] = second(lambda a: (P - int.from_bytes(a, "little")).to_bytes(96, "little"))
    return c
