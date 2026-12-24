#!/usr/bin/env python3
"""calls.py TEXT : what a circuit forces on the length, flags and counter of each BLAKE3 call, whatever the witness.

Each value is kept as an affine form over GF(2^64) in atoms (variables and outputs of nonlinear operations). The checks of the
statement that are linear are solved for the variables, so that a counter becomes a constant plus multiples of bits. That bounds the bits of the counter that a witness can change. The Lean test ties the circuit file to this text.
"""
import collections
import sys

ONES = 2**64 - 1


def mul(a, b):
    r = 0
    while b:
        t = b & -b
        r ^= a * t
        b ^= t
    while r >> 64:
        h = r >> 64
        r = r & ONES ^ h ^ h << 1 ^ h << 3 ^ h << 4
    return r


def inverse(a):
    r = 1
    for _ in range(63):
        a = mul(a, a)
        r = mul(r, a)
    return r


def add(f, g, c=1):
    o = dict(f)
    for k, v in g.items():
        v = o.pop(k, 0) ^ (v if c == 1 else mul(v, c))
        if v:
            o[k] = v
    return o


def read(path):
    """The calls, the linear checks, the atoms that are bits, the squarings and the outputs of calls. The atom 0 is the constant 1."""
    calls, checks, bits, squares, outputs, part = [], [], set(), [], set(), 0
    for line in open(path):
        head, _, args = line.partition(":")
        w, a = head.split(), [int(x) for x in args.split()]
        op = w[0]
        if op == "part":
            part, regs = part + 1, []
        if op in ("circuit", "place", "part", "unit", "seed", "fix", "pub", "port"):
            continue
        arg = [regs[r][0] for r in a]
        atom = lambda j: {(part, len(regs), j): 1}
        var = lambda j: {(part, "v", int(w[1]) + j): 1}
        if op == "zero":
            checks.append(arg[0])
            continue
        if op == "out":
            out = [regs[a[0]][int(w[1])]]
        elif op == "cst":
            out = [{0: int(w[1])} if int(w[1]) else {}]
        elif op == "xor":
            out = [{}]
            for f in arg:
                out = [add(out[0], f)]
        elif op == "sc":
            out = [add({}, arg[0], int(w[1]))]
        elif op == "not":
            out = [add(arg[0], {0: 1})]
        elif op in ("var", "bit", "bit1"):
            out = [var(0)]
        elif op == "dig":
            out = [var(0), var(1), var(2)] + [atom(j) for j in range(3, 7)]
        else:
            out = [atom(j) for j in range(64 if op == "bits" else 8)]
        if op in ("bit", "bit1", "dig", "bits"):
            bits.update(k for f in out for k in f)
        if op == "dot" and len(a) % 2 and not any(x and y for x, y in zip(arg[:-1:2], arg[1::2])):  # a copy
            out = [arg[-1]]
        if op == "fdot" and len(a) == 10 and a[:3] == a[3:6]:
            squares.append((arg, out))
        if op in ("call", "node", "tri"):
            calls.append((part, op, int(w[1]) if op == "call" else 64, int(w[2] if op == "call" else w[1]), arg[0], arg[1]))
            outputs.update(k for f in out for k in f)
        regs.append(out)
    return calls, checks, bits, squares, outputs


def main(path):
    calls, checks, bits, squares, outputs = read(path)
    zero = {next(iter(f)) for f in checks if len(f) == 1}
    for arg, out in squares:  # b b + b = 0 in the first coordinate of (b, 0, 0)^2, or the test of three bits
        x, y, z, c = arg[0], arg[1], arg[2], arg[6:9]
        if all(next(iter(f)) in zero for f in out[:3]) and c == [x, z, add(y, z)]:
            bits.update(k for f in (x, y, z) if len(f) == 1 for k in f)
    solved = {}

    def reduce(f):
        while True:
            k = next((k for k in f if k in solved), None)
            if k is None:
                return f
            f = add(f, solved[k], f[k])

    for f in checks:
        if len(f) <= 8:
            f = reduce(f)
            k = next((k for k in f if k and k[1] == "v" and k not in bits), None)
            if k:
                solved[k] = add({}, f, inverse(f[k]))
    census = collections.Counter()
    keys = collections.Counter()
    for part, op, length, flags, t, cv in calls:
        names = set(cv) - {0}
        keys[part, "constant" if not names else "constant picked by a bit" if names <= bits else "output of a call" if names <= outputs else "data"] += 1
        t = reduce(t)
        free = 0
        for k, c in t.items():
            free |= 0 if k == 0 else c if k in bits else ONES
        width = free.bit_length()
        census[part, length, flags, (t.get(0, 0) >> 48) if width <= 48 else None, t.get(0, 0) >> 32 & 15 if width <= 32 else None, "0" if not t else "low %d bits free" % width if free else "fixed"] += 1
    print("part\tlength\tflags\tdomain\tkind\tcounter\tcalls")  # domain = top 16 bits of the counter
    for k, n in sorted(census.items(), key=str):
        print(k[0], k[1], k[2], hex(k[3]) if k[3] is not None else "free", k[4], k[5], n, sep="\t")
    print("chaining values:", ", ".join(f"part {p} {k} {n}" for (p, k), n in sorted(keys.items())))
    keyed = [k for k in census if k[1:3] == (64, 27)]
    print("no call can lie on the batch's slice (length 64, flags 27, domain 0):", all(k[3] for k in keyed))
    print("only the history proof's verifier calls its slice:", all(k[0] == 2 for k in keyed))


if __name__ == "__main__":
    main(sys.argv[1])
