#!/usr/bin/env python3
"""Operations on words in a P-521 multiplication on nine limbs of 58 bits, with 54 and with 36 word products.
First the two forms as programs, run on random limbs and checked modulo p, with the sums of each block made apart (../scalar-fields/p521.py shares them).
Then the kernels that bench/ablations/scalar times, counted as its generator writes them."""
import collections, os, random, sys

p, W = 2**521 - 1, 58
value = lambda a: sum(x << W * i for i, x in enumerate(a)) % p


def run(nested, rng):
    a, v = ([rng.getrandbits(W) for _ in range(9)] for _ in "av")
    n, memo = collections.Counter(), {}
    def op(kind, x, name=None):
        if name not in memo: n[kind] += 1
        if name: memo[name] = x
        return x
    m = lambda name, f: memo[name] if name in memo else op("matrix", f(), name)
    T = lambda l: a[l] if l >= 0 else m(("T", l), lambda: 2 * a[l + 9])                   # diagonals of the matrix
    U = lambda l: m(("U", l), lambda: m(("u", l), lambda: T(l - 3) + T(l)) + T(l + 3) if l >= 3 else U(l + 3) + a[l + 6])      # T(l - 3) + T(l) + T(l + 3)
    def put(col, k, x, sign=1): col[k] = sign * x if col[k] is None else op("128-bit additions", col[k] + sign * x)
    def block(M, at, x, col):
        """col += (M(at + i - j)) x for three rows"""
        mul = lambda s, t: op("word products", s * t)
        if not nested:
            for i in range(3):
                for j in range(3): put(col, i, mul(M(at + i - j), x[j]))
            return
        mid = op("matrix", M(at - 1) + M(at))
        sums = [op("matrix", mid + M(at - 2)), op("matrix", mid + M(at + 1)), op("matrix", op("matrix", M(at) + M(at + 1)) + M(at + 2))]
        for i in range(3): put(col, i, mul(sums[i], x[2 - i]))
        for i, j, d, plus, less in ((1, 2, -1, 0, 1), (0, 2, 0, 0, 2), (0, 1, 1, 1, 2)):
            e = mul(M(at + d), op("vector", x[i] - x[j])); put(col, plus, e); put(col, less, e, -1)
    gap = lambda i, j: [op("vector", v[i + y] - v[j + y]) for y in range(3)]
    E, F, H, *C = ([None] * 3 for _ in range(6))
    for at, i, j, col in ((-3, 3, 6, E), (0, 0, 6, F), (3, 0, 3, H)): block(T, at, gap(i, j), col)
    for g in range(3):
        block(U, 3 * g - 3, v[6 - 3 * g:9 - 3 * g], C[g])
        for e, sign in (((E, 1), (F, 1)), ((H, 1), (E, -1)), ((F, -1), (H, -1)))[g]:
            for x in range(3): put(C[g], x, e[x], sign)
    assert value(C[0] + C[1] + C[2]) == value(a) * value(v) % p
    return n


def generated(field):
    import gen
    _, _, program = gen.make(f"p521-product-chain/{field}/inl")
    n = collections.Counter()
    def walk(items):
        for b in items:
            if isinstance(b, (tuple, list)): walk(b)
            elif getattr(b, "weight", 0):
                n.update(x.op for x in b.nodes); n["acc"] -= len({x.group["id"] for x in b.nodes if x.group})      # the first term of a sum is free
    walk(program.main)
    assert program.cost == sum(n.values()) + n["acc"]
    return n, program.cost


if __name__ == "__main__":
    rng, kinds = random.Random(1), ("word products", "128-bit additions", "matrix", "vector")
    print(f"{'form':26}" + "".join(f"{k:>19}" for k in kinds))
    rows = {}
    for name, nested in (("54", 0), ("36, blocks apart", 1)):
        for _ in range(200): rows[name] = n = run(nested, rng)
        print(f"{name:26}" + "".join(f"{n[k]:19}" for k in kinds))
    for name in list(rows)[1:]:
        d = {k: rows[name][k] - rows["54"][k] for k in kinds}
        print(f"{name}: {-d['word products']} word products fewer; {d['matrix'] + d['vector']} operations more, {d['matrix']} of them in the matrix operand")
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../bench/ablations/scalar"))
    (x, cx), (y, cy) = generated("t54"), generated("n36")
    print("\ntest kernels, by kind of node (acc: a 128-bit addition, two operations)\n" + f"{'':8}" + "".join(f"{k:>7}" for k in sorted(x | y)) + f"{'total':>7}")
    for name, n, c in (("t54", x, cx), ("n36", y, cy)): print(f"{name:8}" + "".join(f"{n[k]:7}" for k in sorted(x | y)) + f"{c:7.0f}")
