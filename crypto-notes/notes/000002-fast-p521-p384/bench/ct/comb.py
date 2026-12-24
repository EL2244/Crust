"""Classes of inputs for signed combs, part of the narrow set (kinds.py, classes.py).

A signed comb computes [d]P from u = d/2 + (2^positions - 1 - n)/2 - 2^columns: bit i of u is the sign of 2^i, and the sum starts
at 2P, which the doublings bring to 2^(columns + 1) P.  Position columns * t + j belongs to tooth t and column j; table m has the teeth from m * teeth // count on.
The layouts of code/small/c/layouts.c begin at the last column instead (join), with 2^(shift - 1) in place of 2^columns if the last table has a further tooth 2^shift, and else 0.
For code that recodes otherwise these are further patterns of equal and opposite digits.  With one table, tables-equal and sides-equal are random digits,
and the point "side" is a single entry.
"""
from solved import special, times

# (columns, tables) for [k]G, signing and stored peer tables in Go, by the field (shapes in go/ecdsa.go); layout.c prints those of C and Rust
KEPT = {"P-384": {"go": (4, 16), "go-ifma": (8, 8), "go-avx2": (8, 7), "go-neon": (4, 14), "go-sve2": (4, 14)},
        "P-521": {"go": (6, 16), "go-ifma": (8, 10), "go-avx2": (8, 10), "go-neon": (6, 13), "go-words": (6, 13), "go-sve2": (6, 13)}}
ONCE = {"P-384": (64, 1), "P-521": (87, 1)}  # for ECDH without them


class Comb:
    def __init__(self, cv, columns, count, join=0, shift=0):
        self.cv, self.c, self.count, self.bits = cv, columns, count, cv.n.bit_length()
        self.teeth = -(-self.bits // columns)
        self.positions = columns * self.teeth
        self.shift, self.offset = shift, (1 << shift) // 2 if join else 1 << columns
        self.first = [m * (self.teeth + bool(shift)) // count for m in range(count + 1)]

    def u(self, d):
        return d * (self.cv.n + 1) // 2 % self.cv.n + ((1 << self.positions) - 1 - self.cv.n) // 2 - self.offset

    def scalar(self, digit):
        """The scalar whose signs in table m and column j are digit(m, j, teeth of the table), as far as the top positions allow."""
        w = 0
        for m in range(self.count):
            lo, t = self.first[m], self.first[m + 1] - self.first[m]
            for j in range(self.c):
                s = digit(m, j, t)
                if self.shift and m == self.count - 1 and (s >> t - 1 & 1) != (j == self.c - 1):  # the further tooth has + in the last column alone
                    s ^= (1 << t) - 1
                w |= sum((s >> i & 1) << self.c * (lo + i) + j for i in range(t))
        w &= (1 << self.positions) - 1
        v = w & (1 << self.bits - 2) - 1
        return (2 * (v - ((~w >> self.positions - 1 & 1) << self.bits - 2)) + 1 + 2 * self.offset) % self.cv.n or 1

    def part(self, u, teeth, columns, start=1):
        """The multiple of P that these teeth and columns add up to, counted from the lowest column, with the start 2P if start is 1."""
        return sum((2 * (u >> self.c * t + j & 1) - 1) << self.c * t + j - columns[0] for t in teeth for j in columns) % self.cv.n + (start << self.c + 1 - columns[0])


def scalars(k, r):
    sign = lambda s, t: s ^ ((1 << t) - 1) * r.getrandbits(1)
    def per(key):  # one random digit for each value of key(m, j)
        seen = {}
        return k.scalar(lambda m, j, t: seen.setdefault(key(m, j), r.getrandbits(16)) & (1 << t) - 1)
    return {
        "columns-equal": lambda: per(lambda m, j: m),
        "tables-equal": lambda: per(lambda m, j: j),
        "sides-equal": lambda: per(lambda m, j: (m % max(1, k.count // 2), j)),
        "all-equal": lambda: per(lambda m, j: 0),
        "entry-first": lambda: k.scalar(lambda m, j, t: sign(1 << t - 1, t)),
        "entry-last": lambda: k.scalar(lambda m, j, t: sign((1 << t) - 1, t)),
        "entry-low": lambda: k.scalar(lambda m, j, t: sign(1 << t - 1 | r.getrandbits(min(2, t - 1)), t)),
        "plus": lambda: k.scalar(lambda m, j, t: 1 << t - 1 | r.getrandbits(t - 1)),
        "minus": lambda: k.scalar(lambda m, j, t: r.getrandbits(t - 1)),
        "opposite": lambda: (lambda s: k.scalar(lambda m, j, t: (s[m] ^ -(j & 1)) & (1 << t) - 1))([r.getrandbits(16) for _ in range(k.count)]),
    }


def points(k, r):
    """name -> function that draws (d, P): P is chosen so that a multiple that the call holds has x = 0.  In the twin
    (miss) it is solved for another scalar."""
    cv, every = k.cv, range(k.teeth)
    solve = lambda M: times(cv, pow(M, -1, cv.n), special(cv, "x=0", r))
    draw = lambda: r.randrange(1, cv.n)
    def entry(hit):  # table 0 gives this entry in half of its columns
        t = k.first[1]
        a, b = r.sample(range(1 << t - 1, 1 << t), 2)
        other = lambda: r.choice([e for e in range(1 << t) if a not in (e, e ^ (1 << t) - 1)])
        d = k.scalar(lambda m, j, s: r.getrandbits(s) if m else (a if hit else b) ^ ((1 << t) - 1) * r.getrandbits(1) if r.getrandbits(1) else other())
        return d, solve(sum((2 * (a >> i & 1) - 1) << k.c * i for i in range(t)) % cv.n)
    def at(teeth, columns, start=1):
        def f(hit):
            d = draw()
            return d, solve(k.part(k.u(d if hit else draw()), teeth, columns(), start))
        return f
    def step(hit):  # R + T, which a step by two additions holds; the C, Rust and Go implementations go from R and T to 2R + T without it
        d, j = draw(), r.randrange(k.c - 1)
        u = k.u(d if hit else draw())
        return d, solve((k.part(u, every, range(j + 1, k.c)) + k.part(u, every, [j], 0)) % cv.n)
    kinds = {"entry": entry,
             "side": at(range(k.first[max(1, k.count // 2)]), lambda: [r.randrange(k.c)], 0),
             "step": step,
             "early": at(every, lambda: range(k.c - r.choice((1, 2)), k.c)),
             "late": at(every, lambda: range(r.randrange(1, max(2, k.c - 2)), k.c))}
    return {f"solved:{n}{':miss' * (not hit)}": lambda f=f, hit=hit: f(hit) for n, f in kinds.items() for hit in (True, False)}


def of(curve, cv, key):
    """The comb of the operation of Go that key (lib.curve.op) names, and the number of the input that multiplies."""
    lib, _, op = key.split(".")[:3]
    if not op.startswith(("mul_base", "ecdh", "ecdsa_sign")):
        return None, -1
    family, field = lib.split("-")[0], lib.split("-")[-1]
    if op.startswith("ecdh") and op not in ("ecdh_with", "ecdh_peer"):
        return Comb(cv, *ONCE[curve]), 0
    kept = KEPT[curve]
    return Comb(cv, *kept.get(f"{family}-{field}", kept["go"])), int(op == "ecdsa_sign")


if __name__ == "__main__":  # the model against the group: the parts add up to the scalar, and the classes have their digits
    import random
    from kinds import CURVES
    r = random.Random(1)
    for curve, shape in ((c, s) for c in KEPT for s in {*KEPT[c].values(), ONCE[c]}):
        k = Comb(CURVES[curve], *shape)
        for name, f in scalars(k, r).items():
            d = f()
            assert k.part(k.u(d), range(k.teeth), range(k.c)) % k.cv.n == d, name
        u = k.u(scalars(k, r)["columns-equal"]())
        assert all(u >> k.c * t & (1 << k.c) - 1 in (0, (1 << k.c) - 1) for t in range(k.teeth - 2))
    for curve, shape in ONCE.items():  # the solved points: some multiple that the call holds has x = 0 for hit, and none for miss
        k = Comb(CURVES[curve], *shape)
        for name, f in points(k, r).items():
            (d, p), every = f(), range(k.teeth)
            u = k.u(d)
            held = [k.part(u, every, [j], 0) for j in range(k.c)] if "entry" in name or "side" in name else \
                [k.part(u, every, range(j + 1, k.c)) + ("step" in name) * k.part(u, every, [j], 0) for j in range(k.c - 1)]
            assert any(times(k.cv, m % k.cv.n, p)[0] == 0 for m in held) != name.endswith("miss") or name == "solved:side:miss", name  # a single entry, which other columns take too
    for curve, *shape in (("P-384", 8, 8, 1, 7), ("P-384", 4, 14, 1, 3), ("P-384", 4, 16, 1, 3), ("P-384", 4, 16, 2, 0), ("P-521", 8, 11, 1, 0), ("P-521", 10, 8, 1, 0), ("P-521", 6, 15, 2, 0)):
        k = Comb(CURVES[curve], *shape)
        for name, f in scalars(k, r).items():
            d = f()
            assert (k.part(k.u(d), range(k.teeth), range(k.c), 0) + 2 * k.offset - d) % k.cv.n == 0, name
        u = k.u(scalars(k, r)["columns-equal"]())
        assert all(u >> k.c * t & (1 << k.c) - 1 in (0, (1 << k.c) - 1) for t in range(k.first[-2])), shape
    print("comb.py agrees with the group")
