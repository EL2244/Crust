"""Solved points: inputs of [k]P for which a running multiple of P is a chosen point.

A windowed chain with odd signed digits of w bits holds, after the addition of window i, the multiple
M_i = (K >> w i) | 1 of P, where K is the odd scalar that the routine's recoding makes of k; between two
additions it holds M_(i+1) times 2, 4, .., 2^w.  Where the scalar is split among lanes, M_i is the sum of such terms.  If P = [1/M] S for a chosen point S, the running values of
that step are those of S, whatever else the call does.  S has x = 0 (X = 0 in every representation) or
x = -1 (the tangent's numerator 3 X^2 - 3 Z^4 is 0).  An attacker who chooses P and times calls can so test
a guess of the top digits of a static key, digit by digit (Goubin's refined power analysis, by time).

The classes "early" and "late" solve P for the member's own scalar, at the second or third window from the top
or further down; their twins "miss" solve it for another scalar: the same kind of point, and the special value does
not arise.  In class "entry" S is the table entry d P, and half of the windows have the digit +-d, so that the special
value meets the chain some thirty or forty times; in its twin half of the windows have another digit.
Run as a script, it follows each chain in the group and checks that the special point appears for hit and not for miss.
"""

odd = lambda k, n: k if k & 1 else n - k
low = lambda k, n: (k if k < 1 << 520 else n - k) | 1
above = lambda k, n: ((k if k & 1 else k - n) >> 1) | 1  # the places above the lowest, which the last step adds
# The chains of the routines for [k]P: signs a step, the odd K for k, steps, signs of a part and of all parts
# (part j multiplies 2^(part j) P), and the doublings that a step completes.
CHAINS = {"384_times": (4, odd, 24, 96, 384, 4), "384_times_adx": (6, odd, 64, 384, 384, 6),
          "384_core_mul_a64_v2": (6, odd, 64, 384, 384, 6), "384_core_mul_sve2_int": (6, odd, 64, 384, 384, 6),
          "521_windows": (10, above, 52, 520, 520, 9), "521avx2_times": (10, low, 52, 520, 520, 10),
          "521_times_adx": (6, odd, 87, 522, 522, 6), "521_core_mul_a64_v2": (6, odd, 87, 522, 522, 6)}


def multiple(K, f, i, j):
    """The running multiple j doublings after the addition of step i (j = 0: just after it).  K is the sum of
    +-2^t by the bits t of (K >> 1) + 2^(bits - 1); each part gives its signs from bit w i on."""
    w, _, _, part, bits, _ = f
    s, M = (K >> 1) + (1 << bits - 1), 0
    for at in range(0, bits - part + 1, part):
        length = (part if at + 2 * part <= bits else bits - at) - w * i
        M += (2 * (s >> at + w * i & (1 << length) - 1) - (1 << length) + 1) << at
    return M << j


def times(cv, k, a):
    """[k]a for 0 < k < n, in Jacobian coordinates (Curve.mul inverts at every step)."""
    p, (x, y), X, Y, Z = cv.p, a, a[0], a[1], 1
    for bit in bin(k)[3:]:
        zz, yy = Z * Z % p, Y * Y % p
        m, s = 3 * (X - zz) * (X + zz) % p, 4 * X * yy % p
        X, Z = (m * m - 2 * s) % p, 2 * Y * Z % p
        Y = (m * (s - X) - 8 * yy * yy) % p
        if bit == "1":
            zz = Z * Z % p
            h, t = (x * zz - X) % p, (y * zz * Z - Y) % p
            if h == 0:
                return cv.mul(k, a)
            hh = h * h % p
            X, v = (t * t - h * hh - 2 * X * hh) % p, X * hh % p
            Y, Z = (t * (v - X) - Y * h * hh) % p, Z * h % p
    i = pow(Z, -1, p)
    return X * i * i % p, Y * i ** 3 % p


def special(cv, kind, r):
    x = {"x=0": 0, "x=-1": cv.p - 1}[kind]
    y = cv.lift(x)
    return x, y if r.getrandbits(1) else cv.p - y


def place(f, r, where, kind):
    """A step of the chain: early = the second or third window from the top, late = anywhere below."""
    w, _, windows, _, _, doublings = f
    i = windows - r.choice((2, 3)) if where == "early" else r.randrange(1, windows - 8)
    return i, r.randrange(0, doublings + (kind == "x=0"))  # the last doubling of a window makes no tangent


def solved(cv, f, k, kind, where, r):
    """P such that the step chosen for k meets the special point."""
    i, j = place(f, r, where, kind)
    M = multiple(f[1](k, cv.n), f, i, j) % cv.n
    return times(cv, pow(M, -1, cv.n), special(cv, kind, r)), (i, j)


def relations(cv, routine, r):
    """name -> function that draws (k, P) as an integer and a point."""
    f = CHAINS[routine]
    out = {}
    for kind in ("x=0", "x=-1"):
        for where in ("early", "late"):
            def hit(kind=kind, where=where):
                k = r.randrange(1, cv.n)
                return k, solved(cv, f, k, kind, where, r)[0]

            def miss(kind=kind, where=where):
                k = r.randrange(1, cv.n)
                return k, solved(cv, f, r.randrange(1, cv.n), kind, where, r)[0]
            out[f"solved:{kind}:{where}"], out[f"solved:{kind}:{where}:miss"] = hit, miss
    if f[0] == 6:
        def entry(same):
            w, _, windows = f[:3]
            d, other = r.sample(range(3, 64, 2), 2)
            while True:
                digits = [r.choice((1, -1)) * (d if same else other) if r.getrandbits(1) else
                          r.choice([e for e in range(-63, 64, 2) if abs(e) != d]) for _ in range(windows - 1)]
                top = r.choice([e for e in range(1, (cv.n >> w * (windows - 1)) + 1, 2) if e != d])
                K = sum(e << w * i for i, e in enumerate(digits + [top]))
                if 256 < K < cv.n - 256:
                    return K if r.getrandbits(1) else cv.n - K, times(cv, pow(d, -1, cv.n), special(cv, "x=0", r))
        out["solved:entry"], out["solved:entry:miss"] = lambda: entry(True), lambda: entry(False)
    return out


if __name__ == "__main__":
    import random
    from kinds import CURVES
    r = random.Random(1)
    for name, f in CHAINS.items():
        cv, (w, scalar, steps, part, bits, _) = CURVES["P-" + name[:3]], f
        for c, draw in relations(cv, name, r).items():
            k, P = draw()
            K = scalar(k, cv.n)
            s, R, seen = (K >> 1) + (1 << bits - 1), None, set()
            bases = [times(cv, 1 << at, P) for at in range(0, bits, part)]
            for i in reversed(range(steps)):  # w doublings, then the digit of each part
                for _ in range(w):
                    R = cv.add(R, R)
                    seen.add(R and R[0])
                for j, B in enumerate(bases):
                    T = times(cv, (2 * (s >> part * j + w * i & (1 << w) - 1) - (1 << w) + 1) % cv.n, B)
                    R = cv.add(R, T)
                    seen.add(T[0] if "entry" in c else None)
                seen.add(R[0])
            assert R == times(cv, K % cv.n, P), name
            assert ((cv.p - 1 if "x=-1" in c else 0) in seen) != c.endswith("miss"), (name, c)
    print("solved.py agrees with the group")
