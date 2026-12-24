"""Yedoma and the engine on seeds as specified: rings, sizes, circuits in the clear, terms and the work of the reduction.

Run:  python3 exact_seeds_specified.py          (about a minute)
The circuits are those of sections 3 and 4 of specs/yedoma.md, on bit planes. Controls change one step and must give wrong outputs.
"""
from fractions import Fraction
from math import comb, log2
import numpy as np

q, p, G, bad = 8380417, 1021, 523776, []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)

# ---- rings -------------------------------------------------------------------------------------------------------------
def prime(n):                                        # Miller-Rabin on the first 13 primes decides n < 3.3e24
    assert n < 3 * 10**24
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    if n in small: return True
    d, s = n - 1, 0
    while d % 2 == 0: d, s = d // 2, s + 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
MOD = (1 << 256) | (1 << 10) | (1 << 5) | (1 << 2) | 1
def kmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
        if a >> 256: a ^= MOD
    return r
def kpow(a, e):
    r = 1
    while e:
        if e & 1: r = kmul(r, a)
        a = kmul(a, a); e >>= 1
    return r
nstar = (1 << 256) - 1
fac = [3, 5, 17, 257, 65537, 641, 6700417, 274177, 67280421310721, 59649589127497217, 5704689200685129054721]
prod = 1
for f_ in fac: prod *= f_
check("x has order 2^256 - 1 modulo x^256 + x^10 + x^5 + x^2 + 1", prod == nstar and all(map(prime, fac)) and kpow(2, nstar) == 1 and all(kpow(2, nstar // f_) != 1 for f_ in fac))
def root(poly, z):
    r = 0
    for e in poly: r ^= kpow(z, e)
    return r == 0
check("the images of z are roots of the moduli of GF(4), GF(16), GF(256)", all(root(poly, kpow(2, i * (nstar // ((1 << m) - 1)))) for m, i, poly in ((2, 1, (2, 1, 0)), (4, 1, (4, 1, 0)), (8, 5, (8, 4, 3, 1, 0)))))
check("X^11 - 2 is irreducible modulo q", (q - 1) % 11 == 0 and pow(2, (q - 1) // 11, q) != 1)
def pmulmod(a, b, n=26):                             # modulo X^26 - X - 9 over F_p
    r = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    for i in range(2 * n - 2, n - 1, -1):
        r[i - n + 1] = (r[i - n + 1] + r[i]) % p; r[i - n] = (r[i - n] + 9 * r[i]) % p
    return r[:n]
def ppow(a, e):
    r = [1] + [0] * 25
    while e:
        if e & 1: r = pmulmod(r, a)
        a = pmulmod(a, a); e >>= 1
    return r
def pgcd1(a, b):
    trim = lambda v: v[:max((i + 1 for i, c in enumerate(v) if c), default=0)]
    a, b = trim(a), trim(b)
    while b:
        while len(a) >= len(b):
            c = a[-1] * pow(b[-1], -1, p) % p; s = len(a) - len(b)
            a = trim([(x - c * (b[i - s] if i >= s else 0)) % p for i, x in enumerate(a)])
        a, b = b, a
    return len(a) == 1
X, frob = [0, 1] + [0] * 24, {}
y = X
for k in range(1, 27): y = ppow(y, p); frob[k] = y
modp = [p - 9, p - 1] + [0] * 24 + [1]
check("X^26 - X - 9 is irreducible modulo p", frob[26] == X and all(pgcd1(modp, [(a - b) % p for a, b in zip(frob[k], X)]) for k in (2, 13)))
x = np.arange(q, dtype=np.int64); B = np.minimum(x + x // 1023, (1 << 23) - 1)
check("gamma of the larger preimage is the residue, and the weights of gamma total under 2^23", bool(np.all(B - (B >> 10) == x)) and sum(2**i - (2**(i - 10) if i >= 10 else 0) for i in range(23)) < 2**23)
w3 = pow(10, (q - 1) // 3, q); trits = sorted((pow(w3, i, q) - pow(w3, 2 * i, q)) * pow(1898495, -1, q) % q for i in range(3))
check("trits: 3 * 1862315 = 1 modulo (q - 1)/3, which 3 does not divide, and the three roots give -1, 0, 1", 3 * 1862315 % ((q - 1) // 3) == 1 and (q - 1) // 3 % 3 and w3 != 1 and trits == [0, 1, q - 1])
check("quotients fit 43 and 31 bits at 2^20 numbers", 2**20 * (q - 1) * (2**23 - 1) // q + 1 < 2**43 and 2**20 * (p - 1) * (2**10 - 1) // p + 1 < 2**31)

# ---- Algorithm 1 on planes: a vector is (value, round); ONE is the constant ---------------------------------------------
ONE = "one"
def planes(a, n, r=0): return [(np.packbits((a >> i & 1).astype(np.uint8), bitorder="little"), r) for i in range(n)]
def value(ws, n):
    out = np.zeros(n, dtype=np.int64)
    for i, w in enumerate(ws):
        if w is ONE: out += 1 << i
        elif w is not None: out += np.unpackbits(w[0], bitorder="little")[:n].astype(np.int64) << i
    return out
def xor(*ws):
    v, r, c = None, 0, 0
    for w in ws:
        if w is ONE: c ^= 1
        elif w is not None: v, r = (w[0] if v is None else v ^ w[0]), max(r, w[1])
    if v is None: return ONE if c else None
    return (~v if c else v, r)
def mul(a, b):
    if a is None or b is None: return None
    if a is ONE: return b
    if b is ONE: return a
    return (a[0] & b[0], max(a[1], b[1]) + 1)
inv = lambda a: xor(ONE, a)
def add(cols, n, joined=True, spilled=False, plain=()):
    cols = [[w for w in c if w is not None] for c in cols] + [[] for _ in range(n + 2 - len(cols))]
    digits, sizes = [], []
    for i in range(n):
        ones = sum(w is ONE for w in cols[i]); vec = [w for w in cols[i] if w is not ONE]
        cols[i + 1] += [ONE] * (ones // 2); one = ones % 2 == 1; sizes.append(len(vec) + one)
        if i == n - 1 and not spilled: digits.append(xor(*vec, ONE if one else None)); break
        vec.sort(key=lambda w: w[1])
        if joined and not spilled and i == n - 2 and i not in plain and len(vec) + one > 3:
            xs = vec + ([ONE] if one else [])
            cols[i + 1].append(xor(*[mul(xs[j], xor(*xs[:j])) for j in range(1, len(xs))])); digits.append(xor(*xs)); continue
        while len(vec) >= 2:
            vec.sort(key=lambda w: w[1]); a, b = vec[0], vec[1]
            if len(vec) >= 3: c, vec = vec[2], vec[3:]
            else: c, vec, one = (ONE if one else None), [], False
            cols[i + 1].append(xor(mul(xor(a, c), xor(b, c)), c)); vec.append(xor(a, b, c))
        if vec and one: cols[i + 1].append(vec[0]); digits.append(inv(vec[0]))
        else: digits.append(vec[0] if vec else (ONE if one else None))
    return digits, cols[n], sizes
def product(ws):
    ws = list(ws)
    while len(ws) > 1:
        ws.sort(key=lambda w: -1 if w in (ONE, None) else w[1]); ws = ws[2:] + [mul(ws[0], ws[1])]
    return ws[0] if ws else ONE
agree = lambda ws: product([xor(ONE, a, b) for a, b in zip(ws, ws[1:])])

# ---- greatest values of lines -------------------------------------------------------------------------------------------
codes = {4: ("++", 0), 5: ("+++", 0), 6: ("+++", 0), 7: ("+-", 1), "8, under 25": ("--", 1), "8, else": ("+--", 0), 12: ("+++", 1)}
def greatest(code, n, more=0):
    top = 2**n - 1
    if isinstance(code, int): return (code + 1) * top + more
    signs, x3 = code; u = top * (1 + x3); side = lambda s, u: u if s == "+" else 2**u.bit_length() - 1
    for s in signs[:-1]: u += side(s, u)
    return top + u + side(signs[-1], u) + more
allc = {**{f: f for f in (1, 2, 3)}, **codes}
print("\nGreatest Q: modulo q; digit, mask, digit of key generation modulo p")
for name, c in allc.items(): print(f"f = {name}: {greatest(c, 23) >> 23}; {greatest(c, 10) >> 10}, {greatest(c, 10, 1024) >> 10}, {greatest(c, 10, 15) >> 10}")
check("Q is at most 63 modulo q and 19 modulo p, further numbers included", all(greatest(c, 23) >> 23 <= 63 and greatest(c, 10, 1024) >> 10 <= 19 for c in allc.values()))
tops = sorted({greatest(c, 23) for c in allc.values()})

# ---- nonce, rounding, digits, masks -------------------------------------------------------------------------------------
N23, NL = 1 << 23, 64 << 13
def lows(his):                                       # 64 values of the top ten digits, each with all values of the low 13
    his = list(dict.fromkeys(h % 1024 for h in his))[:64]; his += [h for h in range(37, 1024, 13) if h not in his][:64 - len(his)]
    L = ((np.array(his, dtype=np.int64)[:, None] << 13) + np.arange(1 << 13)).ravel(); return L, planes(L, 23)
Lall, Lp = lows(list(range(21)) + list(range(1002, 1024)))
def const(v, k): return [((np.full(NL // 8, 255 if v >> i & 1 else 0, dtype=np.uint8)), 0) for i in range(k)]
def fold_q(L, Q, n): return add([[L[i], (inv(Q[i]) if i < len(Q) else ONE) if i < 13 else (Q[i - 13] if i - 13 < len(Q) else None)] for i in range(n)], n)[0]
def opened(U, R):
    d20 = U[20]; d21 = xor(R[21], mul(R[20], inv(d20))); return [d20, d21, xor(R[22], mul(R[21], inv(d21)))]
def nonce_wrong(h, U, s, k0, flag, n, keep):
    t = s + k0; good = h == (t >> 20 & 7); y = (U & 0xFFFFF) - (1 << 19) + 1; a = np.where(y > 0, y - (1 << 19), y + (1 << 19))
    kept = (U & 0xFFFFF) == (t & 0xFFFFF); near = (a >= -511) & (a <= 512); A = (U & 511) + 512 * (1 - (U >> 19 & 1))
    return int(np.sum(keep & ~(good & ((h == 0) | (kept & (flag == near) & (~near | (A == a + 511)))))))
def rounding(L, Q, top, drop=None):
    if top is None:                                  # f = 1
        eq, sg, H0, t0 = agree(L[14:23]), L[22], L[13], None
        l = add([[L[0], inv(Q[0])]] + [[L[i]] for i in range(1, 13)], 14)[0]; beta = xor(ONE, Q[0], l[13])
    else:
        k = len(Q); H = add([[L[13 + i], Q[i]] for i in range(k)], k + 1)[0]; vs, H = H[k], H[:k]; sg, u = H[k - 1], L[13 + k:23]
        e1 = agree(u[1:]); t0 = mul(mul(e1, mul(u[-1], u[0])), vs); d = xor(ONE, vs, u[-1], u[0])
        if (top >> 23 == 2**k - 1) != (drop == "product"): d = xor(d, mul(u[0], vs))
        e3 = xor(mul(xor(ONE, u[-1], u[0]), xor(ONE, u[0], vs)), mul(sg, d)); eq = mul(mul(e1, agree(H[1:])), e3); H0 = H[0]
        l = add([[L[i], inv(Q[i]) if i < k else ONE] + ([inv(t0)] if i == 0 else []) for i in range(13)], 14)[0]; beta = inv(l[13])
    g = xor(ONE, H0, mul(H0, beta), mul(sg, xor(H0, beta)), mul(t0, xor(ONE, H0, beta))); j = mul(sg, xor(H0, beta)); flag = mul(eq, g)
    w = [xor(l[0], mul(flag, j))]
    for i in range(3): w.append(xor(l[i + 1], mul(xor(w[i], l[i]), inv(l[i]))))
    return w, flag, l[4:13], mul(xor(w[3], l[3]), inv(l[3])), xor(sg, j)
def rounding_wrong(out, s, keep):
    w, flag, pay, b4, side = (value(v if isinstance(v, list) else [v], NL) for v in out)
    s2 = np.where(s == q - 1, -1, s); near = (s2 <= 8191) | (s2 >= q - 8193); kap = s2 >> 4; a = np.where(s2 <= 8191, kap, kap - G)
    return int(np.sum(keep & ~((w == (s2 & 15)) & (flag == near) & (~near | (512 * (1 - side) + pay - b4 == a + 512)))))
wn = wr = ctl = 0
for top in tops[1:]:
    k = top.bit_length() - 23
    for Qv in range((top >> 23) + 1):
        T = Lall + (Qv << 23); keep = T <= top; s = T % q; Q = const(Qv, k)
        wr += rounding_wrong(rounding(Lp, Q, top), s, keep)
        if top >> 23 == 3 and Qv == 3: ctl += rounding_wrong(rounding(Lp, Q, top, "product"), s, keep)
        if top >> 23 > 3:
            Ln, Lq = lows([128 * i - Qv + d for i in range(1, 9) for d in (-2, -1, 0, 1)] + list(range(18)) + [1023]); T = Ln + (Qv << 23)
            U = fold_q(Lq, Q, 21); wn += nonce_wrong(value(opened(U, Lq), NL), value(U[:20], NL), T % q, 8191, value([agree(U[9:20])], NL) == 1, NL, T <= top)
for Qv in (0, 1):
    T = Lall + (Qv << 23); wr += rounding_wrong(rounding(Lp, const(Qv, 1), None), (T - 8191) % q, (T >= 8191) & (T <= 2**24 - 2))
check("Algorithm 2 on circulant codes, each Q, lines at all edges: Lemma A3", wn == 0)
check("Algorithm 3 on all codes, each Q, lines at all edges: Lemma A4", wr == 0)
check(f"control: without the product at greatest Q = 3 the rounding gives {ctl} wrong outputs", ctl > 0)
rng = np.random.default_rng(7); n = 1 << 19
for f in (1, 2, 3):
    c0, k0 = (17 if f == 3 else 18), 8192 + f
    V = rng.integers(0, N23, (f + 1, n)); V[:, :n // 4] |= N23 - (1 << 14); V[:, n // 4:n // 2] &= (1 << 14) - 1
    V[0, n // 2:] = (rng.integers(-9000, 9000, n // 2) + (rng.integers(0, 9, n // 2) << 20) - k0 - V[1:, n // 2:].sum(0)) % q
    W = [planes(v, 23) for v in V]
    R, carries, _ = add([[w[i] for w in W] for i in range(c0, 23)], 23 - c0, spilled=True); R = [None] * c0 + R
    cols = [[w[i] for w in W] for i in range(c0)] + [[R[i]] for i in range(c0, 21)]
    cols[0] += [inv(c) for c in carries]; cols[13] += carries + [ONE]
    U, _, sizes = add(cols, 21, plain=(19,))
    e = nonce_wrong(value(opened(U, R), n), value(U[:20], n), V.sum(0) % q, k0, value([agree(U[9:20])], n) == 1, n, True)
    check(f"Algorithm 2 on {f} leaders: {len(carries)} carries, {sizes[20] - 1} carry into column 20, the bound of one ripple, Lemma A3 on 2^19 lines",
          len(carries) == f and sizes[20] == 2 and (f + 1) * 2**c0 + 8191 * (f + 1) + k0 <= 2**20 and e == 0)
def fold_p(T, n):
    L = planes(T & 1023, 10); Q = planes(T >> 10, 5)
    at = lambda v, i: v[i] if 0 <= i < len(v) else None
    return value(add([[at(L, i), at(Q, i), at(Q, i - 1)] + ([ONE] if i < 2 else []) for i in range(n)], n)[0], len(T))
T = np.arange(20 << 10); s = T % p; d, m = fold_p(T, 10), fold_p(T, 11)
check("digits and masks, all lines with Q at most 19", bool(np.all((d >> 6 == (s + 3) >> 6) & ((d >> 6 == 0) | (d == s + 3))) and np.all((m < 1088) & ((m - T - 3) % p == 0))))
W5 = np.array([sum(16**i * (v // 9**i % 9) for i in range(5)) for v in range(9**5)]); ok2 = True
for Qv in range(17):
    s = W5 + (1 << 20) - 8191; T = s + q * ((Qv * N23 - s + q - 1) // q); T = T[T >> 23 <= 16]
    Lw, Qw = planes(T & (N23 - 1), 23), planes(T >> 23, 5); ok2 &= bool(np.all(value(fold_q(Lw, Qw, 20), len(T)) == T % q + 8191 - (1 << 20)))
check("step 3 of key generation: the fold on 20 digits gives W, for all W and Q", ok2)

# ---- Algorithm 4, tables and Mark ----------------------------------------------------------------------------------------
def conv(x, y, cap): return [xor(*[mul(x[i], y[s - i]) for i in range(len(x)) if 0 <= s - i < len(y)]) for s in range(min(cap, len(x) + len(y) - 2) + 1)]
def counts(e, top): return [xor(*[e[r] for r in range(len(e)) if r & k == k]) for k in range(top + 1)]
above = lambda c, r: xor(*c[r + 1:])
join = lambda a, b: conv(a, b, len(a) + len(b))
def sort(flags, pays, J, fans, caps, root, low, fault=None):
    nb = len(flags) // 8; N = []
    for b in range(nb):
        dg = add([flags[8 * b:8 * b + 8]], 4)[0]; e = [ONE]
        for r in range(1, 9): i = r.bit_length() - 1; e.append(mul(dg[i], e[r - 2**i]))
        N.append(counts(e, caps[0]))
    level, prefixes = N, []
    for fan, cap in zip(fans[:-1], caps[1:]):
        up, pre = [], []
        for i in range(0, len(level), fan):
            P = [None, level[i]]
            for k in range(1, fan): P.append(conv(P[k], level[i + k], cap))
            pre.append(P); up.append(P[-1])
        prefixes.append(pre); level = up
    P = [[ONE], level[0]]
    for k in range(1, fans[-1]): P.append(conv(P[k], level[k], root[k]))
    total = P[-1]; Gs = [(P[k], k, True) for k in range(fans[-1])]
    for fan, pre in zip(fans[-2::-1], prefixes[::-1]):
        down = []
        for (g, k, first), Pn in zip(Gs, pre):
            down.append((g, k, False))
            down += [(Pn[c] if first and k == 0 else conv(g, Pn[c], min(J - 1, root[k])), k, False) for c in range(1, fan)]
        Gs = down
    Gb = [g for g, _, _ in Gs] + [total]; at = lambda v, i: v[i] if 0 <= i < len(v) else None
    ok = xor(*total); out = []
    for j in range(J):
        nu = above(total, j); upto = [xor(*g[:j + 1]) for g in Gb]; sel = [xor(upto[b], upto[b + 1]) for b in range(nb)]
        rk = [None] + [xor(*[mul(at(Gb[b], j - r), above(N[b], r)) for b in range(nb)]) if r <= j and r < caps[0] else None for r in range(1, 8)]
        rk[0] = xor(nu, *rk[1:]); phi = [xor(*[mul(sel[b], flags[8 * b + t]) for b in range(nb)]) for t in range(8)]
        pay = [[xor(*[mul(sel[b], pl[8 * b + t]) for b in range(nb)]) for t in range(8)] for pl in pays]
        N4 = counts(join(join([ONE, phi[0]], [ONE, phi[1]]), join([ONE, phi[2]], [ONE, phi[3]])), 4)
        lo = xor(*[mul(rk[r], above(N4, r)) for r in range(4)]); hi = xor(nu, lo); r2, g = [None], []
        for r in (1, 2, 3):
            u = xor(*[mul(N4[s], rk[r + s]) for s in range(5)]); r2.append(xor(rk[r], mul(hi, xor(rk[r], u)))); g.append(xor(mul(lo, phi[r - 1]), mul(hi, phi[r + 3])))
        r2[0] = xor(nu, *r2[1:]); e, Nt, l = [ONE], [ONE], []
        for t in range(3):
            e = join(e, [ONE, g[t]]); Nn = counts(e, t + 1); l.append(xor(*[mul(r2[r], xor(above(Nn, r), above(Nt, r))) for r in range(t + 1)])); Nt = Nn
        l.append(xor(nu, *l)); h = [None] + [mul(hi, l[t]) for t in (1, 2, 3)]; h[0] = xor(hi, *h[1:]); one = [xor(l[t], h[t]) for t in range(4)] + h
        place = [xor(*[one[t] for t in range(8) if t >> i & 1]) for i in range(3)] + [xor(*[sel[b] for b in range(nb) if b >> i & 1]) for i in range(8)]
        a = [xor(*[mul(one[t], pl[t]) for t in range(8)]) for pl in pay]; side = a[-1]
        Z = product(([] if fault == "ok" else [ok]) + [inv(v) for v in a[2:9]]); lam = mul(Z, mul(a[9], mul(inv(a[0]), inv(a[1])))) if low else None
        nu2 = xor(nu, mul(Z, mul(side, inv(mul(a[0], a[1])))), lam)
        out.append((place, a, nu2, xor(lam, inv(ok) if j == 0 else None)))
    return ok, out
def over(fl, fans, caps, root):
    c = fl.reshape(len(fl), -1, 8).sum(2); o = (c > caps[0]).any(1)
    for fan, cap in zip(fans[:-1], caps[1:]): c = c.reshape(len(fl), -1, fan).sum(2); o |= (c > cap).any(1)
    return o | (c.cumsum(1) > np.array(root)).any(1)
for name, J, nb, fans, caps, root, low in (("w", 26, 192, (2, 2, 2, 4, 6), (8, 9, 11, 12, 17), (17, 20, 23, 25, 26, 26), True),
        ("K", 17, 96, (2, 2, 2, 4, 3), (7, 8, 10, 11, 14), (14, 17, 17), False), ("F", 15, 64, (2, 2, 4, 4), (7, 8, 9, 12), (12, 14, 15, 15), False)):
    n, P = 2048, 8 * nb; fl = np.zeros((n, P), dtype=np.int64)
    for i in range(n):                               # spread flags, and clusters that fill blocks and nodes
        k = rng.integers(0, J + 3); span = P if i % 3 == 0 else min(P, int(rng.choice([8, 16, 32, 64, 256]))); at0 = rng.integers(0, P - span + 1) // 8 * 8
        fl[i, at0 + rng.permutation(span)[:min(k, span)]] = 1
        if i % 3 == 2: fl[i, rng.permutation(P)[:rng.integers(0, J)]] = 1
    A = rng.integers(0, 1024, (n, P)); A[rng.random((n, P)) < 0.3] %= 4; side = (A < 512).astype(np.int64); nine = A & 511; b4 = np.zeros_like(A)
    if low:
        lone = rng.random((n, P)) < 0.1; nine[lone], side[lone], b4[lone] = 0, 0, 1
        borrow = (side == 0) & ~lone & (nine < 511) & (rng.random((n, P)) < 0.2); nine[borrow] += 1; b4[borrow] = 1
    bits = [nine >> i & 1 for i in range(9)] + ([b4] if low else []) + [side]
    pk = lambda M: [planes(M[:, t], 1)[0] for t in range(P)]
    for fault in (None, "ok"):
        ok, out = sort(pk(fl), [pk(b) for b in bits], J, fans, caps, root, low, fault); ov = over(fl, fans, caps, root); wrong = int(np.sum(value([ok], n) != ~ov))
        for j, (place, a, nu2, lam) in enumerate(out):
            has = ~ov & (fl.sum(1) > j); pos = np.where(has, np.argmax(fl.cumsum(1) == j + 1, axis=1), 0); row = np.arange(n)
            want = sum(b[row, pos] << i for i, b in enumerate(bits)); isl = has & (b4[row, pos] == 1) & (nine[row, pos] == 0); Aj = 512 * (1 - side[row, pos]) + nine[row, pos] - b4[row, pos]
            good = (value([nu2], n) == (has & ~isl & (Aj >= 3))) & (value([lam], n) == (isl | (ov & (j == 0))))
            wrong += int(np.sum(~(good & (ov | ((value(place, n) == pos) & (value(a, n) == np.where(has, want, 0)))))))
        if fault is None: check(f"Algorithm 4 on part {name}: Lemma A5 on {n} cases, {int(ov.sum())} past a cap", wrong == 0)
        elif low: check(f"control: the trim without ok gives {wrong} wrong outputs", wrong > 0)
def hot(xs, rho):
    if len(xs) == 1: a = mul(rho, xs[0]); return [xor(rho, a), a]
    L, H = hot(xs[:len(xs) // 2], ONE), hot(xs[len(xs) // 2:], rho); M = [[None] * len(H) for _ in L]
    for a in range(1, len(L)):
        for b in range(1, len(H)): M[a][b] = mul(L[a], H[b])
        M[a][0] = xor(mul(rho, L[a]), *M[a][1:])
    for b in range(len(H)): M[0][b] = xor(H[b], *[M[a][b] for a in range(1, len(L))])
    return [M[a][b] for b in range(len(H)) for a in range(len(L))]
nn = np.tile(np.arange(1088), 2); live = np.repeat([0, 1], 1088); nb_ = planes(nn, 11); nu = planes(live, 1)[0]
Bt, H = hot(nb_[:5], ONE), hot(nb_[5:10], nu); xx = mul(nu, nb_[10]); yy = mul(xx, nb_[5])
At = [xor(H[0], xx, yy), xor(H[1], yy)] + H[2:] + [xor(xx, yy), yy]
Av, Bv = np.array([value([w], 2176) for w in At]), np.array([value([w], 2176) for w in Bt])
check("tables: A and B are the one-hot vectors of n, for all n under 1088", bool(np.all(Av == (np.arange(34)[:, None] == nn // 32) * live) and np.all(Bv == (np.arange(32)[:, None] == nn % 32))))
most, good = 0, True
for v in range(p):
    rows = ((np.arange(1088) + v + 196) % p < 393).reshape(34, 32); part = [h for h in range(34) if 0 < rows[h].sum() < 32]; most = max(most, len(part))
    mark = sum(Av[h] * (rows[h].astype(np.int64) @ Bv) for h in part[:3]) + sum(Av[h] for h in range(34) if rows[h].all())
    good &= bool(np.all(mark % 2 == live * ((nn + v + 196) % p < 393)))
check(f"Mark: at most {most} rows are neither empty nor full, and three terms give the table", most <= 3 and good)

# ---- sizes of programs ---------------------------------------------------------------------------------------------------
def blocks(nw, l):
    b = 2
    while b**l <= nw: b += 1
    c = [b] * l
    for i in range(l):
        if c[i] > 2 and np.prod(c) // c[i] * (c[i] - 1) > nw: c[i] -= 1
    return c
print("\nCheck 1 with folds: block counts, and whole elements at its position in the stream of masks")
nK, nP = 3 * (26 + 17 + 15), 64 + 32 + 32 + 26 * 24 + 17 * 24 + 15 * 16
for name, lK in (("one attempt", 3), ("several", 4)):
    cK, cP = blocks(nK, lK), blocks(nP, 4); print(f"{name}: K {cK}, {sum(2 * b - 2 for b in cK) + 1}; P {cP}, {sum(2 * b - 2 for b in cP) + 1}")
check("block counts lie in 2 to 8 and reach past the products", all(2 <= b <= 8 for c in (blocks(nK, 3), blocks(nK, 4), blocks(nP, 4)) for b in c) and (nK, nP) == (174, 1400))
check("anchors: each set of f holders misses one, for all profiles on slots", all(f + (N - f - 1) // (k - 1) * (k - 1) + 1 <= N and (N - f - 1) // (k - 1) >= 1 and k <= N - 2 * f for N in range(4, 32) for f in range(1, 13) if N > 3 * f for k in range(2, f + 2)))
check("a run of 16 attempts ends within 255 rounds", 7 + 16 * (6 + 1 + 1 + 2) + 1 <= 255)
up = lambda a, b: -(-a // b)                         # a block holds half an element of K, 4 strings modulo q or 12 modulo p
fetch = max(sum(up(rows * len(range(s, J, k)), 12) for s in range(k)) for rows, J in ((24, 26), (24, 17), (16, 15)) for k in range(1, 12))
masks = max([2 * (sum(2 * b - 2 for b in blocks(nK, l)) + 1) for l in (3, 4)] + [sum(up(26 * (2 * b - 2), 12) for b in blocks(nP, 4)) + up(26, 12)])
blinds = max(2 * 2 * 31, up(11 * 31, 4), up(26 * 2 * 31, 12))
check(f"ranges: at most {fetch} blocks for Fetch, {masks} for masks and {blinds} for blinds of a check, under 2^8; strings have numbers under 2^64", max(fetch, masks, blinds) < 2**8 and 12 * 4 * 2**16 * 2**32 < 2**64)

# ---- terms and work ------------------------------------------------------------------------------------------------------
lg = lambda x: log2(x.numerator) - log2(x.denominator)
call = 14 * (Fraction(1, 2**256) + Fraction(1, q**11) + Fraction(1, p**26)); link = Fraction(1, q**9) + Fraction(1, p**20) + Fraction((q + 1) * 2**43, nstar)
print(f"\nlog2: call {lg(call):.2f}, link {lg(link):.2f}, spare strings modulo q {lg(Fraction(8191, 2**23)**33):.1f}, modulo p {lg(Fraction(3, 1024)**33):.1f}, fresh bytes at 2^128 calls {1 + 256 - 512}")
check("call under 2^-248.9, link under 2^-189.9", lg(call) < -248.9 and lg(link) < -189.9)
a0 = Fraction(1048183, 2**20)**1280 * Fraction(16 * 523383, q)**1536
caps = Fraction(1, 2**300) + ((1 + a0) / 2)**420; slack = Fraction(1, 2**259) - Fraction(1, p**26) - Fraction(1, 2**299)
print(f"a0 = {float(a0):.6f}; caps of steps 1 and 2: 2^{lg(caps):.2f}; room in the last term: 2^{lg(slack):.2f}")
check("the caps cost under 2^-299, and draws from 512 bits fit the last term up to L = 2^200", caps < Fraction(1, 2**299) and (300 * 2**200 + 421) * 2816 * Fraction(2**24, 2**512) + 300 * Fraction(2**200, 2**512) < slack)
short = [Fraction(1)] + [Fraction(0)] * 49            # SampleInBall: 8 bytes of signs, then 248 for 49 places
for _ in range(248):
    for i in range(48, -1, -1): mv = short[i] * Fraction(208 + i, 256); short[i] -= mv; short[i + 1] += mv
print(f"256 uniform bytes do not suffice for SampleInBall: 2^{lg(1 - short[49]):.1f}")
check("this chance is under 2^-300", 1 - short[49] < Fraction(1, 2**300))
a = 0.195 * 0.9957                                   # a simulated view passes all places and the count
for L in (1, 814):
    heads = (1 - (1 - a)**L) / a; tails = sum((1 - (1 - a)**i) / a for i in range(L)) / L; Gs = heads; ends = (a * Gs + Gs / L) / 2
    step1 = (heads + tails) / 2 / ends; step2 = (1 - a) / ((1 - a) / 2)
    print(f"L = {L}: simulated draws for an attempt, mean about {step1 + step2:.1f}, at most {300 * L + 421}")
print("all checks hold" if not bad else "a check failed")
raise SystemExit(1 if bad else 0)
