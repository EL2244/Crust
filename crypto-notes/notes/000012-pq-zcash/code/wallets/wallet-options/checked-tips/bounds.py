# Checked tips: cover, weight floor L, forgery bound eps, bytes, honest voids. Ideal work; time in blocks.
# Suffix C: full headers; suffix S: sampled headers. The unit u is fixed by the point; slack Z0 applies where L < K.
import math, random, sys

M = 32
PER = 8
E = 4096
CS = 4
K = 24
Z0 = 16
DAY = 1152
Y = 420768  # blocks a day and a year at 75 s a block


def cover(a, t, per=PER, m=M):
    # rows a..t-1 (half open), aligned nodes; size 1 in the top m; size<= (t-end)/per
    out = []
    p = a
    while p < t:
        s = 1
        while p % (2 * s) == 0 and p + 2 * s <= t - m and 2 * s * per <= t - (p + 2 * s):
            s *= 2
        out.append((p, s))
        p += s
    return out


def LB(ws, full, lam):
    # min sum s_i w_i, prod s_i >= 2^-lam ; water level u: s_i=min(1,u/w_i)
    if lam == 0 or not ws:
        return full + sum(ws)
    w = sorted(ws, reverse=True)
    acc = 0.0
    L = lam * math.log(2)
    for k in range(1, len(w) + 1):
        acc += math.log(w[k - 1])
        u = math.exp((acc - L) / k)
        if k == len(w) or u >= w[k]:
            return full + k * u + sum(w[k:])


def fC(D):
    return D / 2 - 8


def fS(D):
    return min(D / 2 - 8, D / 5 + CS)


def iC(n):
    return 2 * (n + 8)


def iS(n):
    return max(2 * (n + 8), 5 * (n - CS))


def ch(mu, n):
    return 1.0 if mu >= n else math.exp(-mu + n * (1 + math.log(mu / n)))


def eps(inv, K, b, z0=0):
    s = 0
    for n in range(K, K + 100000):
        x = ch(b * (inv(n + 1) + 3 + z0), n)
        s += x
        if s >= 1:
            return 1
        if n > K + 3000 and x < s * 1e-12:
            break
    return s


def test(d, tm, a, t, clock, f, lam, u, c=32):
    if t - a > 2 * (clock - min(tm[a - c : a])) + 16:
        return False
    if lam == 0:  # full: row by row
        l = 0
        for h in range(t - 1, a - 2, -1):
            if l < f(clock - (tm[h] if h >= a else min(tm[a - c : a])) - (Z0 if l < K else 0)):
                return False
            l += min(1, d[h] / u)
        return True
    cv = [(a - c, c)] + cover(a, t)
    ag = [(sum(d[p : p + s]) / max(u, max(d[p : p + s])), min(tm[p : p + s]), s) for p, s in cv]
    for i, (w, T, s) in enumerate(ag):
        l = LB([x[0] for x in ag[i + 1 :] if x[2] > 1], sum(x[0] for x in ag[i + 1 :] if x[2] == 1), lam)
        if l < f(clock - T - (Z0 if l < K else 0)):
            return False
    return True


if __name__ == "__main__":
    print("nodes an octave, lam, least L / rows above a node (level work), same with the node's rows")
    for per in (8, 16):
        for lam in (16, 24, 32):
            r = 1
            r2 = 1
            for t in (5000, 7777, 8191, 8192, 420768 + 4096, 50001):
                cv = cover(4096 if t < 9000 else 0, t, per)
                for i in range(len(cv)):
                    up = cv[i + 1 :]
                    X = sum(s for _, s in up)
                    if X:
                        l = LB([s for _, s in up if s > 1], sum(1 for _, s in up if s == 1), lam)
                        r = min(r, l / X)
                        r2 = min(r2, l / (X + cv[i][1])) if X > 40 else r2
            print(per, lam, round(r, 3), round(r2, 3))
    cv = cover(0, 8192 + 1000)
    for i in range(len(cv)):
        up = cv[i + 1 :]
        l = LB([s for _, s in up if s > 1], sum(1 for _, s in up if s == 1), 32)
        if l < 100:
            print("depth for LB>=100 about", sum(s for _, s in cv[i:]))
            break
    R = random.Random(5)
    worst = 0
    for _ in range(300):
        w = [R.uniform(1, 50) for _ in range(3)]
        best = min(
            sum(x * 2**-y for x, y in zip(w, (i / 20, j / 20, 3 - i / 20 - j / 20)))
            for i in range(61)
            for j in range(61 - i)
        )
        worst = max(worst, LB(w, 0, 3) - best)
    print("LB at most a grid search:", worst < 1e-9)
    for KK, z in ((24, 0), (100, 0), (18, 16), (80, 16), (94, 16)):
        for b in (0.05, 0.1, 0.15, 0.2, 0.3):
            c, s = eps(iC, KK, b, z), eps(iS, KK, b, z)
            print(
                "eps K",
                KK,
                "z0",
                z,
                "beta",
                b,
                "full %.0e sampled %.0e | day %.0e %.0e | year %.0e %.0e"
                % (c, s, min(1, DAY * c), min(1, DAY * s), min(1, Y * c), min(1, Y * s)),
            )
    # the second case of Theorem 6.1(iv): 32 or more of the adversary's blocks in a row, from the same race as CP below
    for b in (0.05, 0.1, 0.2):
        r = 4 * b / (1 + b) ** 2
        print("run of 32, beta", b, "%.0e | year %.0e" % (r**32 / (1 - r), Y * r**32 / (1 - r)))

    # Theorem 6.1(ii) at the best j, estimating CP(j) as r^j/(1-r) per unit of time: a Chernoff bound on a private race
    def cp(b, j):
        r = 4 * b / (1 + b) ** 2
        return r**j / (1 - r)

    for KK, b in ((24, 0.05), (100, 0.05), (100, 0.1), (100, 0.15), (100, 0.2)):
        c, s = (min(eps(i, KK - j, b, Z0) + cp(b, j) for j in range(1, KK)) for i in (iC, iS))
        print(
            "dropped K",
            KK,
            "beta",
            b,
            "full, sampled | day %.0e %.0e | year %.0e %.0e"
            % (min(1, DAY * c), min(1, DAY * s), min(1, Y * c), min(1, Y * s)),
        )
    # the event in the proof at one instant: hostile rows reach max(K,f(age)) within their window
    R = random.Random(3)
    for b, KK in ((0.1, 10), (0.15, 20), (0.2, 20)):
        w = 0
        for _ in range(40000):
            t = 0
            n = 0
            while t < 400:
                t += R.expovariate(b)
                n += 1
                if n >= KK and n >= fC(t - 2):
                    w += 1
                    break
        print("beta", b, "K", KK, "event, run", w / 40000, "bound %.2g" % eps(iC, KK, b))
    s = 1500
    nb = 56  # assumed bytes of a header with its body digest, and of a node

    def by(a, t):
        cv = cover(a, t)
        return sum(s + nb * (z > 1) + nb * int(math.log2(z)) for _, z in cv), len(cv), nb * len(cv)

    R = random.Random(1)

    def mean(g, grid):
        v = []
        for _ in range(400):
            last = R.randrange(10**6, 2 * 10**6)
            a = ((last - 300) // grid) * grid
            v.append(by(a, last + g))
        return [round(sum(x[i] for x in v) / len(v)) for i in range(3)] + [max(x[0] for x in v)]

    for g in (384, 1152, 35064, 105192, 420768):
        print(
            "gap",
            g,
            "bytes full",
            g * s,
            "sampled (mean bytes, nodes, list bytes, max) grid E",
            mean(g, E),
            "grid 32",
            mean(g, 32),
        )
    print("ten years", 4207680 * s, by(0, 4207680))
    # honest voids, full and sampled, under rate changes and back-dates; ret is the retarget window
    R = random.Random(2)
    P = 4608

    def chain(n, rate, ret, bd):
        d = []
        tm = []
        T = 0
        x = 1.0
        for h in range(n):
            g = R.expovariate(rate(h) / x)
            T += g
            d.append(x)
            tm.append(T + R.uniform(-1, 1) - (bd if R.random() < 0.1 else 0))
            if ret:
                x *= min(1.1, max(1 / 1.1, math.exp((1 - g) / ret)))
        return d, tm, T + R.expovariate(rate(n) / x) + R.uniform(-1, 1)

    N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for ret in (64, 24):
        for name, fall, back, bd in (
            ("level", 1, 0, 0),
            ("x.8", 0.8, 0, 0),
            ("x.7", 0.7, 0, 0),
            ("x.6", 0.6, 0, 0),
            ("x.5", 0.5, 0, 0),
            ("x2", 2, 0, 0),
            ("1-2-1", 2, 1, 0),
            ("back16", 1, 0, 16),
            ("back24", 1, 0, 24),
            ("back32", 1, 0, 32),
            ("back48", 1, 0, 48),
        ):
            vc = vs = 0
            for _ in range(N):
                n = R.randrange(700, 4800)
                at = P + R.randrange(0, n)
                at2 = at + R.randrange(100, 1500) if back else 10**9
                d, tm, ck = chain(P + n, lambda h: (fall if at <= h < at2 else 1), ret, bd)
                u = sum(d[P - 4096 : P]) / 4096
                vc += not test(d, tm, P, P + n, ck, fC, 0, u)
                vs += not test(d, tm, P, P + n, ck, fS, 32, u)
            print("voids ret", ret, name, vc, vs, "of", N, flush=True)
