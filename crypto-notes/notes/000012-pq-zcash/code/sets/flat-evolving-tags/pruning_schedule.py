# pruning bounds, double spends and query load (ideal hashes)
from math import log, exp, ceil


# 1. worst held values per n_b, every entry free to choose its expiry
def held(E, L, phi, g, K):
    e = lambda t: K + t // E
    U = lambda t: K + max(0, t - L) // E
    w1 = w2 = 0
    for P in range(0, 14 * E):
        tip = P + phi
        a = b = 0
        for t in range(2, tip + 1):
            best = 0
            xs = {U(h) + 1 for h in range(max(0, t - 2 * E - g) // g * g, t - 1, g) if e(t) <= U(h) + 1}
            s = e(P) < e(t) + 2
            a += s and bool(xs)
            for x in xs:
                l = U(P) < 2 * (x // 2) + 2
                best = max(best, (s + l) if e(t) != 2 * (x // 2) else max(s, l))
            b += best
        w1 = max(w1, a)
        if U(P) >= K + 3:
            w2 = max(w2, b)
    return w1, 2 * E + phi, w2, 4 * E + phi


for p in ((8, 2, 1, 1, 3), (8, 4, 2, 2, 3), (8, 4, 4, 2, 2), (12, 6, 3, 1, 4), (12, 2, 2, 2, 3)):
    print('held', p, held(*p))


# 2. two spends, mixed archive, schedule change, arbitrary (non-greedy) pointer walks: reachable pointers by BFS
def ds(E, L, K, mut=''):
    e = lambda t: K + t // E
    U = lambda t: K + max(0, t - L) // E
    T = 9 * E
    n = 0
    sg = lambda y: int(y >= K + 3)
    for b in range(0, 2 * E):
        for t1 in range(b + 2, 5 * E):
            for h1 in range(b, t1 - 1):
                x1 = U(h1) + 1
                if e(t1) > x1:
                    continue
                unit = {(e(t1), (sg(e(t1)), e(t1)))}
                pair = {(x1 // 2, (sg(2 * (x1 // 2)), 2 * (x1 // 2)))}
                for t2 in range(t1, T):
                    u = U(t2 - 1)
                    R = {2 * e(b)}
                    st = [2 * e(b)]
                    while st:
                        Z = st.pop()
                        nx = set(range(Z))
                        for s in ((0, 1) if mut == 'sid' else (None,)):
                            for y in range(u):
                                if 2 * y <= Z and (y, (sg(y) if s is None else s, y)) not in unit:
                                    nx.add(2 * y + 2)
                            for i in range(u // 2):
                                late = mut == 'latelog' and 2 * i - 1 <= K + 2 <= 2 * i + 1 and e(t1) < K + 2
                                if 4 * i - 1 <= Z and (late or (i, (sg(2 * i) if s is None else s, 2 * i)) not in pair):
                                    nx.add(4 * i + 3)
                            if mut == 'name':
                                for i in range(u):
                                    if 4 * i - 1 <= Z and (i, (sg(2 * i), 2 * i)) not in unit:
                                        nx.add(4 * i + 3)
                        for z in nx - R:
                            R.add(z)
                            st.append(z)
                    for f in {U(h) for h in range(b, t2 - 1) if e(t2) <= U(h) + 1}:
                        n += 1
                        if max(R) >= 2 * f and not f <= e(t1) <= e(t2):
                            return 'DOUBLE', b, t1, h1, t2, f
    return 'safe', n


for E, L, K in ((3, 1, 2), (3, 1, 3), (4, 2, 3), (4, 0, 2)):
    print('ds', E, L, K, ds(E, L, K))
for m in ('sid', 'name', 'latelog'):
    print('mutation', m, ds(4, 1, 3, m))
# 3. lookup load, weights and storage under the assumed age distribution.
# 'cap needed' is the weight cap n_w that carries the nominal load. 'depth allows' and 'window GB at that cap' show what
# one shared cap on slots and weight would mean: the most slots per block that fit a tile, and the window if n_b were
# raised to n_w.
E, L, K = 4096, 1024, 3
e = lambda t: K + t // E
U = lambda t: K + max(0, t - L) // E
yr = 365.25 * 86400 / 75 / E
N = 400000
lo, hi = log(192), log(2.5 * yr * E)
ru = rp = 0
for j in range(N):
    age = exp(lo + (hi - lo) * (j + 0.5) / N)
    t = 300 * E + (j * 2654435761) % (54 * E)
    f = U(t - 12)
    z = e(int(t - age))
    if z < f - K:
        ru += f - K - z
        rp += (-(-(2 * (f - K) - 3) // 4)) - (2 * z + 1) // 4 + 1
ru /= N
rp /= N
print('catch-up reads per real input', ru, rp)
for nb, D, kb, kp, lv, lp in ((15000, 16, 3.923, 4.051, 0.7747, 0.7368), (7.5e6, 22, 4.647, 4.775, 0.8276, 0.7462)):
    s = nb / 75 * 0.75
    print(
        'qps',
        s * ru,
        s * rp,
        'MB/s',
        s * ru * kb / 1e3,
        s * rp * kp / 1e3,
        'fresh qps',
        nb / 75 * 3,
        'hot TB 2.5y',
        32 * nb * E * yr * 2.5 / 1e12,
    )
    print(
        ' weight per tx',
        2 + 2 * lv,
        'tps at one cap',
        nb / (2 + 2 * lv) / 75,
        'cap needed',
        nb / 2 * (2 + 2 * lv),
        'depth allows',
        2 * 3**D / E,
        'window GB at that cap',
        32 * nb / 2 * (2 + 2 * lv) * 8320 / 1e9,
    )
    print(' both tags+leaves TB/y', 96 * nb * E * yr / 1e12)
    base = 7 + 1 + 3 + 1 + 1 + (30 if D == 16 else 36)
    print(' slot by K', [(k, base + (k + 2) // 2 + 1 + k * (1 + D)) for k in (3, 5, 7, 9, 10, 11)])
