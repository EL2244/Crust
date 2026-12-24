# Toy read at one site, word 2x3 over GF(2^16); a draw casts any number of votes (successors or closing lists), line
# ends after nu votes
import random

P = 0x1100B
ex = [0] * 131070
lg = [0] * 65536
x = 1
for i in range(65535):
    ex[i] = x
    ex[i + 65535] = x
    lg[x] = i
    x <<= 1
    if x & 0x10000:
        x ^= P


def mul(a, b):
    return 0 if a == 0 or b == 0 else ex[lg[a] + lg[b]]


def div(a, b):
    return 0 if a == 0 else ex[lg[a] + 65535 - lg[b]]


K = 65536
k1, k2 = 2, 3


def ev(O, a, b):
    s = 0
    for i in range(k1):
        for j in range(k2):
            s ^= mul(mul(a[i], O[i][j]), b[j])
    return s


def draw(adv, a, b, R):
    th, ph, D, O, others, mode = adv
    v = []
    t = R.random() < th
    if t:
        v.append(ev(O, a, b))
    if R.random() < ph:
        for d in range(D - (1 if t else 0)):
            v.append(ev(others[d], a, b) if mode == 'words' else R.randrange(K))
    R.shuffle(v)
    return t, v


def line(adv, a0, b0, w0, da, db, lin, io, nu, R, cnt):
    seen = {}
    places = set()
    votes = 0
    while True:
        eta = R.randrange(K)
        a = [a0[i] ^ mul(eta, da[i]) for i in range(k1)]
        b = [b0[j] ^ mul(eta, db[j]) for j in range(k2)]
        t, v = draw(adv, a, b, R)
        cnt[0] += 1
        if not v:
            continue
        if eta == 0 or eta in places:
            return None
        places.add(eta)
        new = set()
        for w in v:
            num = w ^ w0 ^ mul(eta, lin)
            new.add(div(num, eta if io == 1 else mul(eta, eta)))
        for e in new:
            if e in seen:
                return e
        for e in new:
            seen[e] = 1
        votes += len(v)
        if votes >= nu:
            return None


def trial(adv, nu, R, cnt):
    O = adv[3]
    a0 = [R.randrange(K) for _ in range(k1)]
    b0 = [R.randrange(K) for _ in range(k2)]
    w0 = ev(O, a0, b0)
    e1 = lambda i, n: [1 if x == i else 0 for x in range(n)]
    o1 = [line(adv, a0, b0, w0, e1(i, k1), [0] * k2, 0, 1, nu, R, cnt) for i in range(k1)]
    o2 = [line(adv, a0, b0, w0, [0] * k1, e1(j, k2), 0, 1, nu, R, cnt) for j in range(k2)]
    if None in o1 or None in o2:
        return False
    for i in range(k1):
        for j in range(k2):
            if line(adv, a0, b0, w0, e1(i, k1), e1(j, k2), o1[i] ^ o2[j], 2, nu, R, cnt) != O[i][j]:
                return False
    return True


R = random.Random(1)
rw = lambda: [[R.randrange(K) for _ in range(k2)] for _ in range(k1)]
nl = k1 + k2 + k1 * k2
for mode in ('junk', 'words'):
    for th, ph, D, nu in (
        (1, 0, 1, 24),
        (0.5, 0.5, 4, 40),
        (0.2, 0.3, 8, 40),
        (0.05, 0.1, 8, 40),
        (0.02, 0.02, 16, 40),
        (0.1, 0.05, 30, 40),
        (0.3, 1, 3, 40),
        (0.01, 0.002, 8, 24),
    ):
        adv = (th, ph, D, rw(), [rw() for _ in range(D)], mode)
        n = 1500
        cnt = [0]
        miss = sum(0 if trial(adv, nu, R, cnt) else 1 for _ in range(n)) / n
        mu = th + ph * (D - th)
        bound = nl * (2 * mu / nu + ((nu + D) ** 2 / 2 + (nu + 1) ** 2 / 2) / K)
        print(
            mode,
            'th',
            th,
            'ph',
            ph,
            'D',
            D,
            'nu',
            nu,
            'miss mass %.4f' % (miss * th),
            'bound %.4f' % bound,
            '(erasure part %.4f)' % (nl * 2 * mu / nu),
            'draws*th/line %.2f' % (cnt[0] / n * th / nl),
        )
