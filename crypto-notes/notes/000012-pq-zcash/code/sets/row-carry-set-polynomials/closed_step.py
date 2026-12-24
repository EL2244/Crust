# Step size of closed recursion (best WHIR or Ligerito schedule) and of open steps carrying sets. Unit: one proved
# BLAKE3 compression.
import math, itertools, sys


def cap(t, d, a=2):
    lv = math.ceil(d / math.log2(a) - 1e-9)
    return min((a**c - 1) // (a - 1) + t * (lv - c) for c in range(lv + 1))


def tq(b, lam):
    return math.ceil(lam / (b / 2 - 0.0704))


EL = 14000 / 256  # elements per unit


# verifier cost of a tree with m rows of 2^lk, rate 2^-b : hash + mu*(fold m + weight lk+1) per query
def T(m, lk, b, lam, mu, w=True):
    t = tq(b, lam)
    return cap(t, lk + b) + t * math.ceil(m / 2) + mu * t * (m + (lk + 1 if w else 0))


# S elements; Ligerito/WHIR with free later rates, total later encoding <= budget*first
def closed(S, b, lam, mu, budget):
    best = None
    for lk in (13, 14, 15, 16):
        m = math.ceil(S / 2**lk)
        h = T(m, lk, b, lam, mu) + 2 * math.ceil(math.log2(max(m, 2))) + 4
        e0 = m * 2 ** (lk + b)
        for ks in [x for n in (1, 2, 3) for x in itertools.product((2, 3, 4, 5), repeat=n)]:
            if sum(ks) > lk:
                continue
            for f in itertools.product(range(0, 5), repeat=len(ks)):
                v, c, e, ld = lk, h, 0, math.floor(math.log2(e0))
                for k, s in zip(ks, f):
                    bb = ld - s - v
                    if bb < 2:
                        c = 1e9
                        break
                    e += 2 ** (v + bb)
                    c += T(2**k, v - k, bb, lam, mu) + 2 * k + 4
                    v -= k
                c += 2**v * (0.5 + 4 * mu)
                if e <= budget * e0 and (best is None or c < best[0]):
                    best = (c, lk, m, ks, f, e0 + e)
    return best


def opened(S, b, lam, mu, budget, sets, nG, b1s=range(3, 9), lks=(13, 14, 15)):
    best = None
    for lk in lks:
        m = math.ceil(S / 2**lk)
        h = T(m, lk, b, lam, mu) + 2 * math.ceil(math.log2(max(m, 2))) + 4
        e0 = m * 2 ** (lk + b)
        r = 2 ** (lk - 13) + 1 + sets
        for b1 in b1s:
            e = r * 2 ** (13 + b1)
            t = tq(b1, lam)
            c = (
                h
                + 16 * 3
                + 6
                + 8
                + 25
                + r / 2
                + nG * T(r, 13, b1, lam, mu, False)
                + (mu * t * (14 + 2 * sets) if nG else 0)
            )
            if e <= budget * e0 and (best is None or c < best[0]):
                best = (c, lk, m, r, b1, e0 + e, e)
    return best


def fix(f, extra):
    S = 2**18
    for _ in range(60):
        r = f(S)
        S2 = (2 * r[0] + extra) * EL
        if abs(S2 - S) < 1 or S2 > 2**22:
            break
        S = S2
    return S2 / EL, r


for lam, mu, piop in ((128, 0.04, 200), (128, 0.02, 200), (128, 0.09, 200), (128, 0.47, 200)):
    for b in (2, 3, 4):
        ex = 2 * piop + 100
        c = fix(lambda S: closed(S, b, lam, mu, 0.9), ex)
        print(
            'lam',
            lam,
            'mu',
            mu,
            'b0',
            b,
            'closed step units %.0f (2^%.2f el) per-proof %.0f' % (c[0], math.log2(c[0] * EL), c[1][0]),
            c[1][1:5],
            'enc 2^%.2f' % math.log2(c[1][5]),
        )
        for nG in (1, 2):
            print(
                '    nG',
                nG,
                [
                    (lambda o: (round(o[0]), round(math.log2(o[0] * EL), 2), o[1][1:5], round(math.log2(o[1][5]), 2)))(
                        fix(lambda S: opened(S, b, lam, mu, 0.9, s, nG), ex)
                    )
                    for s in (0, 1, 2, 3, 6)
                ],
            )
        sys.stdout.flush()
