# Toy model of the block rules: labels, closing classes, no successor cap, clear lists w, pruning, reorganisations.
# Ideal proofs; SHA-256 links.
# Switches: 'low' admits future labels, 'hidden' admits withheld lists, 'win' caps the age of a predecessor.
import hashlib, random

R, E, P, FIN = 3, 16, 30, 3
G = lambda *x: hashlib.sha256(repr(x).encode()).hexdigest()[:16]


class Tk:  # one class a tick; round R+1 = closing with filled places
    def __init__(s, rnd, lab, pred, adm, fill, salt, wpub=True):
        s.r, s.e, s.pred, s.adm, s.fill, s.wpub = rnd, lab, pred, tuple(adm), fill, wpub
        s.lk = G('pid', rnd, lab, pred and pred.lk, [a.lk for a in adm], fill, salt)


def cohort(lab, adm, fill, salt, wpub=True, start=None):
    ts = []
    p = start
    for r in range((p.r if p else 0) + 1, R + 2):
        p = Tk(r, lab, p, adm if r == 1 else (), fill if r == R + 1 else 0, salt, wpub or r <= R)
        ts.append(p)
    return ts


def clo(t, S):
    if t.lk in S:
        return
    if t.pred:
        clo(t.pred, S)
    for a in t.adm:
        clo(a, S)
    S[t.lk] = t


class V:
    def __init__(s, prune, off):
        s.h = 0
        s.L = {}
        s.prune = prune
        s.off = off
        s.cnt = {}
        s.first = {}

    def cp(s):
        v = V(s.prune, s.off)
        v.h = s.h
        v.L = dict(s.L)
        v.cnt = dict(s.cnt)
        v.first = dict(s.first)
        return v

    def live(s, e):
        y = s.h // E
        return (e <= y or 'low' in s.off) and y <= e + 1

    def okt(s, t, L, priv):
        if t.lk in L or not s.live(t.e):
            return False
        if t.pred and (t.pred.lk not in L or t.pred.e != t.e):
            return False
        if any(a.lk not in L or a.e != t.e or a.r != R + 1 for a in t.adm):
            return False
        if not t.wpub and not ('hidden' in s.off and priv):
            return False
        if 'win' in s.off and t.pred and s.h - s.first.get(t.pred.lk, s.h) > 2:
            return False
        return True

    def block(s, ts, tops, priv=False):
        L = dict(s.L)
        w = 0
        took = []
        for t in ts:
            if s.okt(t, L, priv) and w + t.fill <= P:
                L[t.lk] = t
                w += t.fill
                took.append(t)
        acc = [k for k in tops if k.lk in L and s.live(k.e)]
        for t in took:
            s.cnt[t.e] = s.cnt.get(t.e, 0) + t.fill
            s.first[t.lk] = s.h
        s.L = L
        s.h += 1
        if s.prune:
            s.L = {k: t for k, t in s.L.items() if s.h // E <= t.e + 1}
        return [t.lk for t in took], [k.lk for k in acc]


def run(off, sd, nb=110):
    rd = random.Random(sd)
    a, b = V(True, off), V(False, off)
    hist = []
    pend = []
    pool = []
    diff = 0
    dead = 0
    tot = 0
    last = []
    for i in range(nb):
        y = a.h // E
        hist.append((a.cp(), b.cp()))
        land = [t for t in a.L.values() if t.r == R + 1 and t.e == y]
        c = cohort(y, [x for x in last if x.e == y][-2:] + land[-2:], 2, ('H', sd, i))
        last.append(c[-1])
        pool += c
        # a cohort of one waits to be mined
        slow = cohort(y, [], 1, ('S', sd, i))
        pend.append([c[-1], a.h])
        pend.append([slow[-1], a.h + rd.randrange(4)])
        adv = rd.random() < 0.3
        ts = []
        if adv:
            J = cohort(y, [], 1, ('J', sd, i), wpub=False)
            far = cohort(y + 40, [], P, ('F', sd, i))
            far2 = cohort(40, [], P - 2, ('F2', sd, i))
            ts = J + slow[:1] + cohort(y, [], 1, ('X', sd, i), start=c[0]) + far2 + far
            pool += J
            ts = c[:1] + ts if rd.random() < 0.5 else ts
            tops = []
        else:
            S = {}
            tops = [p[0] for p in pend if p[1] <= a.h]
            for k in tops:
                clo(k, S)
            ts = list(S.values())
        ra, rb = a.block(ts, tops, adv), b.block(ts, tops, adv)
        diff += ra != rb
        for p in list(pend):
            if p[0].lk in ra[1]:
                pend.remove(p)
                p.append(a.h)
                tot += 1
                pool.append(p)
            elif a.h // E > p[0].e + 1:
                pend.remove(p)
                dead += 1
                tot += 1
        if rd.random() < 0.15 and len(hist) > FIN:
            d = rd.randrange(1, FIN)
            a, b = (x.cp() for x in hist[-d])
            h0 = a.h
            del hist[-d:]
            for p in [q for q in pool if isinstance(q, list) and q[2] > h0]:
                pool.remove(p)
                pend.append(p[:2])
                tot -= 1
            for _ in range(d + 1):
                hist.append((a.cp(), b.cp()))
                a.block([], [])
                b.block([], [])
    return diff, dead, tot, max(b.cnt.values())


for off in ((), ('low',), ('hidden',), ('win',)):
    r = [run(off, s) for s in range(60)]
    print(
        'switch',
        off,
        'pruned!=full',
        sum(x[0] for x in r),
        'honest objects dead %.3f' % (sum(x[1] for x in r) / sum(x[2] for x in r)),
        'max places a label',
        max(x[3] for x in r),
        'bound 2EP',
        2 * E * P,
    )
