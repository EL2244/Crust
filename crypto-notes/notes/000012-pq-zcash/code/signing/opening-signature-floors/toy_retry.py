# exact toy of the retry step and of the tilt P*(c,Ev)<=(1+N)P(c,Succ): random adaptive Com/Open/V, V = maximal
# perfectly complete verifier
import itertools, random
from collections import defaultdict
from multiprocessing import Pool

D, R, N, q = 7, 12, 2, 2
Hs = list(itertools.product((0, 1), repeat=D))


def one(seed):
    g = random.Random(seed)
    memo = {}

    def ch(key, f):
        if key not in memo:
            memo[key] = f()
        return memo[key]

    def com(r, H):
        a = ch(('c', r), lambda: g.randrange(D))
        b = ch(('c', r, H[a]), lambda: g.choice([v for v in range(D) if v != a]))
        W = (r, a, H[a], b, H[b])
        return W, ch(('cm', W), lambda: g.randrange(2))

    def opn(W, I, H):
        o = ch(('o', W, I), lambda: g.randrange(D))
        first = ch(('x', W, I, H[o]), lambda: g.choice([W[1], W[3], o]))
        return (first, ch(('y', W, I, H[o]), lambda: g.randrange(2))), o

    def ver(cm, I, X, H):
        a = X[0]
        b = ch(('v', cm, I, X, H[a]), lambda: g.choice([v for v in range(D) if v != a]))
        return (a, b), (cm, I, X, H[a], H[b])

    wl = []
    ok = set()
    for r in range(R):
        for H in Hs:
            W, cm = com(r, H)
            wl.append((W, cm, H))
            for I in (0, 1):
                ok.add(ver(cm, I, opn(W, I, H)[0], H)[1])
    res = [9, 0, 0, 9]
    t = 0.3

    def close(ws, L, k):
        Z = sum(p for _, p, _ in ws)
        if Z <= 0:
            return
        w = [0 if v in L else sum(p for i, p, _ in ws if v in (wl[i][0][1], wl[i][0][3])) / Z for v in range(D)]
        v = next((v for v in range(D) if w[v] > t), None)
        if v is None:
            return k(ws, L, w, Z)
        for y in (0, 1):
            close([e for e in ws if wl[e[0]][2][v] == y], L | {v}, k)

    def tgt(i, I, L):
        W, cm, H = wl[i]
        c = ver(cm, I, opn(W, I, H)[0], H)[0]
        return next((v for v in c if v in (W[1], W[3]) and v not in L), None)

    def final(ws, L, w, Z):
        succ = sum(p / 2 for i, p, _ in ws for I in (0, 1) if tgt(i, I, L) is None)
        ev = sum(s[I] / 2 for i, p, s in ws for I in (0, 1) if tgt(i, I, L) is None)
        if ev > 0:
            res[1] = max(res[1], ev / succ / (1 + N))
        pw = defaultdict(float)
        ph = defaultdict(float)
        for i, p, _ in ws:
            pw[wl[i][0]] += p / Z
            ph[wl[i][2]] += p / Z
        cm = wl[ws[0][0]][1]
        acc = 0
        for W2, a in pw.items():
            if a <= 0:
                continue
            for H, b in ph.items():
                H2 = list(H)
                H2[W2[1]] = W2[2]
                H2[W2[3]] = W2[4]
                for I in (0, 1):
                    if ver(cm, I, opn(W2, I, H2)[0], H)[1] in ok:
                        acc += a * b / 2
        res[0] = min(res[0], acc - (1 - 3 * max(w)) * succ / Z)
        res[3] = min(res[3], acc - succ / Z)
        res[2] += max(w) > 0

    def step(ws, L, w, Z):
        final([(i, p, (0, 0)) for i, p, _ in ws], L, w, Z)
        for out in list(range(D)) + [None]:
            n = []
            for i, p, _ in ws:
                Q = (wl[i][0][1], wl[i][0][3])
                pr = sum(1 / N for v in Q if (v == out and v not in L) or (out is None and v in L))
                s = tuple((p * (tgt(i, I, L) == out) if tgt(i, I, L) is not None else p * pr) for I in (0, 1))
                if pr > 0:
                    n.append((i, p * pr, s))
            close(n, L, final)

    for c in (0, 1):
        close([(i, 1 / len(wl), None) for i in range(len(wl)) if wl[i][1] == c], frozenset(), step)
    return res


if __name__ == '__main__':
    Rr = Pool().map(one, range(48))
    print(
        'min acc-(1-z w)succ',
        min(r[0] for r in Rr),
        'max tilt/(1+N)',
        max(r[1] for r in Rr),
        'views with unlearned points',
        sum(r[2] for r in Rr),
        'min acc-succ',
        min(r[3] for r in Rr),
    )
