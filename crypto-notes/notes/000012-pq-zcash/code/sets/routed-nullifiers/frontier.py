"""Rule C5 as written, block by block, with certificates that arrive late or never. Checks Lemma 2(a), (b), (d), (e) and (g) after
every block, and that the listed covers give the horizons of Theorem 2. Then runs C5 at the default against builders of a given capacity."""

from schedule import Schedule
import random, heapq


class C5:
    def __init__(s, S, X, K):
        s.S, s.X, s.K = S, X, K
        s.T = []
        s.F = 0
        s.entered = set()
        s.covers = set()

    def canonical(s):
        return s.T == [(n.id, n.a, n.b) for n in s.S.canon(s.F)]

    def step(s, U, avail):
        "avail(b): the whole tile of the schedule node v[b] is short or certified. Returns the fragments added"
        S = s.S
        frags = []
        while True:
            bd = {0} | {t[2] for t in s.T}
            can = s.canonical()
            c = [
                n
                for n in map(S.node, range(1, U + 1))
                if n.b not in s.entered
                and avail(n.b)
                and n.a in bd
                and (n.b in bd or n.b > s.F and (n.b - n.a > 1 or can))
            ]
            if c:
                n = c[0]
                s.entered.add(n.b)
                s.T = [t for t in s.T if t[2] <= n.a] + [(n.id, n.a, n.b)] + [t for t in s.T if t[1] >= n.b]
                s.F = max(s.F, n.b)
            elif U - s.F > s.X:
                n = max((n for n in S.A(s.F) if n.b <= U), key=lambda n: (n.b, n == S.unit(s.F)))
                s.T.append((n.id, s.F, n.b))
                frags.append((s.F, n.b))
                s.F = n.b
            else:
                break
        for j in range(max(1, len(s.T) - s.K + 1)):
            s.covers.add(tuple(t[1:] for t in s.T[j : j + s.K]))
        s.covers.add(tuple((x, x + 1) for x in range(max(0, U - s.K), U)))
        return frags


def slots(covers, z, goal):
    "fewest chained slots that move the pointer from z to goal"
    n = 0
    while z < goal:
        best = z
        for c in covers:
            y = z
            for a, b in c:
                if a <= y:
                    y = max(y, b)
            best = max(best, y)
        if best == z:
            return None
        z = best
        n += 1
    return n


def run(w, k, K, L, G, phi, lam, D, X, snat, p, r):
    S = Schedule(w, k)
    Q = S.P
    c = C5(S, X, K)
    H = (3 * Q + 4) * L
    cl = lambda b: b * L + G
    cert = {
        b: (1e9 if r.random() < p else cl(b) + phi + r.choice([0, lam, r.randrange(3 * L + 1), r.randrange(2 * Q * L)]))
        for b in range(1, H)
    }
    F = []
    can = []
    cov = []
    f0 = lambda h: F[h - D] if h >= D else 0
    B = min(Q, -(-(G + phi + lam + D + X * L) // L))
    n = 0
    for t in range(H):
        U = max(0, (t - G - phi - lam) // L)
        av = lambda b: S.node(b).b - S.node(b).a <= snat or cert[b] <= t
        old = c.F
        for a, b in c.step(U, av):
            assert b - a <= X + 1 and a >= f0(t - G)
        assert (
            old <= c.F
            and U - X <= c.F <= U
            and [x[1] for x in c.T] == [0] * bool(c.T) + [x[2] for x in c.T[:-1]]
            and (c.T[-1][2] if c.T else 0) == c.F
        )
        if all(av(b) for b in range(1, c.F + 1)):
            assert c.canonical()
        if all(av(b) for b in range(1, U + 1)):
            assert c.F == U
        F.append(c.F)
        can.append(c.canonical())
        cov.append(set(c.covers))
        if B * L >= G + phi + lam + D + X * L:
            assert f0(t) >= Q * (t // L // Q) - B
        if t >= D and t % L == r.randrange(L):
            f = f0(t)
            for s in range(f):
                m = slots(cov[t], s, f)
                assert m <= -(-(f - s) // K)
                n += 1
                if can[t - D]:
                    assert m <= 1 + max(0, -(-(f - s - (K - k) * Q) // (K * Q)))
    return n


def capacity(C, X=2, lam=2432 / 4096):
    "default schedule, time in epochs; builders prove the shortest open tile first at C epochs of entries an epoch. Least reach of the last seven tiles"
    S = Schedule(4, 5)
    Q = S.P
    done = {}
    h = []
    t = 0.0
    end = 4 * Q + 8
    for b in range(1, end + 1):
        if b - S.node(b).a > 1:
            heapq.heappush(h, [b - S.node(b).a, b])
        t = b
        while h and t + h[0][0] / C <= b + 1:
            x = heapq.heappop(h)
            t += x[0] / C
            done[x[1]] = t
        if h:
            h[0][0] -= (b + 1 - t) * C
    c = C5(S, X, 7)
    reach = 1e9
    for U in range(1, end):
        for now in [U + lam] + sorted(x for x in done.values() if U + lam < x < U + 1 + lam):
            c.step(U, lambda b: b - S.node(b).a == 1 or done.get(b, 1e9) <= now + 1e-9)
            if c.F >= 2 * Q and len(c.T) > 7:
                reach = min(reach, c.F - c.T[-7][1])
    return reach


if __name__ == "__main__":
    r = random.Random(1)
    n = runs = 0
    for w, k in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (2, 3)):
        for X in (0, 1, 2, 3):
            for p in (0, 0.2, 1):
                for L, G, phi, lam, D in ((1, 1, 0, 0, 0), (2, 1, 1, 1, 1), (3, 2, 1, 2, 2)):
                    K = min(k + r.randrange(3), Schedule(w, k).P)
                    n += run(w, k, max(K, k), L, G, phi, lam, D, X, r.choice([1, 1, 2, 4]), p, r)
                    runs += 1
    print(runs, "chains: Lemma 2 holds after every block, and Theorem 2 for", n, "pairs of an anchor and a birth")
    for C in (34, 35, 35.1, 36, 48, 64):
        print(
            "capacity %.1f (%.0f calls per transaction): seven tiles reach at least %s epochs"
            % (C, 2.5 * C, min(capacity(C), 252))
        )
