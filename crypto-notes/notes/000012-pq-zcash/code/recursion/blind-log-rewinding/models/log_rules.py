# Toy model of a blind-log ledger: log rules, floods, clones, supply. Ideal proofs; SHA-256 as the oracle; R rounds a
# proof.
import hashlib, random, math, statistics as st

R = 8


def G(*x):
    return hashlib.sha256(repr(x).encode()).hexdigest()


class Tick:
    def __init__(s, cl, root, wpub=True, b=0):
        # cl: list of (round,pred(lk,idx)|None,count,h0,adm tuple of (lk,idx)); wpub: w is relayed in clear
        s.cl = cl
        s.wpub = wpub
        n = 0
        q = ("id", [(c[0], c[1], c[2], c[3], G(c[4]) if c[4] else 0) for c in cl], root)
        while True:
            g = G(q, n)
            if int(g[:4], 16) >> (16 - b) == 0 or b == 0:
                break
            n += 1
        s.lk = g[4:20]
        s.deps = {c[1][0] for c in cl if c[1]} | {a[0] for c in cl for a in c[4]}


class Chain:
    # one: a class has one successor
    def __init__(s, one, cap=150):
        s.L = {}
        s.cont = set()
        s.h = 0
        s.one = one
        s.cap = cap

    def copy(s):
        c = Chain(s.one, s.cap)
        c.L = dict(s.L)
        c.cont = set(s.cont)
        c.h = s.h
        return c

    def ok(s, t, haveW=True):
        if t.lk in s.L or any(d not in s.L for d in t.deps):
            return False
        if not (t.wpub or haveW):
            return False
        for c in t.cl:
            if s.h < c[3] or c[2] > 64:
                return False
            if s.one and c[1] and c[1] in s.cont:
                return False
        return True

    def block(s, ts, haveW=False):
        s.h += 1
        n = 0
        for t in ts:
            if n < s.cap and s.ok(t, haveW):
                s.L[t.lk] = s.h
                n += 1
                for c in t.cl:
                    if c[1]:
                        s.cont.add(c[1])
        return n


class Clock:  # one clock, one tick a second, R classes a tick
    def __init__(s, name, W=8):
        s.name = name
        s.prev = None
        s.done = []
        s.W = W
        s.t = 0
        s.pend = []

    def tick(s, ch, extra=()):
        cl = [(1, None, 24, ch.h, tuple(s.done[-s.W :]) + tuple(extra))]
        if s.prev:
            for i, c in enumerate(s.prev.cl):
                if c[0] < R:
                    cl.append((c[0] + 1, (s.prev.lk, i), c[2], c[3], ()))
        s.t += 1
        t = Tick(cl, (s.name, s.t))
        s.prev = t
        s.pend.append(t)
        for i, c in enumerate(cl):
            if c[0] == R:
                s.done.append((t.lk, i))
        return t

    def sync(s, ch):  # drop landed; if the head of pending can never land, restart the clock
        s.pend = [t for t in s.pend if t.lk not in ch.L]
        c = ch.copy()
        c.cap = 10**9
        c.block(s.pend)
        if any(t.lk not in c.L for t in s.pend):
            s.pend = [t for t in s.pend if t.lk in c.L]
            s.prev = None
            s.done = [d for d in s.done if d[0] in c.L]
            return True
        return False


def junk(ch, tag, wpub=True):
    ts = []
    p = None
    for r in range(1, R + 1):
        t = Tick([(r, p, 1, ch.h, ())], tag, wpub=(wpub or r != 3), b=4)
        ts.append(t)
        p = (t.lk, 0)
    return ts


def successor(al, one, nb=250, seed=1):
    rnd = random.Random(seed)
    ch = Chain(one)
    ln = Clock("H")
    started = 0
    att = 0
    last = None
    for b in range(nb):
        for _ in range(max(1, int(rnd.expovariate(1 / 75)))):
            ln.tick(ch)
            started += 1
        if rnd.random() < al and last is not None:
            cl = [(c[0] + 1, (last.lk, i), 1, c[3], ()) for i, c in enumerate(last.cl) if c[0] < R][:1]
            ch.block([Tick(cl, ("A", b), b=4)])
            att += 1
        else:
            ch.block(ln.pend)
        l = [t for t in ln.pend if t.lk in ch.L]
        if l:
            last = l[-1]
        if ln.sync(ch):
            last = None
    ch.cap = 10**9
    ch.block(ln.pend)
    good = sum(1 for d in ln.done if d[0] in ch.L)
    v = started - (R - 1) - good
    return round(v / started, 3), round(v / max(att, 1), 1)


# lists name a landed cohort of another clock, whose block is then orphaned
def reorg(wpub, depth, runs=60):
    dead = []
    for sd in range(runs):
        rnd = random.Random(sd)
        ch = Chain(False)
        ln = Clock("H")
        started = 0

        def run(extra):
            nonlocal started
            for _ in range(max(1, int(rnd.expovariate(1 / 75)))):
                ln.tick(ch, extra)
                started += 1

        run(())
        ch.block(ln.pend)
        ln.sync(ch)
        run(())
        base = ch.copy()
        allp = list(ln.pend)
        J = junk(ch, ("J", sd), wpub)
        ch.block(J + ln.pend, haveW=True)
        ln.sync(ch)
        for d in range(depth):
            n0 = len(ln.pend)
            run(((J[-1].lk, 0),))
            allp += ln.pend[n0:]
            if d < depth - 1:
                ch.block(ln.pend)
                ln.sync(ch)
        ch = base
        for d in range(depth + 1):
            ch.block([])  # rival branch without J wins
        ln.pend = allp
        ch.cap = 10**9
        ch.block(J + allp)
        dead.append(started - (R - 1) - sum(1 for d in ln.done if d[0] in ch.L))
    return round(st.mean(dead), 1)


def flood(f, lam, levels, W, n=64, T=3000, seed=2):
    rnd = random.Random(seed)
    import numpy as np

    g = np.random.default_rng(seed)
    wait = []
    fly = {}
    arr = 0
    done = []
    for t in range(T):
        for _ in range(g.poisson(lam)):
            wait.append([t, 0, None])
            arr += 1
        for o in fly.pop(t, []):
            o[1] += 1
            o[2] = t
            (done.append(t - o[0]) if o[1] == levels else wait.append(o))
        k = len(wait) if len(wait) + f <= n else g.hypergeometric(len(wait), f, n) if f else n
        for _ in range(k):
            i = rnd.randrange(len(wait))
            wait[i], wait[-1] = wait[-1], wait[i]
            o = wait.pop()
            if o[2] is not None and t - o[2] > W:
                o[1] = 0
                o[2] = None
            fly.setdefault(t + R + 1, []).append(o)
    return round(len(done) / arr, 2), (round(st.median(done)) if done else None)


P = 2**31 - 1


def rank(M):
    M = [r[:] for r in M]
    rk = 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        iv = pow(M[rk][c], -1, P)
        M[rk] = [x * iv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


# u mask entries, v views; replay: same tape, new coin; fresh: new tape; repeat: same tape and coin
def clone(mode, u, v, k1=4, k2=5, runs=40):
    K = k1 * k2
    refuse = 0
    whole = 0
    for sd in range(runs):
        rnd = random.Random(sd)
        sec = [rnd.randrange(P) for _ in range(K - u)]
        wrong = [rnd.randrange(P) for _ in sec]
        rows = []
        tapes = {}
        for i in range(v):
            tape = i if mode == "fresh" else 0
            mk = tapes.setdefault(tape, [rnd.randrange(P) for _ in range(u)])
            # the clock varies another post: a new coin
            cr = random.Random(G(sd, 0 if mode == "repeat" else i))
            a = [cr.randrange(P) for _ in range(k1)]
            b = [cr.randrange(P) for _ in range(k2)]
            co = [x * y % P for x in a for y in b]
            idx = [(j * (k2 + 1)) % K for j in range(u)] if u <= k1 else list(range(u))
            cm = [co[j] for j in idx]
            cs = [co[j] for j in range(K) if j not in idx]
            om = (sum(x * y for x, y in zip(cs, sec)) + sum(x * y for x, y in zip(cm, mk))) % P
            rows.append((tape, cm, cs, om))
        nt = len(tapes)
        A = [[0] * (u * t) + cm + [0] * (u * (nt - 1 - t)) for t, cm, cs, om in rows]
        rhs = [(om - sum(x * y for x, y in zip(cs, wrong))) % P for t, cm, cs, om in rows]
        refuse += rank([x + [y] for x, y in zip(A, rhs)]) > rank(A)
        whole += rank([x + cs for x, (t, cm, cs, om) in zip(A, rows)]) - rank(A) == K - u
    return refuse, whole


def list_binding(mode, Q=256, b=4, eps=1024, L=64, runs=1500):
    w = 0
    for sd in range(runs):
        q = 0
        win = False
        while q < Q and not win:
            q += 1
            g = G(sd, q)
            if int(g[0], 16) >> (4 - b):
                continue
            if mode == "rule":
                win = int(G("bad", g, 0)[:8], 16) % eps == 0
            elif mode == "pointer after the coin":
                win = any(int(G("bad", g, k)[:8], 16) % eps == 0 for k in range(L))
            else:
                # rows varied after the coin, no zeros owed
                while q < Q and not win:
                    q += 1
                    win = int(G("bad", g, "row", q)[:8], 16) % eps == 0
        w += win
    return round(w / runs, 3)


def supply(drop, runs=300, E=3):
    bad = 0
    for sd in range(runs):
        rnd = random.Random(sd)
        # a block: (hash,parent,spends[(note,e)],outs,ticks); the first block issues notes 0..3 of value 1
        B = {"g": ("g", None, [], [0, 1, 2, 3], [])}
        tips = ["g"]
        nxt = 4
        objs = []
        viol = False

        def path(x):
            p = []
            while x:
                p.append(B[x])
                x = B[x][1]
            return p[::-1]

        for step in range(60):
            tip = rnd.choice(tips[-4:])
            p = path(tip)
            h = len(p)
            y = h // E
            an = rnd.choice(tips)
            pa = path(an)
            e = (len(pa) - 1) // E
            notes = [n for b_ in pa for n in b_[3]]
            n = rnd.choice(notes + [-1])
            born = next((i // E for i, b_ in enumerate(pa) if n in b_[3]), None)
            true = born is not None and not any(s[0] == n and i // E < e for i, b_ in enumerate(pa) for s in b_[2])
            real = rnd.random() < 0.7  # real tick (coins from G) or made-up row
            if true or not real:
                objs.append((an, e, n, nxt, ("k", step), real))
                nxt += 1
            held = {(s[0], i // E) for i, b_ in enumerate(p) for s in b_[2] if i // E >= y - 1}
            hs = {b_[0] for b_ in p}
            sp = []
            ou = []
            tk = []
            for o in rnd.sample(objs, min(3, len(objs))):
                if drop != "closure" and not o[5]:
                    continue
                if drop != "anchor" and o[0] not in hs:
                    continue
                if drop != "age" and y > o[1] + 1:
                    continue
                if drop != "window" and ((o[2], o[1]) in held or (o[2], o[1] + 1) in held):
                    continue
                if y < o[1]:
                    continue
                held.add((o[2], y))
                sp.append((o[2], o[1]))
                ou.append(o[3])
                tk.append(o[4])
            x = G(tip, step)
            B[x] = (x, tip, sp, ou, tk)
            tips.append(x)
            p = path(x)
            made = [n for b_ in p for n in b_[3]]
            used = [s[0] for b_ in p for s in b_[2]]
            if len(set(made) - set(used)) > 4 or len(used) != len(set(used)) or len(made) != len(set(made)):
                viol = True
        bad += viol
    return bad, runs


# attacker pays a fee only; blocks list any valid paid tick, attacker's first
def fee_successor(one, nb=120):
    rnd = random.Random(5)
    ch = Chain(one)
    ln = Clock("H")
    started = 0
    for b in range(nb):
        for _ in range(max(2, int(rnd.expovariate(1 / 75)))):
            ln.tick(ch)
            started += 1
        p = ln.pend[0]
        c = p.cl[0]
        ch.block([p, Tick([(2, (p.lk, 0), 1, c[3], ())], ("A", b), b=4)] + ln.pend)
        ln.sync(ch)
    ch.cap = 10**9
    ch.block(ln.pend)
    return round(1 - sum(1 for d in ln.done if d[0] in ch.L) / (started - (R - 1)), 3)


def fetch(lk, pool):
    return lk in pool and all(fetch(d, pool) for d in pool[lk].deps)


def withheld(check, hide=True, runs=60):
    # The clock is asked to list a pending cohort of another clock. hide: one tick of that cohort is never published.
    # check: the clock first fetches every linked tick. Returns (mean cohorts lost, runs in which the cohort was
    # listed).
    dead = []
    listed = 0
    for sd in range(runs):
        rnd = random.Random(sd)
        ch = Chain(False, 10**9)
        ln = Clock("H")
        J = junk(ch, ("J", sd))
        n = 0
        pub = J[:2] + J[3:] if hide else J
        admit = not check or fetch(J[-1].lk, {t.lk: t for t in pub})
        listed += admit
        for b in range(2):
            for i in range(max(1, int(rnd.expovariate(1 / 75)))):
                ln.tick(ch, ((J[-1].lk, 0),) if (b == 1 and i == 0 and admit) else ())
                n += 1
            ch.block(pub + ln.pend)
        dead.append(n - (R - 1) - sum(1 for d in ln.done if d[0] in ch.L))
    return round(st.mean(dead), 1), listed


if __name__ == "__main__":
    print(
        "attacker pays a fee only, share of cohorts void: one successor",
        fee_successor(True),
        "free successors",
        fee_successor(False),
    )
    print(
        "withheld pending tick (cohorts dead, runs of 60 listing its cohort): links not fetched",
        withheld(False),
        "fetched",
        withheld(True),
        "| nothing withheld, fetched",
        withheld(True, False),
    )
    print("rival successors by miner share (share of cohorts void, cohorts void per attacker tick)")
    for al in (0, 0.1, 0.3, 0.5):
        print(" share", al, "one successor", successor(al, True), "free successors", successor(al, False))
    print("cohorts dead per reorganisation, by depth")
    for wpub in (True, False):
        print("  w in clear" if wpub else "  w withheld", [(d, reorg(wpub, d)) for d in (1, 3)])
    print("floods: junk posts/s -> (share finished in 3000 s, median s); 12/s, 3 levels")
    for W in (16, 64, 512):
        print(" W", W, [(f, flood(f, 12, 3, W)) for f in (0, 64, 250, 1000, 2000, 4000, 16000)])
    print("  24/s, one level", [(f, flood(f, 24, 1, 64, T=1500)) for f in (250, 1000, 4000, 16000)])
    print("  2.4/s, 10 levels", [(f, flood(f, 2.4, 10, 64)) for f in (0, 250, 1000, 2000, 4000)])
    print("  1/s W64", [(f, flood(f, 1, 3, 64)) for f in (1000, 4000, 16000)])
    print("service steps by age (103 epochs a year, 120 reads a step)")
    for yrs in (0, 0.25, 1, 10):
        rd = 2 * math.ceil(yrs * 103)
        lv = math.ceil(rd / 120)
        print(
            "  two notes, years",
            yrs,
            "reads",
            rd,
            "history steps",
            max(0, 2 * lv - 1),
            "levels",
            (math.ceil(math.log2(lv)) + 1 if lv else 0),
            "log B",
            32 * max(0, 2 * lv - 1),
        )
    print("clones (wrong guess refused, whole word read) of 40; word 4x5")
    for mode, u, v in (
        ("replay", 1, 1),
        ("replay", 1, 2),
        ("replay", 4, 4),
        ("replay", 4, 5),
        ("replay", 1, 19),
        ("replay", 1, 20),
        ("replay", 4, 20),
        ("fresh", 1, 25),
        ("repeat", 1, 25),
    ):
        print(" ", mode, "u", u, "views", v, clone(mode, u, v))
    print(
        "bad-challenge rate by list rule",
        [(m, list_binding(m)) for m in ("rule", "pointer after the coin", "list after the coin")],
        "expected rule",
        256 / 16 / 1024,
    )
    print("supply violations by deleted rule", [(d, supply(d)) for d in (None, "closure", "anchor", "age", "window")])
