# Toy traffic model: a tick a second, 8 rounds, a step takes 9 s; payments (clocked or one-message) and facts are merged
# as list entries;
# blocks exp(75 s), same block times in all rows. lam payments a second, m mergers, own = mergers make their own ticks,
# phi facts a payment,
# solo = payments take one message. logB: log bytes a payment with w kept and with w sealed.
# A merger with its own ticks builds a tree every P seconds, and is assumed to prove and grind all of it in one second.
import random, math, numpy as np


def sim(lam, m, own, miss, W, n=64, T=4000, cap=3000, P=15, tops=8, seed=1, jit=0, phi=0, solo=0, RR=8):
    brnd = random.Random(77)
    fin = 0
    lam = lam * (1 + phi)
    rnd = random.Random(seed)
    g = np.random.default_rng(seed)
    q = []
    fly = {}
    born = {}
    rel = {}
    mined = {}
    used = 0
    aged = 0
    ownB = 0
    ownS = 0
    pid = 0
    pool = [[] for _ in range(m)]
    infl = [[] for _ in range(m)]  # object: [set, finish time]
    late = {}
    nextb = brnd.expovariate(1 / 75)
    ownlog = [[0, 0] for _ in range(m)]

    def post(j):
        q.append(j)

    for t in range(T):
        for _ in range(g.poisson(lam)):
            born[pid] = t
            if solo and rnd.random() < 1 / (1 + phi):
                rel[pid] = t + 1
                for a in range(m):
                    late.setdefault(t + 1 + (rnd.randrange(jit + 1) if jit else 0), []).append((a, [{pid}, t + 1]))
            else:
                post(("w", pid))
            pid += 1
        for ok, j in fly.pop(t, []):
            if j[0] == "w":
                if not ok:
                    post(j)
                    continue
                rel[j[1]] = t
                for a in range(m):
                    late.setdefault(t + (rnd.randrange(jit + 1) if jit else 0), []).append((a, [{j[1]}, t]))
            else:
                a, kids = j[1], j[2]
                if kids not in infl[a]:
                    continue
                infl[a].remove(kids)
                if ok:
                    pool[a].append([set().union(*[k[0] for k in kids]) - j[3], t])
                else:
                    pool[a] += kids
        for a, o in late.pop(t, []):
            pool[a].append(o)
        for a in range(m):
            pool[a] = [o for o in pool[a] if not all(x in mined for x in o[0])]
            if own:
                if t % P == 0 and (len(pool[a]) > 1 or any(x in mined for o in pool[a] for x in o[0])):
                    new = [o for o in pool[a] if len(o[0]) == 1]
                    old = [o for o in pool[a] if len(o[0]) > 1 and not any(x in mined for x in o[0])]
                    # part mined: rebuild from kept inputs, own log dropped
                    if len(new) + len(old) < len(pool[a]):
                        new += [
                            [{x}, rel[x]]
                            for o in pool[a]
                            if len(o[0]) > 1 and o not in old
                            for x in o[0]
                            if x not in mined
                        ]
                        ownlog[a] = [0, 0]
                    k = len(new)
                    lv = 0
                    c = k
                    while c > 1:
                        lv += math.ceil((c // 2) / 64)
                        c = (c + 1) // 2
                    lv += len(old) if k else 0
                    s = max(0, k + len(old) - 1)
                    ownlog[a][0] += lv
                    ownlog[a][1] += s
                    if k + len(old):
                        pool[a] = [[set().union(*[o[0] for o in new + old]), t + 1]]
            else:
                live = [o for o in pool[a] if t - o[1] <= W]
                dead = [o for o in pool[a] if t - o[1] > W]
                for o in dead:
                    if len(o) == 2:
                        o.append(1)
                        aged += len(o[0]) / m
                live.sort(key=lambda o: len(o[0]))
                keep = []
                i = 0
                while i < len(live):
                    o = live[i]
                    nx = live[i + 1] if i + 1 < len(live) else None
                    fit = nx and len(o[0]) + len(nx[0]) <= cap
                    if fit and (len(nx[0]) <= 2 * len(o[0]) or t - o[1] >= min(RR + 1, W - 8)):
                        kids = [o, nx]
                        i += 2
                    elif any(x in mined for x in o[0]):
                        kids = [o]
                        i += 1
                    elif t - o[1] >= W - 2 * RR - 2:
                        kids = [o]
                        i += 1
                    else:
                        keep.append(o)
                        i += 1
                        continue
                    infl[a].append(kids)
                    post(("m", a, kids, {x for k in kids for x in k[0] if x in mined}))
                pool[a] = keep + dead
        qi = 0
        u0 = used
        L0 = len(q)
        while qi < L0 and used - u0 < n:
            j = q[qi]
            qi += 1
            if j[0] == "m":
                if j[2] not in infl[j[1]]:
                    continue
                if any(t - k[1] > W for k in j[2]):
                    infl[j[1]].remove(j[2])
                    pool[j[1]] += j[2]
                    continue
            used += 1
            f = next((r for r in range(2, RR + 1) if rnd.random() < miss), None)
            fin += f is None
            fly.setdefault(t + (RR + 1 if f is None else f), []).append((f is None, j))
        del q[:qi]
        if t >= nextb:
            nextb += brnd.expovariate(1 / 75)
            a = rnd.randrange(m)
            c = [o for o in pool[a] if o[1] <= t] + [k for ks in infl[a] for k in ks]
            c = [o for o in c if not any(x in mined for x in o[0])]
            c.sort(key=lambda o: -len(o[0]))
            k = 0
            tot = 0
            for o in c:
                if k < tops and tot + len(o[0]) <= cap:
                    k += 1
                    tot += len(o[0])
                    for x in o[0]:
                        mined[x] = t
            if own:
                ownB += ownlog[a][0]
                ownS += ownlog[a][1]
                ownlog = [
                    [0, 0] if all(x in mined for o in pool[b] if len(o[0]) > 1 for x in o[0]) else ownlog[b]
                    for b in range(m)
                ]
            for b in range(m):
                for ks in list(infl[b]):
                    if any(all(x in mined for x in k[0]) for k in ks):
                        infl[b].remove(ks)
                        pool[b] += ks
    M = max(1, len(mined)) / (1 + phi)
    A = pid / (1 + phi) if len(mined) > 0.9 * pid else M
    tb = 76 * T / A + 544 * ownB / M
    lat = sorted(mined[x] - born[x] for x in mined) or [0]
    l = fin / A + ownS / M
    return dict(
        mined=round(len(mined) / pid, 2),
        steps=round(l, 2),
        tickB=round(tb, 1),
        logB=(round(tb + 32 * l + 56 * phi), round(tb + 56 * phi)),
        use=round(used / T / n, 2),
        mine=(lat[len(lat) // 2], lat[int(0.95 * len(lat))]),
        aged=round(aged / pid, 3),
        queue=len(q),
    )


def run(c):
    return c, sim(*c[:5], **c[5])


if __name__ == "__main__":
    B = 10**6
    C = []

    def add(lam, m, own, miss, **k):
        C.append((lam, m, own, miss, 64, dict(cap=B, jit=5 if m > 1 else 0, **k)))

    for lam, T in ((1, 9000), (12, 3000)):
        for solo in (0, 1):
            for phi in (0, 1):
                for m, own, tops in ((1, 0, 1), (1, 0, 8), (3, 0, 1), (3, 1, 1)):
                    if not (lam == 12 and phi and (m == 3 or solo)) and not (lam == 12 and solo):
                        add(lam, m, own, 0.01, T=T, tops=tops, phi=phi, solo=solo)
    add(12, 1, 0, 0.05, T=3000, tops=1)
    add(12, 3, 0, 0.05, T=3000, tops=1)
    add(12, 1, 0, 0.05, T=3000, tops=1, phi=1)
    for m, own, tops, miss, phi, solo, n in (
        (1, 0, 1, 0.01, 0, 1, 64), (1, 0, 8, 0.01, 0, 1, 64), (3, 0, 1, 0.01, 0, 1, 64), (3, 0, 1, 0.05, 0, 1, 64),
        (3, 1, 1, 0.01, 0, 1, 64), (1, 0, 1, 0.01, 1, 1, 64), (1, 0, 1, 0.05, 1, 1, 64), (3, 1, 1, 0.01, 1, 1, 64),
        (3, 1, 1, 0.01, 1, 0, 64), (3, 0, 1, 0.01, 1, 1, 128), (3, 0, 1, 0.01, 1, 0, 128), (3, 0, 1, 0.05, 1, 0, 256),
    ):
        add(12, m, own, miss, T=2400, tops=tops, phi=phi, solo=solo, n=n)
    add(12, 3, 0, 0.01, T=700, tops=1, phi=1, solo=1)
    add(100, 1, 0, 0.01, T=700, tops=1, solo=1, n=256)
    add(12, 1, 1, 0, T=3000, tops=10**6, solo=1, P=10**6)
    add(1, 1, 1, 0, T=9000, tops=10**6, solo=1, P=10**6)
    for c in C:
        print(*run(c), flush=True)
