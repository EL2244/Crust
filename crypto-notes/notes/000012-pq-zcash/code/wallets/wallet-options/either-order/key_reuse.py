# Host rule model: when do two released plans show one row key? N keys a batch, refill in the tail of a press
import random

cp = lambda f: {"st": list(f["st"]), "log": set(f["log"]), "c": f["c"]}


def run(M, acc, N=32, T=400, seeds=300, tail=0.8, drop=0.05):
    link = pay = miss = 0
    for s in range(seeds):
        r = random.Random(s)
        nb = [0]

        def batch(f):
            if "name_ctr" in M:
                f["c"] += 1
                b = f["c"]
            else:
                nb[0] += 1
                b = nb[0]
            f["st"] += [(b, i) for i in range(N)]

        new = lambda: {"st": [], "log": set(), "c": 0}
        f = new()
        batch(f)
        hosts = [f]
        old = []
        mined = set()
        shown = {}
        pend = []
        used = {}
        for t in range(T):
            mined |= {x for x, w in pend if w <= t}
            pend = [(x, w) for x, w in pend if w > t]
            u = r.random()
            if u < 0.05:
                old.append(cp(hosts[0]))
            if acc == "wipe" and u > 0.98:
                hosts[0] = new()
                hosts[0]["log"] = set(mined)
                batch(hosts[0])  # a press after the wipe refills
            if acc == "roll" and u > 0.98 and old:
                hosts[0] = cp(r.choice(old[-3:]))
            if acc == "clone" and u > 0.98:
                hosts = [hosts[0], cp(hosts[0])]
            if acc == "two" and t == 0:
                g = new()
                batch(g)
                hosts.append(g)
            h = r.choice(hosts)
            if "no_void" not in M:
                hit = {
                    used[x][0] for x in mined - h["log"] if used.get(x)
                }  # the mark names a batch that this file holds
                if "void_one" in M:
                    h["st"] = [y for y in h["st"] if y[0] not in hit]
                elif ("void_any" in M and mined - h["log"]) or hit & {y[0] for y in h["st"]}:
                    h["st"] = []
            h["log"] |= mined
            pay += 1
            k = None
            if h["st"]:
                k = h["st"][0] if "in_order" in M else r.choice(h["st"])
                crash = acc == "crash" and r.random() < 0.05
                if not ("mark_late" in M and crash):
                    h["st"].remove(k)
                if k in shown:
                    link += 1
                shown[k] = t
                used[t] = k
            else:
                miss += 1
            h["log"].add(t)
            if r.random() > drop:
                pend.append((t, t + r.choice((1, 1, 1, 2, 3))))
            if len(h["st"]) <= N // 2 and r.random() < tail:
                batch(h)
    return round(1000 * link / pay, 2), round(1000 * miss / pay, 2)


print("links, misses in 1,000 payments; accidents at 2% a payment; 5% dropped; 20% of tails cut")
for M in ["", "mark_late", "name_ctr", "in_order", "no_void", "void_one", "void_any"]:
    print(M or "none", {a: run(set(M.split("+")), a) for a in ("intact", "two", "crash", "wipe", "roll", "clone")})
