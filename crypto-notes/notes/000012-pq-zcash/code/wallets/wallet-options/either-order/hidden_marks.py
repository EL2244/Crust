# Key reuse when a lying server hides all marks. 'plain' follows the host rules of Section 3.
# 'fresh' tests a remedy: the first refill after each restart replaces the whole stock. A tail is the chance to refill after an approval.
import random


def run(N, fresh, acc, T=400, seeds=300, tail=0.8, start=0.7):
    link = ref = miss = ac = 0
    for s in range(seeds):
        r = random.Random(s)
        nb = 0
        mk = lambda b: [(b, i) for i in range(N)]
        H = [{"st": mk(0), "new": True}]
        old = []
        shown = set()
        for t in range(T):
            u = r.random()
            if u < 0.05:
                old.append(list(H[0]["st"]))
            if u > 0.98 and acc == "roll" and old:
                H[0] = {"st": list(r.choice(old[-3:])), "new": False}
                ac += 1
            if u > 0.98 and acc == "clone":
                H = [H[0], {"st": list(H[0]["st"]), "new": False}]
                ac += 1
            h = r.choice(H)
            if r.random() < start:
                h["new"] = False
            if h["st"]:
                k = h["st"].pop(r.randrange(len(h["st"])))
                link += k in shown
                shown.add(k)
            else:
                miss += 1
            if r.random() < tail:
                if fresh and not h["new"]:
                    nb += 1
                    h["st"] = mk(nb)
                    h["new"] = True
                    ref += 1
                elif len(h["st"]) <= N // 2:
                    nb += 1
                    h["st"] += mk(nb)
                    ref += 1
    n = T * seeds
    return round(link / max(ac, 1), 2), round(ref / n, 2), round(100 * miss / n, 2)


print("N, variant: links an accident, refills a payment, % missed (70% of payments follow a start, 20% of tails cut)")
for N in (4, 8, 32):
    for f in (0, 1):
        print(N, "fresh" if f else "plain", {a: run(N, f, a) for a in ("roll", "clone")})
