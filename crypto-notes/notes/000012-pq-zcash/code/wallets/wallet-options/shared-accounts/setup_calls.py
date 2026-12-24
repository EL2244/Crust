#!/usr/bin/env python3
# The setup of Section 2 as device calls: a device writes its own entry into X to make R, compares W = (R, X) and keeps the join tag tau.
# Each variant changes one rule. Output: ((honest members, corrupt members, t, largest admitted t), histories tried, losses found).
import itertools as it


def run(mut, H, f, t, cap):
    n = len(H) + f
    pool = list(H) + ["x", "y", "z"][: max(2, f + 1)] + ["~junk"]
    XS = [(t, s) for s in it.product(pool, repeat=n)]

    def mk(m, X, p):
        s = X[1]
        R = (X[0], s[:p] + (m,) + s[p + 1 :])
        ok = list(R[1]) == sorted(set(R[1])) and 2 <= R[0] <= n and (R[0] <= cap or mut == "no_cap")
        return R, ok, (R if mut == "no_X" else (R, X))

    D = {m: [(X, p) + mk(m, X, p) for X in XS for p in range(n)] for m in H}
    byw = {}
    for m in H:
        for X, p, R, ok, w in D[m]:
            if ok:
                byw.setdefault(w, {}).setdefault(m, set()).add(X)
    sits = [
        (w, dict(zip(H, c)), set(h))
        for w, d in byw.items()
        if len(d) == len(H)
        for c in it.islice(it.product(*[sorted(d[m]) for m in H]), 40)
        for k in range(len(H) + 1)
        for h in it.combinations(H, k)
    ]
    bad = set()
    cnt = 0
    for seq in it.chain(
        [()], ([a] for a in sits), it.islice(it.product(sits, repeat=2), 0, None, max(1, len(sits) ** 2 // 3000))
    ):
        cnt += 1
        st = {m: set() for m in H}
        tau = {m: set() for m in H}
        for w, req, hear in seq:
            for m in H:
                st[m].add(req[m])
                if m in hear:
                    tau[m].add(w)
        paid = set()
        for m in H:
            for X, p, R, ok, w in D[m]:
                if not ok:
                    continue
                if w in tau[m] or mut == "show_free":
                    paid.add(R)  # Show
        for R in paid:
            if sum(e not in H for e in R[1]) >= R[0]:
                bad.add("theft")
            for m in H:  # m's store alone survives; any t honest seeds
                for Q in it.combinations(H, t):
                    sg = lambda q: any(
                        mk(q, R, p)[0] == R and mk(q, R, p)[1] and (mut != "sign_tau" or mk(q, R, p)[2] in tau[q])
                        for p in range(n)
                    )
                    if not (R in st[m] and all(map(sg, Q)) and R[0] <= cap):
                        bad.add("burn")
    return cnt, sorted(bad)


for m in ["none", "no_X", "show_free", "sign_tau", "no_cap"]:
    print(
        m,
        [(c,) + run(m, *c) for c in (("AB", 1, 2, 16), ("ABD", 0, 2, 16), ("ABD", 1, 2, 16), ("ABD", 0, 3, 2))],
        flush=True,
    )
