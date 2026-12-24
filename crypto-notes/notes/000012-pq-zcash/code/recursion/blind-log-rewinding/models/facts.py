# Toy model of filed facts: double spends by deleted rule, lifts of a lone object.
import random
from log_rules import G


def facts(drop, runs=300, E=3):
    bad = 0
    use = 0
    for sd in range(runs):
        # the first block issues notes 0..3
        rnd = random.Random(sd)
        B = {"g": ("g", None, [], [0, 1, 2, 3], [])}
        tips = ["g"]
        nxt = 4
        objs = []
        fo = []
        viol = False

        def path(x):
            p = []
            while x:
                p.append(B[x])
                x = B[x][1]
            return p[::-1]

        clean = lambda pa, n, lo, hi: not any(s[0] == n and lo <= i // E < hi for i, b in enumerate(pa) for s in b[2])
        hist = lambda pa, e: pa[e * E - 1][0] if e else "g"
        for step in range(70):
            tip = rnd.choice(tips[-4:])
            p = path(tip)
            y = len(p) // E
            hs = {b[0] for b in p}
            an = rnd.choice(tips[-8:])
            pa = path(an)
            e = (len(pa) - 1) // E
            notes = [n for b in pa for n in b[3]]
            n = rnd.choice(notes)
            # true fact: n clean to e under that branch's hist
            if clean(pa, n, 0, e):
                fo.append((n, e, hist(pa, e), an))
            src = [f for b in (pa if drop != "this branch" else B.values()) for f in b[4] if f[0] == n and f[1] <= e]
            src = [f for f in src if drop in ("same history", "both", "this branch") or f[2] == hist(pa, f[1])]
            f = max(src, key=lambda f: f[1]) if src else None
            if clean(pa, n, f[1] if f else 0, e):
                objs.append((an, e, n, nxt))
                nxt += 1
                use += f is not None
            held = {(s[0], i // E) for i, b in enumerate(p) for s in b[2] if i // E >= y - 1}
            sp = []
            ou = []
            for o in rnd.sample(objs, min(3, len(objs))):
                if o[0] in hs and o[1] <= y <= o[1] + 1 and (o[2], o[1]) not in held and (o[2], o[1] + 1) not in held:
                    held.add((o[2], y))
                    sp.append((o[2], o[1]))
                    ou.append(o[3])
            fl = [f for f in rnd.sample(fo, min(3, len(fo))) if f[3] in hs or drop in ("true root", "both")]
            x = G(tip, step)
            B[x] = (x, tip, sp, ou, fl)
            tips.append(x)
            p = path(x)
            used = [s[0] for b in p for s in b[2]]
            viol |= len(used) != len(set(used))
        bad += viol
    return bad, runs, use


print(
    "deleted rule: (runs with a double spend, runs, facts used)",
    [(d, facts(d)) for d in (None, "same history", "true root", "both", "this branch")],
)
for W in (64, 512):
    per = W - 9  # a step takes 9 s
    for miss in (0.01, 0.05):
        f = 1 - (1 - miss) ** 8
        k = 307200 / per
        print(
            " lone clocked object mergeable one epoch W",
            W,
            "lifts",
            round(k),
            "KB",
            round(k * 0.032),
            "miss",
            miss,
            "step fails",
            round(f, 2),
            "survives",
            round((1 - f**3) ** k, 3),
        )
