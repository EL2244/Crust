# Two-world name model: does the mempool tell the stocked route from the direct route on one script? (intact hosts; untimed; names only)
import itertools as I

MOV = ["tick", "press", "lose", "send", "bump", "memo", "load", "update", "fork"]


def play(route, script, M):
    c = I.count(1)
    tip = 0
    br = 0
    bd = 0
    out = []
    us = lambda: (br, tip // 2 * 2)
    ep = lambda a: a[1] // 4

    def plan():
        p = dict(
            D=next(c),
            tx=next(c),
            fee=0,
            bd=bd,
            V=(us(), ep(us())),
            obj=None,
            row=None,
            sent=False,
            route=route,
            ok=False,
        )
        if route == "stocked":
            p["obj"] = (p["V"][0], next(c))
        return p

    p = plan()

    def form():
        a = us()
        first = not p["sent"]
        if p["V"][0][0] != br or (first and p["V"][1] != ep(a) and not ("keep_e" in M and route == "stocked")):
            p["V"] = (a, ep(a))
            p["obj"] = None
        if (
            p["obj"] is None
            or p["obj"][0][0] != br
            or (first and p["obj"][0] != a and not ("no_lift" in M and route == "stocked"))
        ):
            p["obj"] = (a, next(c))
        if "reprove" in M and route == "direct" and not first:
            p["obj"] = (p["obj"][0], next(c))

    for m in script:
        if m == "tick":
            tip += 2
        elif m == "fork":
            br += 1
        elif m == "update":
            bd += 1
        elif m in ("press", "lose"):
            if route == "stocked" and p["bd"] != bd and not p["ok"]:
                p = plan()  # refused unpressed: planned anew
            if m == "press" and not p["ok"]:
                p["ok"] = True
                p["row"] = (p["D"], p["tx"], next(c) if "coins" in M and route == "direct" else 0)
        elif m == "memo":
            if p["sent"] and "same_D" not in M:
                p = plan()
            else:
                p["tx"] = next(c)
                p["ok"] = False
                p["row"] = None
                p["obj"] = (p["V"][0], next(c)) if route == "stocked" else None
                p["sent"] = False
        elif m == "load":
            if not ("keep_obj" in M and route == "stocked"):
                p["obj"] = None if p["obj"] is None else (p["obj"][0], next(c))
            if "coins" in M and route == "direct" and p["row"]:
                p["row"] = p["row"][:2] + (next(c),)
        elif m == "bump" and p["sent"]:
            p["fee"] += 1
            p["V"] = (us(), ep(us()))
            p["obj"] = (us(), next(c))
        elif m == "send" and p["ok"]:
            form()
            p["sent"] = True
            out.append((p["D"], p["tx"], p["row"], p["obj"][1], p["obj"][0], p["V"][1], p["fee"]))
    nm = {}
    r = lambda x: nm.setdefault(x, len(nm))
    return [(r(("D", a)), r(("t", b)), r(("r", w)), r(("o", o)), an, e, f) for a, b, w, o, an, e, f in out]


for M in ["", "no_lift", "keep_e", "reprove", "keep_obj", "coins", "same_D"]:
    n = d = 0
    for L in range(2, 8):
        for s in I.product(MOV, repeat=L):
            if s[-1] != "send" or "press" not in s:
                continue
            n += 1
            d += play("stocked", s, {M}) != play("direct", s, {M})
    print(M or "none", n, "scripts", d, "split", flush=True)
