#!/usr/bin/env python3
# Posted approvals on the flat ledger, on witnesses. Real tagged hash, ideal signatures (a table; 'forge' plants a valid unsigned pair).
# Checks: honest flows pass; thefts are refused; with a planted forgery the one-pass reduction (no witness read) outputs it. Variants delete one clause.
# STUCK: an approved payment cannot be proved. THEFT: mined without t approvals and without a forgery. MISSED: mined on a planted forgery that the reduction fails to find.
import hashlib, os, random

h = lambda t, *a: hashlib.shake_256(repr((a, t)).encode()).digest(32)
x = lambda a, b: bytes(i ^ j for i, j in zip(a, b))
st = lambda k, n: hashlib.shake_256(b"st" + k).digest(n)
R = 3


class W:
    def __init__(s, mut):
        s.mut = mut
        s.valid = {}
        s.signed = set()
        s.log = set()
        s.leaves = set()
        s.forms = {}
        s.spent = set()
        s.br = 1

    def sig(s, vk, m, honest=True):
        g = s.valid.setdefault((vk, m), os.urandom(32))
        if honest:
            s.signed.add((vk, m))
        return g

    def ver(s, vk, m, g):
        return s.valid.get((vk, m)) == g

    def kd(s, vk):
        return h("kd", h("vk", vk), 0)

    def po(s, t, ks, hv):
        return h("kd", h("pad"), h("po", tuple(ks), hv, *(() if s.mut == "po_no_t" else (t,))))

    def cm(s, ow, a, j, v):
        return h("cm", ow, a, j, v)

    def ap(s, ka, m, kd, a):
        q = h("aq", ka, b"" if s.mut == "ap_no_m" else m, b"" if s.mut == "ap_no_kd" else kd)
        return s.cm(q, a, 1, 0) if s.mut == "ap_tag" else h("ap", q, a, 1, s.br)

    def note(s, kd, v):
        o = dict(kd=kd, bl=os.urandom(32), rcm=os.urandom(32), v=v, a=os.urandom(32), j=1)
        s.leaves.add(s.c(o))
        return o

    def c(s, o):
        return s.cm(h("ow", o["rcm"], h("ak", o["bl"], o["kd"])), o["a"], o["j"], o["v"])

    def pad(s, o, nu):
        return h("w", o["bl"], o["rcm"], s.c(o), nu)

    def plan(s, o, out):  # out: ('cm',ow,v) or ('ap',ka,m,kd)
        th = os.urandom(32)
        a = h("B", th, s.c(o))
        c1 = s.cm(out[1], a, 1, out[2]) if out[0] == "cm" else s.ap(out[1], out[2], out[3], a)
        return dict(o=o, th=th, a=a, c1=c1, out=out, m=h("tx", a, c1))

    def esc(s, w):
        return w["sg"] + bytes([w["p1"]]) + b"".join(bytes([p]) + ka + a for p, ka, a in w["seats"])

    def form(s, p, vk, sg, pol=None, p1=0, seats=(), cheat=None):
        seats = list(seats) + [(255, bytes(32), bytes(32))] * (0 if cheat == "few" else R - len(seats))
        k = os.urandom(32)
        nu = os.urandom(32)
        w = dict(p, vk=vk, sg=sg, pol=pol, p1=p1, seats=seats, k=k)
        e = s.esc(w)
        f = dict(
            a=p["a"],
            c1=p["c1"],
            m=p["m"],
            nf=h("nf", s.c(p["o"])),
            nu=nu,
            ct=x(e, st(k, len(e))),
            wr=x(k, s.pad(p["o"], nu)),
            w3=x(k, h("w3", p["out"][1], nu)) if p["out"][0] == "ap" else os.urandom(32),
        )
        if cheat == "w3":
            f["w3"] = os.urandom(32)
        if cheat == "ptr":
            f["ct"] = f["ct"][:33] + os.urandom(len(e) - 33)
        return f, w

    def rel(s, f, w):
        o = w["o"]
        k1 = s.kd(w["vk"])
        M = s.mut
        if (
            len(w["seats"]) != R
            or s.c(o) not in s.leaves
            or f["nf"] != h("nf", s.c(o))
            or f["a"] != h("B", w["th"], s.c(o))
            or f["m"] != h("tx", f["a"], f["c1"])
        ):
            return 0
        if not s.ver(w["vk"], f["m"], w["sg"]):
            return 0
        e = s.esc(w)
        n = 33 if M == "no_ptr" else len(e)
        if f["ct"][:n] != x(e, st(w["k"], len(e)))[:n] or f["wr"] != x(w["k"], s.pad(o, f["nu"])):
            return 0
        u = w["out"]
        if u[0] == "cm":
            if f["c1"] != s.cm(u[1], f["a"], 1, u[2]):
                return 0
        else:
            if f["c1"] != s.ap(u[1], u[2], u[3] if M == "ap_free_kd" else k1, f["a"]):
                return 0
            if M != "no_w3" and f["w3"] != x(w["k"], h("w3", u[1], f["nu"])):
                return 0
        if w["pol"] is None:
            return o["kd"] == k1
        t, ks, hv = w["pol"]
        if o["kd"] != s.po(t, ks, hv) or not 1 <= t <= R + 1 or w["p1"] >= len(ks) or ks[w["p1"]] != k1:
            return 0
        last = -1
        for p, ka, a in w["seats"][: t - 1]:
            if p >= len(ks) or (p <= last and M != "no_rise") or (p == w["p1"] and M != "no_neq"):
                return 0
            if s.ap(ka, f["m"], ks[p], a) not in s.leaves:
                return 0
            last = p
        return 1

    def mine(s, f, w):
        if f["nf"] in s.spent or not s.rel(f, w):
            return 0
        s.spent.add(f["nf"])
        s.leaves.add(f["c1"])
        s.forms[f["a"]] = f
        return 1

    # device of key vk: signs p['m']; an ap output only beside the group's plan g, which it shows and logs; fillers: any ow
    def dev(s, vk, p, g=None):
        if p["out"][0] == "ap":
            if s.mut != "dev_blind" and (g is None or g["m"] != p["out"][2] or p["out"][3] != s.kd(vk)):
                return None
            if g:
                s.log.add((vk, g["m"]))
        s.log.add((vk, p["m"]))
        return s.sig(vk, p["m"])

    def reduce(s, f, o, vks):  # clear data only
        k = x(f["wr"], s.pad(o, f["nu"]))
        e = x(f["ct"], st(k, len(f["ct"])))
        c = [(f["m"], e[:32])]
        for i in range(R):
            b = e[33 + 65 * i : 98 + 65 * i]
            g = s.forms.get(b[33:])
            if g:
                k2 = x(g["w3"], h("w3", b[1:33], g["nu"]))
                c.append((g["m"], x(g["ct"][:32], st(k2, len(g["ct"]))[:32])))
        return any(s.ver(v, m, g) and (v, m) not in s.signed for m, g in c for v in vks)


def play(mut, n, t, att):
    s = W(mut)
    vk = [os.urandom(8) for _ in range(n)]
    ks = [s.kd(v) for v in vk]
    vr = os.urandom(32)
    hv, hk = h("hv", vr), h("hk", vr)
    pol = (t, ks, hv)
    o = s.note(s.po(*pol), 9)
    g = s.plan(o, ("cm", os.urandom(32), 9))
    bad = list(range(t - 1)) if att else []

    def carrier(i, m, how, kd=None, cheat=None, gp=None):
        ka = h("G", hk, m, i) if how == "dev" and mut != "ka_free" else os.urandom(32)
        p = s.plan(s.note(ks[i], 1), ("ap", ka, m, kd or ks[i]))
        sg = s.dev(vk[i], p, gp) if how == "dev" else s.sig(vk[i], p["m"], how == "own")
        return (ka, p["a"]) if sg and s.mine(*s.form(p, vk[i], sg, cheat=cheat)) else None

    if not att:
        Q = sorted(random.sample(range(n), t))
        p1 = random.choice(Q)
        se = []
        for i in Q:
            if i != p1:  # the host derives ka, and finds the carrier among the names of mined versions
                carrier(i, g["m"], "dev", gp=g)
                ka = h("G", hk, g["m"], i)
                se += [(i, ka, a) for a in s.forms if s.ap(ka, g["m"], ks[i], a) in s.leaves] or [(i, ka, bytes(32))]
        return "ok" if s.mine(*s.form(g, vk[p1], s.dev(vk[p1], g), pol, p1, se)) else "STUCK"
    v = t - 1
    se = [(i,) + carrier(i, g["m"], "own") for i in bad[1:]]
    ch = None
    pl = pol
    p1 = 0
    if att == "short":
        pass
    elif att == "few":
        ch = "few"
    elif att == "far":
        p1 = n
    elif att == "lowt":
        pl = (t - 1, ks, hv)
    elif att == "self":
        se = [(0,) + carrier(0, g["m"], "own")] + se
    elif att == "twice":
        se = se + se[-1:]
    elif att == "pose":
        r = carrier(0, g["m"], "own", kd=ks[v])
        se += [(v,) + r] if r else []
    elif att == "pose2":
        se += [(v,) + carrier(0, g["m"], "own")]
    elif att == "other":
        g2 = s.plan(s.note(o["kd"], 1), ("cm", os.urandom(32), 1))
        se += [(v,) + carrier(v, g2["m"], "dev", gp=g2)]
    elif att == "filler":
        ka = os.urandom(32)
        p = s.plan(s.note(ks[0], 1), ("cm", h("aq", ka, g["m"], ks[v]), 0))
        s.mine(*s.form(p, vk[0], s.sig(vk[0], p["m"])))
        se += [(v, ka, p["a"])]
    elif att == "blind":
        r = carrier(v, g["m"], "dev")
        se += [(v,) + r] if r else []
    elif att.startswith("forge"):
        r = carrier(v, g["m"], "forge", cheat="w3" if att == "forge_w3" else None)
        se += [(v,) + r] if r else []
        ch = "ptr" if att == "forge_ptr" else None
    f, w = s.form(g, vk[0], s.sig(vk[0], g["m"]), pl, p1, se, ch)
    if not s.mine(f, w):
        return "refused"
    if len(bad) + sum((vk[i], g["m"]) in s.log for i in range(t - 1, n)) >= t:
        return "approved"
    return "caught" if s.reduce(f, o, vk[t - 1 :]) else "MISSED" if att.startswith("forge") else "THEFT"


A = [
    "short",
    "few",
    "far",
    "lowt",
    "self",
    "twice",
    "pose",
    "pose2",
    "other",
    "filler",
    "blind",
    "forge",
    "forge_w3",
    "forge_ptr",
]
for mut in [
    "none",
    "po_no_t",
    "no_neq",
    "no_rise",
    "ap_free_kd",
    "ap_no_kd",
    "ap_no_m",
    "ap_tag",
    "dev_blind",
    "no_w3",
    "no_ptr",
    "ka_free",
]:
    hon = {play(mut, n, t, None) for n, t in ((3, 2), (5, 3), (6, 4)) for _ in range(50)}
    r = {a: sorted({play(mut, n, t, a) for n, t in ((3, 2), (5, 3), (6, 4)) for _ in range(10)}) for a in A}
    print(mut, hon, {a: b for a, b in r.items() if mut == "none" or "THEFT" in b or "MISSED" in b})
