"""Plays on Tables B and C of proofs/seed-engine-dealt.md. Each gives True if the move worked."""
from functools import reduce

from _dealt_inputs_batch import pairs
from _dealt_inputs_lead import Scene
from _dealt_inputs_plays import ITEM, SET, key, scene, signs, wrong
from _dealt_inputs_rounds import challenge, public
from _dealt_inputs_values import P, at, fits, weight
from _inputs_kit import H, xor

TWO, NOTE, MIX, TAGS = dict(ITEM, n=2), dict(ITEM, mode="note"), dict(ITEM, n=0, square=0), dict(ITEM, tags=1)


def val(s, name): return s.value({j: s.all[j].wire(s.b[j], name) for j in s.b if j not in s.C})
def passed(s, out): return all(j in out for j in s.good)
def shift(m, name, by): return dict(m, slices=dict(m["slices"], **{name: (m["slices"].get(name, 0) - by) % P}))
def reader(s, name): return next(v for v in s.good if any(x[0] == name and s.pl.reads(v, x) for x in s.pl.sources()))
def remac(s, j, i, g, pts, v): return s.all[j].mac(s.b[j], j, v, *s.all[j].label("list", i, g), pts)


def carried(n, **k):
    """A first batch makes an item, which the second one carries."""
    s = scene(n, **dict(dict(C=(3,)), **k))
    out = s.batch(s.kid, s.name, ITEM)
    s.first, s.car = s.rid, [(s.rid[0], (0, "x"), out[0])]
    s.x = s.value(s.item(s.rid[0], (0, "x")))
    return s


def hidden(s, *names): return s.net.reads(*[val(s, x) for x in names]) > 0
def sources(s): return hidden(s, *[x for x, q, p, _ in s.pl.sources() if p not in s.C and q == "q" and x[:2] not in ("by", "im", "mu")])


def again(how, prog=ITEM, **k):
    """Two batches and an opening on each."""
    def play(n):
        s = scene(n, **dict(dict(C=(3,)), **k))
        s.batch(s.kid, s.name, prog)
        s.sign(0, "m")
        if how == "new salts":
            for p in s.P:
                p.salt(kid=s.kid, setup=s.name)
        return signs(s, prog, salts=s.req["salts"] if how else None)
    return play


def both(prog, goal="s2", **k):
    def play(n):
        s = scene(n, **dict(dict(C=(3,)), **k))
        s.batch(s.kid, s.name, prog)
        s.sign(0, "m"), s.sign(1, "m")
        return n.reads(s.secret[goal]) > 0
    return play


def made(n):
    s = Scene(n, C=(3,))
    return n.reads(s.lasting(s.keygen(s.supply()))) > 0


def two_rings(n):
    s = Scene(n, C=(3,))
    s.keygen(s.supply(), until=3)
    return sources(s)


def carry(how):
    def play(n):
        s = carried(n, **{"address": dict(C=(1,)), "halves": dict(N=5, C=(4,))}.get(how, {}))
        rid, _, g = s.car[0]
        if how == "spent":
            s.sign(0, "another")
        if how == "halves":
            return any([signs(s, MIX, preps=w, carried=s.car) for w in ([0, 1, 4], [2, 3, 4])])
        car = {"address": [(rid, (0, "own"), g)], "unknown": [(b"none", (0, "x"), g)], "twice": s.car * 2, "digest": [(rid, (0, "x"), b"other")]}.get(how, s.car)
        if how == "locked":
            s.batch(s.kid, s.name, MIX, carried=car, until=2)
        s.batch(s.kid, s.name, MIX, carried=car, until=0)
        if how == "old in the lock":
            s.sign(0, "another", rid=s.first)
        s.rounds(s.held)
        if how == "old first":
            s.sign(0, "another", rid=s.first)
        s.sign(0, "m"), s.sign(1, "m")
        if how == "old":
            s.sign(0, "another", rid=s.first)
        return key(s)
    return play


def side_by_side(n):
    """Two open batches name one carried item. The first passes and opens it, and then the second."""
    s, held = carried(n), []
    for _ in range(2):
        s.batch(s.kid, s.name, MIX, carried=s.car, until=0)
        held.append(s.held)
    for h in held:
        if s.rounds(h):
            s.sign(MIX["n"], "m")
    return key(s)


def cancel(s, m, j, name, g):
    """A false point of 'name' at j, and a second one that cancels it under the coins of g."""
    xs = [x for x in s.pl.sources() if x[1] == "q" and x[0][:2] != "by"]
    co = dict(zip([x[0] for x in xs], pairs(len(xs), "form", g, "q")))
    other = next(x[0] for x in xs if x[0][:2] in ("lm", "mm") and s.pl.reads(j, x))
    return shift(shift(m, name, 1), other, -co[name] * pow(co[other], -1, P))


def steal(how, name="w.0", then=False, prog=MIX):
    """One false point among four parties. The last lists then give the carried wire. With 'then', a third batch carries the item again, and it opens."""
    def play(n):
        s, seen = carried(n), {}
        def fixed(got):
            early = {k.replace("early", "fresh"): x for m in got.values() for k, x in m["pub"].items() if k[:5] == "early"}
            return {k: early.get(k, bytes(32)) if k[:5] == "fresh" else 0 for k in public(s.pl, 2) if how != "no notes" or k[:5] != "fresh"}
        def mend(r, v, m, got):
            j = reader(s, name)
            if r == 1 and v == j and how != "late":
                seen["two"], g1 = fixed(got), H("chain", 1, s.rid[v], m["pub"])
                m = cancel(s, m, j, name, g1 if how == "one" else H("chain", 2, g1, seen["two"])) if how in ("ahead", "no notes", "one") else shift(m, name, 1)
            if r == 1 and v == j:
                seen["first"] = m
            if r == 2 and how in ("ahead", "no notes"):
                m = dict(m, pub=seen["two"])
            if r == 3 and v == j and how == "late" and s.all[j].batch:
                new = cancel(s, seen["first"], j, name, s.b[j]["g"][2])
                s.all[j].more_slices(rid=s.rid[j], slices=new["slices"], seed=None)
            if r == 4 and how == "empty":
                mac = xor(xor(m["mac"], got[3]["mac"][v]), remac(s, 3, 1, s.b[v]["g"][3], [], v)) if v != 3 else m["mac"]
                m = dict(m, pub=dict(m["pub"], y={**m["pub"]["y"], 3: []}), mac=mac)
            if r == 4 and how in ("mended", "short", "each"):
                y, rest = m["pub"]["y"], [i for i in m["pub"]["y"] if i != j]
                true = [at(j + 1, {i: y[i][0] for i in rest[:2]}) % P]
                y = {i: x for i, x in y.items() if i != j} if how == "short" else {i: [(x[0] + y[j][0] - true[0]) % P] if i != j else x for i, x in y.items()} if how == "each" and v == j else {**y, j: true}
                mac = xor(m["mac"], got[j]["mac"][v]) if how == "short" and v != j else m["mac"]
                m = dict(m, pub=dict(m["pub"], y=y), mac=mac)
            return m
        s.batch(s.kid, s.name, prog, carried=s.car, mend=mend)
        if then:
            return signs(s, MIX, carried=s.car)
        return n.reads(s.x) > 0 or prog is not MIX and hidden(s, "w.0", "a")
    return play


def replay(n):
    """The last lists leave. Then round r0 gets a second reply, on which levels, echo and last lists run again."""
    s, seen = carried(n), {}
    s.batch(s.kid, s.name, MIX, carried=s.car, until=0)
    pl = s.pl
    s.rounds(s.held, mend=lambda r, v, m, got: seen.setdefault((r, v), m), until=pl.last + 1)
    got = {v: s.send(pl.r0, v, dict(m, pub=dict(m["pub"], g=(m["pub"]["g"] + 1) % P))) for (r, v), m in seen.items() if r == pl.r0}
    for r in range(pl.r0 + 1, pl.last + 2):
        if not all(got.values()):
            break
        got = {v: s.send(r, v, s.reply(pl, r, v, got)) for v in got}
    return n.reads(s.x) > 0


def owner_lies(prog, name, owner, goal, **k):
    """A corrupt owner gives one receiver a point off its polynomial, and echoes it."""
    def play(n):
        s = Scene(n, C=(owner,), **k)
        def mend(r, v, m, got):
            if r == 1 and v == reader(s, name):
                m = shift(m, name, 1)
                s.b[owner]["said"][v][name] = m["slices"][name]
            return m
        if prog:
            s.ready()
            s.batch(s.kid, s.name, prog, mend=mend)
            return hidden(s, goal)
        kid = s.keygen(s.supply(), mend=mend)
        return kid and not fits({j: s.P[j].keys[kid]["points"][goal].n for j in s.good}, 1)
    return play


def moved(n):
    """The numbers of honest owner 0 move by a polynomial that fits. One honest party reads false slices."""
    s = scene(n, forms=False, N=5, f=2, C=(2, 3))
    def mend(r, v, m, got):
        for u in s.pl.units[0] if r == 1 and v in (1, 2, 3) else ():
            m = shift(m, u, weight(v + 1, 0, (0, 1, 5)))
        return dict(m, pub=dict(m["pub"], **{"d.0": (m["pub"]["d.0"] + 1) % P})) if r == 5 else m
    out = s.batch(s.kid, s.name, ITEM, mend=mend)
    return passed(s, out) and val(s, "b.0.0").n != s.P[0].known(s.b[0], "b.0.0").n


def seeds(maker_lies):
    def play(n):
        s = scene(n, N=5, C=(0,) if maker_lies else (4,))
        def mend(r, v, m, got):
            if r == 1 and v == 2 and maker_lies:
                s.b[0]["said"][2]["seed"] = xor(m["seed"], bytes([1] * 32))
                true = s.P[0].words
                s.P[0].words = lambda b, j, w, took: (lambda x: (x[0], x[1] and xor(x[1], bytes([1] * 32))) if w == 2 else x)(true(b, j, w, took))
            return dict(m, seed=xor(m["seed"], bytes([1] * 32))) if r == 1 and v == 2 else m
        s.batch(s.kid, s.name, dict(SET, square=0), mend=mend)
        sent = {j: m["points"] for j, m in s.log.get(s.pl.last + 2, {}).items() if j in s.good and "points" in m}
        return len(sent) == len(s.good) and not all(fits({j: x[k] for j, x in sent.items()}, 1) for k in range(3))
    return play


def split(at_, reflect=False, use=False):
    """Party 0 gets another reply than the others, in round 2 or at the last level. After a split in round 2 the MACs of the list stop all honest parties in round 4.
    With 'use' the goal leaves out x0, y0 and the masks of levels, which nothing reads after this stop."""
    def play(n):
        s = carried(n)
        def mend(r, v, m, got):
            name = "mix.0" if at_ == 2 else "lv.1"
            if r == (2 if at_ == 2 else s.pl.last) and v == 0:
                m = dict(m, pub=dict(m["pub"], **{name: (m["pub"][name] + 1) % P}))
            if r == (3 if at_ == 2 else s.pl.last + 1) and v in s.good and v in got:
                use = s.all[3].label("echo", 1 + (at_ != 2), s.b[v]["g"][-1])
                mine = s.all[3].mac(s.b[3], 3, v, *use, s.all[3].words(s.b[3], 3, v, s.b[3]["said"].get(v, {})) if at_ == 2 else ())
                m = dict(m, mac=xor(xor(m["mac"], got[3]["mac"][v]), mine))
                if reflect:
                    m["mac"] = mine
                    for j in s.good:
                        m["mac"] = xor(m["mac"], got[v]["mac"][j]) if j != v else m["mac"]
            return m
        s.batch(s.kid, s.name, MIX, carried=s.car, mend=mend)
        return n.reads(s.x) > 0 or at_ == 2 and (hidden(s, "car.0", "w.0", "mm.0", "u.0", "u.1") if use else sources(s))
    return play


def notes(N, keygen):
    """Cheater 3 shows another fresh note in round 2: to party 0 in key generation, or to each honest party in a batch. All honest parties stop at the MACs of the list in round 4.
    The second ring has no row and no mask of the check, so two coins give a sum on pieces alone. In a ring with rows each further coin removes one such mask."""
    def play(n):
        s = Scene(n, N=N, C=(3,)) if keygen else carried(n, N=N)
        def mend(r, v, m, got):
            if r == 2 and v in s.good and (v == 0 or not keygen):
                m = dict(m, pub=dict(m["pub"], **{"fresh.3": bytes([v]) * 32}))
            if r == 3 and v in s.good and v in got:
                mine = s.all[3].mac(s.b[3], 3, v, *s.all[3].label("echo", 1, s.b[v]["g"][-1]), s.all[3].words(s.b[3], 3, v, s.b[3]["said"].get(v, {})))
                m = dict(m, mac=xor(xor(m["mac"], got[3]["mac"][v]), mine))
            return m
        if keygen:
            s.keygen(s.supply(), mend=mend)
            return n.reads(*[n.value(s.b[j]["own"], "piece") for j in s.good]) > 0
        s.batch(s.kid, s.name, MIX, carried=s.car, mend=mend)
        return n.reads(s.x) > 0
    return play


def squares(n):
    """No levels, and no cheater deals a factor. The top coefficient of the bare list gives (B0 - b0)(B1 - b1) for the points B0, B1 of cheater 3, and the opening gives b0 + b1 = psi + c s2.
    So each opening keeps about half of the values of s2, by a test of squares. The move works if the true value alone is left within 30 batches."""
    s, left = scene(n, forms=False, C=(3,), levels=False), set(range(P))
    for i in range(30 if s else 0):
        out = s.batch(s.kid, s.name, dict(ITEM, square=0))
        if len(out) == 4 and len(left) > 1:
            y, b = [s.log[s.pl.last + 2][j]["points"][0] for j in range(3)], s.b[3]
            om = pairs(len(s.pl.rows), "rows", b["g"][s.pl.r0])[[r[3] for r in s.pl.rows].index("top.0")]
            both_, prod_ = s.all[3].wire(b, "b.0.0").n + s.all[3].wire(b, "b.1.0").n, 8 * (y[0] - 2 * y[1] + y[2]) * pow(om, -1, P)
            s.sign(0, "m")
            c = challenge(out[3], 0, "m")
            left = {z for z in left if pow((both_ - s.psi - c * z) ** 2 - 4 * prod_, (P - 1) // 2, P) < 2}
    return bool(s) and left == {s.secret["s2"].n}


def plain(goal, until=99, zeta=None):
    def play(n):
        s = carried(n)
        n.zeta = zeta or {}
        s.batch(s.kid, s.name, MIX, carried=s.car, until=until)
        return sources(s) if goal == "all" else hidden(s, goal)
    return play


def no_spares(n):
    """A profile with no spares, so that each source of the batch is read, and a cheater deals one factor of the one product. Batches are asked for until one passes."""
    s = scene(n, C=(1,), spares=0)
    if any(s.batch(s.kid, s.name, dict(ITEM, square=0)) for _ in range(20)):
        s.sign(0, "m")
    return key(s)


def false(name, how=None, prog=ITEM, **k):
    """A false reply, and a way to mend the last lists."""
    def play(n):
        s = scene(n, forms=False, **dict(dict(N=3, C=(2,)), **k))
        c = s.C[0]
        def mend(r, v, m, got):
            if name in m["pub"] and name[:4] != "note":
                m = dict(m, pub=dict(m["pub"], **{name: (m["pub"][name] + 1) % P}))
            if r == s.pl.last + 2 and how and v != c and len(got) == len(s.P):
                pts = m["points"]
                x, y = (at(0, {j: pts[j][i] for j in (0, 1)}) for i in (0, 1))
                fix = {"macs": v, "own": next(j for j in s.good if j != v), "count": v, "degree": next(j for j in s.good)}[how]
                new = {j: p[:2] + [at(j + 1, {-1: x * y, fix: pts[fix][2]}) % P] if how in ("macs", "own") or j == c else p for j, p in pts.items() if how != "count" or j in (v, c)}
                mac = xor(got[fix]["mac"][v], remac(s, c, 2, s.b[v]["g"][-1], new[c], v)) if how == "own" else remac(s, c, 2, s.b[v]["g"][-1], new[c], v)
                if how == "degree":
                    mac = xor(xor(m["mac"], got[c]["mac"][v]), mac)
                m = dict(m, points=new, mac=mac)
            return m
        said = lambda r, j, m: dict(m, pub=dict(m["pub"], **{name: (m["pub"][name] + 1) % P})) if name in m["pub"] else m
        out = s.batch(s.kid, s.name, prog, mend=mend, said=said if name[:4] == "note" else lambda r, j, m: m)
        total = lambda *names: sum(val(s, x).n for x in names) % P
        if not passed(s, out) or name == "top.0":
            return wrong(s, out)
        if name == "g":
            return all(s.b[j]["view"]["g"] != total("in.0", "in.1", "top.0") for j in s.good)
        return total("x.0") != total(*["b.%d.0" % p for p in s.pl.dealers])
    return play


def odd(how):
    """Replies of another form, notes on skipped units that break their rule, a second private reply, and another name of the batch at party 0."""
    def play(n):
        s = carried(n, C=(1,))
        def mend(r, v, m, got):
            pub = m["pub"]
            if how == "names" and r == 2:
                pub = {k: x for k, x in pub.items() if k != "mix.0"}
            if how == "range" and r == 2:
                pub = dict(pub, **{"mix.0": pub["mix.0"] + P})
            if how == "skip" and r == 1:
                pub = dict(pub, **{"skip.1": (0, 0, 1, 2, 3, 4, 9)})
            if how == "slices" and r == 1:
                m = dict(m, slices={})
            if how == "private":
                m = dict(m, private={})
            if how == "second" and m["private"]:
                for name, x in m["private"].items():
                    s.all[v].private(rid=s.rid[v], name=name, value=x)
                m = dict(m, private={name: (x + 1) % P for name, x in m["private"].items()})
            return dict(m, pub=pub)
        apart = lambda j, q: dict(q, salts=[bytes(64) if i == 1 else x for i, x in enumerate(q["salts"])]) if how == "join" and j == 0 else q
        s.batch(s.kid, s.name, TAGS, carried=s.car, mend=mend, ask=apart)
        read = n.reads(s.x) > 0
        told = s.sign(1, "m", shift=1)
        return read or key(s) or any(j in told for j in s.good)
    return play


def no_root(n):
    s = Scene(n, C=(3,))
    mend = lambda r, v, m, got: dict(m, pub=dict(m["pub"], sq=-m["pub"]["sq"] % P)) if "sq" in m["pub"] else m
    s.keygen(s.supply(), mend=mend)
    return any(s.P[j].keys for j in s.good)


def after(how, prog=ITEM, **k):
    """Moves after the message."""
    def play(n):
        s = scene(n, **dict(dict(C=(3,)), **k))
        s.batch(s.kid, s.name, prog)
        c = s.C[0]
        def mend(step, v, m):
            if step == "message" and how == "views":
                return "m%d" % v
            if step == "points" and how in ("macs", "own") and v != c:
                fix = v if how == "macs" else next(j for j in s.good if j != v)
                pts = {j: at(j + 1, {-1: 0, fix: m["points"][fix]}) % P for j in m["points"]}
                u = s.P[c].atts[s.rid[c], 0][1]
                return dict(points=pts, macs={**m["macs"], c: s.P[c].tag(u, c, v, "point", pts[c])})
            return m
        told = s.sign(0, "m", shift=int(how in ("macs", "own", "false")), mend=mend)
        if how == "again":
            s.sign(0, "another")
        return any(j in told for j in s.good) if how in ("macs", "own", "false") else key(s)
    return play


def rewind(open_again):
    """Signer 0 shows its point under psi + 1/2 and signer 1 under psi + 1, where the two fit a line through zero. Signer 0 goes back by a second opening and a refused step, or by a second reply."""
    def play(n):
        s = scene(n, forms=False, N=3, C=(2,))
        s.batch(s.kid, s.name, ITEM)
        (A, B, C), k = s.P, dict(rid=s.rid[0], a=0)
        psi = sum(p.open(message="m", **k)["psi"] for p in s.P) % P
        v = [p.told(psi=(psi + pow(2, -1, P)) % P, tag=0, **k) for p in s.P]
        mine = A.bare(macs={1: v[1][0], 2: v[2][0]}, **k)["point"]
        for p in s.P if open_again else ():
            p.open(message="m", **k)
        w = [p.told(psi=(psi + 1) % P, tag=0, **k) for p in s.P]
        if None in w:
            return False
        b = B.bare(macs={0: w[0][1], 2: w[2][1]}, **k)
        if open_again:
            A.bare(macs={}, **k)
        last = 3 * mine % P
        out = b and A.check(points={0: mine, 1: b["point"], 2: last}, macs={1: b["macs"][0], 2: C.tag(C.atts[s.rid[0], 0][1], 2, 0, "point", last)}, **k)
        return bool(out) and out["true"] != psi
    return play


def zero_points(n):
    """After the opening all points are known. Signer 0 is told its own point, so that its bare point is zero under any weight, and then the point of signer 1, which it takes as true."""
    s = scene(n, forms=False, N=3, C=(2,))
    s.batch(s.kid, s.name, ITEM)
    (A, B, C), k = s.P, dict(rid=s.rid[0], a=0)
    psi = sum(p.open(message="m", **k)["psi"] for p in s.P) % P
    u = C.atts[s.rid[0], 0][1]
    pt = lambda j: at(j + 1, {-1: psi, 2: u["psi"].n}) % P
    v = [p.told(psi=pt(0), tag=0, **k) for p in s.P]
    A.bare(macs={1: v[1][0], 2: v[2][0]}, **k)
    w = [p.told(psi=pt(1), tag=0, **k) for p in s.P]
    if None in w:
        return False
    b = B.bare(macs={0: w[0][1], 2: w[2][1]}, **k)
    out = b and A.check(points={0: 0, 1: b["point"], 2: 0}, macs={1: b["macs"][0], 2: C.tag(u, 2, 0, "point", 0)}, **k)
    return bool(out) and out["true"] != psi


def outsider(n):
    s = scene(n, N=5, C=(3,))
    return signs(s, preps=[0, 1, 2, 3], outs=[4])


def misled(how):
    """The outsider gets a false slice or a false reply of its own, passes, and holds a point off the polynomial."""
    def play(n):
        s = scene(n, forms=False, N=5, C=(3,), outsiders=True)
        def mend(r, v, m, got):
            if v == 1 and r == 1 and how == "slice":
                return shift(m, next(x for x in ("r.0", "r.1") if x in m["slices"]), 1)
            if v == 1 and r == 5 and how == "reply":
                return dict(m, pub=dict(m["pub"], **{"d.0": (m["pub"]["d.0"] + 1) % P}))
            return m
        out = s.batch(s.kid, s.name, dict(TWO, square=int(how == "slice")), preps=[0, 2, 3, 4], outs=[1], mend=mend)
        return passed(s, out) and not all(fits({j: x.n for j, x in s.item(s.rid[0], (i, "x")).items()}, 1) for i in (0, 1))
    return play


def old_lists(n):
    """All targets get one false reply. The outsider then gets the last lists of an earlier batch, with their sum of MACs."""
    s, ask = scene(n, forms=False, N=5, C=(3,), outsiders=True), dict(preps=[0, 2, 3, 4], outs=[1])
    s.batch(s.kid, s.name, ITEM, **ask)
    old = s.log[s.pl.last + 2]
    was = dict(points={j: m["points"] for j, m in old.items() if "points" in m}, mac=reduce(xor, (m["mac"][1] for m in old.values() if 1 in m["mac"])))
    def mend(r, v, m, got):
        if r == 5:
            m = dict(m, pub=dict(m["pub"], **{"d.0": (m["pub"]["d.0"] + 1) % P}))
        return dict(m, **was) if r == s.pl.last + 2 and v == 1 else m
    out = s.batch(s.kid, s.name, ITEM, mend=mend, **ask)
    return 1 in out and val(s, "x.0").n != sum(val(s, "b.%d.0" % p).n for p in s.pl.dealers) % P


def two_sizes(n):
    s = scene(n, g=3, two=True, C=(3,))
    return signs(s, ask=lambda j, q: dict(q, g=2) if j == 0 else q)
