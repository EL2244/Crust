"""A process of the session, on a log, with dealings as specified or turned round (Table A)."""
from _varve_forms import *

ORDER = ("join", "keys", "deal", "says", "answers", "file", "echo", "coin", "entries", "sign")


def once(*fields):
    """A step runs once, in the order of the session. A refusal ends the process."""
    def mark(f):
        @step(*fields)
        @functools.wraps(f)
        def run(s, **m):
            s.must(s.mem.get("next") == f.__name__, "order")
            s.mem["next"] = None
            out = f(s, **m)
            order = [k for k in ORDER if k != "keys" or s.form == "turned"]
            s.mem["next"] = (order + [None])[order.index(f.__name__) + 1]
            return out
        return run
    return mark


class Member(Reader):
    def __init__(s, net, dsc, place, disk, corrupt=False):
        super().__init__(net, place, corrupt)
        s.me, s.disk, s.mem, s.glitch = place, disk, {}, set()
        s.describe(dsc)

    def draw(s, use, *names, size=32): return s.net.F(s.mem["seed"], "draw", s.me, use, names, size=size)
    def post(s, kind, name, head, parts=None, sk=None): return dict(kind=kind, by=s.me, head=head, parts=parts or {}, sig=s.net.sign(sk or s.mem["sk"], *s.signed(kind, name, s.me, head)))
    def drop(s, rule, *keys): return [s.mem.pop(k, None) for k in keys if s.keeps(rule)]

    def start(s):
        b, marks = s.disk["bundle"], s.disk.setdefault("marks", set())
        if s.sid0 in marks or s.net.public(b) != s.dsc["keys"][s.me] and s.keeps("own listing"):
            return
        marks.add(s.sid0)
        fresh = s.fresh(64)
        s.net.rule((b["sec"], fresh), seed := H("seeds", s.sid0, s.me, b["sec"], fresh))
        one = lambda use: s.net.F(seed, use if s.net.on("seed labels") or s.form != "turned" else 0)
        s.mem.update(fresh=seed, seed=one("process"), next="join")
        s.mem.update(dk=one("kem") if s.form == "turned" else s.draw("kem"), coins=one("coins"), sk=s.draw("sign"))
        s.drop("erase the bytes", "fresh")

    @once()
    def join(s): return s.post("join", s.sid0, dict(ek=s.net.keys("kem", s.mem["dk"]), pk=s.net.keys("sig", s.mem["sk"])), sk=s.disk["bundle"]["sk"])

    def listed_in(s, view):
        J = s.joins(view)
        s.must(J.get(s.me, {}).get("pk") == s.net.keys("sig", s.mem["sk"]))
        return J

    @once("view")
    def keys(s, view):
        n, J = s.net, s.listed_in(view)
        jid, to, sent = s.jid(J), {}, {}
        for i in sorted(set(J) - {s.me}):
            ct, K = n.encaps(J[i]["ek"], n.F(s.mem["coins"], jid, i if n.on("coins name receiver") else 0))
            sent[i] = s.late(K, jid, s.me, i, ct)
            to[i] = ct, s.mark(sent[i], jid, s.me, i)
        s.mem.update(J=J, sent=sent)
        s.drop("erase the coins", "coins")
        return s.pairs(jid, to)

    def pairs(s, jid, to):
        if s.net.on("whole on the log"):
            return s.post("keys", jid, dict(to=to))
        return s.post("keys", jid, dict(to={i: (H(ct), d) for i, (ct, d) in to.items()}), {i: ct for i, (ct, _) in to.items()})

    def turn(s, x, got):
        """The keys of the streams at a dealer, and the strings that go into parts."""
        n, key, clear, jid = s.net, {}, {}, s.jid(x["J"])
        for j in sorted(x["members"] - {s.me}):
            ct, digest = got[j]["head"]["to"].get(s.me, (None, None))
            if not n.on("whole on the log") and ct:
                ct = got[j]["parts"].get(s.me) if H(got[j]["parts"].get(s.me)) == ct else None
            s.need(waits_for_a_pair=ct is not None)
            tries = [s.late(n.rng.bytes(32) if (j, t) in s.glitch else n.decaps(s.mem["dk"], ct), jid, j, s.me, ct) for t in range(2 if s.keeps("second decapsulation") else 1)]
            key[j] = next((B for B in tries if s.mark(B, jid, j, s.me) == digest), None)
            if key[j] is None:
                clear[j] = key[j] = s.draw("string", x["sid"], j, size=64) if n.on("string label") else s.draw("values", x["sid"], size=64)
        s.need(f_failures=len(clear) <= s.f)
        s.drop("erase the KEM key", "dk")
        return key, {j: dict(string=B) for j, B in clear.items()}

    def values(s, sid):
        own = s.net.F(s.disk["bundle"]["sec"], "own")
        pads = [s.pair(s.short(own, sid, r, s.me, 0), sid, r, s.me, 0) for r in range(ROWS)]
        s.net.dealt[sid, s.me] = v = np.concatenate(pads + [s.net.stream(s.draw("values", sid, size=64), 2, "values")])
        return v

    def share(s, x, key, parts, shift=None):
        """The polynomials, the parts and Z. shift is a move of a cheating dealer on some parts."""
        n, sid = s.net, x["sid"]
        streamed, st = after(x["members"], s.me, s.f), {j: n.stream(k, U + 1, "stream", sid, s.me, j) for j, k in key.items()}
        at = {0: s.values(sid), **{j: st[j] for j in streamed}}
        for j in key:
            if j not in streamed:
                parts.setdefault(j, {})["I"] = through(at, j) - st[j] + (shift or {}).get(j, 0)
        parts = {j: parts.get(j, {}) if j in key else None for j in s.dsc["keys"]}
        digests = {j: n.dig(p) for j, p in parts.items()}
        w = n.weights(sid, s.me, digests)
        s.mem["pts"] = {s.me: through(at, s.me)}
        return dict(parts=digests, Z=[v[U] + sum(a * b for a, b in zip(v, w)) for v in at.values()]), parts

    @once("view")
    def deal(s, view):
        n = s.net
        if s.form == "turned":
            got = s.members(view, s.mem["J"])
            x = s.run(s.mem["J"], {j: p["head"] for j, p in got.items()})
            s.need(own_post=s.me in got)
            key, parts = s.turn(x, got)
            shown = {j: None if j in parts else k for j, k in key.items()}
        else:
            x = s.run(s.listed_in(view))
            shown = {j: s.draw("capsule", x["sid"], j) for j in x["members"] - {s.me}}
            caps = {j: n.encaps(x["J"][j]["ek"], m) for j, m in shown.items()}
            key, parts = {j: c[1] for j, c in caps.items()}, {j: dict(ct=c[0]) for j, c in caps.items()}
        head, parts = s.cheat(x, key, parts, shown) if hasattr(s, "cheat") else s.share(x, key, parts)
        s.mem.update(x=x, shown=shown, parts=parts, mine=(p := s.post("deal", x["sid"], head, parts)))
        return p

    def key_for(s, i, part):
        if s.form != "turned":
            return s.net.decaps(s.mem["dk"], part.get("ct"))
        return part["string"] if "string" in part and s.keeps("member reads the part") else s.mem["sent"].get(i)

    @once("view")
    def says(s, view):
        x, out = s.mem["x"], {}
        for i, p in s.first(view, "deal", x["sid"], x["pk"]).items():
            part = p["parts"].get(s.me)
            if i == s.me:
                out[i] = "good", s.pi(x, p)
            elif s.formed(x, p) and s.net.dig(part) == p["head"]["parts"][s.me]:
                v = s.point(x, p, s.me, part, part is not None and s.key_for(i, part) or None)
                out[i] = "good" if v is not None else "complaint", s.pi(x, p)
                s.mem["pts"].update({i: v} if v is not None else {})
        s.mem["good"] = {i: pi for i, (w, pi) in out.items() if w == "good"}
        return s.post("says", x["sid"], out)

    @once("view")
    def answers(s, view):
        x = s.mem["x"]
        who = [j for j, q in s.said(view, x).items() if q["head"].get(s.me) == ("complaint", s.pi(x, s.mem["mine"])) and j in s.mem["shown"]]
        return s.post("answers", x["sid"], {j: dict(key=s.mem["shown"][j], part=s.mem["parts"][j]) for j in who if len(who) <= s.f})

    def fix(s, D, rec):
        s.mem.update(D=sorted(D), M=s.missing(D), rec=rec)

    def phi(s, j, at): return through({i: s.mem["pts"][i][at] for i in s.mem["D"][:s.T]}, j)
    def holds(s): return all(i in s.mem["pts"] for i in s.mem["D"])

    def make_file(s):
        n, m, to = s.net, s.mem, {}
        for j in m["M"] if s.holds() else ():
            s.must(s.ek.get(j) in n.sks, "no key")
            ct, K = n.encaps(s.ek[j], s.draw("file", m["x"]["sid"], j))
            pads = [s.pair(s.short(K, m["x"]["sid"], r, j, s.me), m["x"]["sid"], r, j, s.me) for r in range(ROWS)]
            to[j] = dict(ct=ct, o=[(s.phi(j, 2 * r) - x, s.phi(j, 2 * r + 1) - y) for r, (x, y) in enumerate(pads)])
        return s.post("file", m["x"]["sid"], dict(rec=m["rec"], to=to))

    @once("view")
    def file(s, view):
        x = s.mem["x"]
        D = s.counted(view, x)
        s.mem["pts"] = {i: v for i, v in s.mem["pts"].items() if i in D and s.mem["good"].get(i) == s.pi(x, D[i])}
        s.fix(D, H("counted", x["sid"], {i: s.pi(x, p) for i, p in D.items()}))
        return s.make_file()

    @once("view")
    def echo(s, view):
        m = s.mem
        m["files"] = s.listed(view, m["x"], m["rec"], m["M"])
        m["ctx"] = s.net.dig("listed", m["rec"], m["files"])
        return s.post("echo", m["ctx"], {})

    def coin_points(s): return {0: sum(s.mem["pts"][i][U - 1] for i in s.mem["D"])} if s.holds() else {}

    @once("view")
    def coin(s, view):
        s.must(len(s.first(view, "echo", s.mem["ctx"], s.mem["x"]["pk"])) >= s.T)
        return s.post("coin", s.mem["ctx"], s.coin_points())

    def heads(s, view, kind): return {h: p["head"] for h, p in s.first(view, kind, s.mem["ctx"], s.mem["x"]["pk"]).items()}

    def entry_points(s):
        m, out = s.mem, {}
        for r in range(ROWS) if s.holds() else ():
            for j in m["D"]:
                out["chi", r, j], out["o", r, j] = m["pts"][j][2 * r + 1] + m["coin"] * m["pts"][j][2 * r], s.phi(j, 2 * r) - m["pts"][j][2 * r]
            out.update({("gamma", r, j): s.phi(j, 2 * r + 1) + m["coin"] * s.phi(j, 2 * r) for j in m["M"]})
        return out

    @once("view")
    def entries(s, view):
        s.mem["coin"] = s.decode(s.heads(view, "coin"))(0)
        out = s.post("entries", s.mem["ctx"], s.entry_points())
        s.erase(keep=True)
        return out

    def build(s, y):
        m, n = s.mem, s.net
        rows = [{(j, 0): (y(("o", r, j)), y(("chi", r, j))) for j in m["D"]} for r in range(ROWS)]
        for h, head in m["files"].items():
            for j, e in head["to"].items():
                for r, (o, o2) in enumerate(n.val(e["o"])):
                    rows[r][j, h] = o, (y(("gamma", r, j), h) - o2 - m["coin"] * o) % P
        cts = {(j, h): e["ct"] for h, head in m["files"].items() for j, e in head["to"].items()}
        t = dict(head=dict(sid=m["x"]["sid"], D=m["D"], T=s.T, coin=m["coin"], cts=H(cts)), rows=rows, cts=cts, J=m["x"]["J"], jid=s.jid(m["x"]["J"]))
        t.update(dict(K=m["x"]["K"]) if s.form == "turned" and s.keeps("posts stored") else {})
        s.disk.setdefault("tables", {})[s.root(t)] = t
        return s.post("root", s.sid0, s.root(t), sk=s.disk["bundle"]["sk"])

    @once("view")
    def sign(s, view): return s.build(s.decode(s.heads(view, "entries")))

    def erase(s, keep=False):
        """keep leaves what is public, until the root is signed."""
        stay = {"x", "D", "M", "rec", "files", "ctx", "coin", "next"} if keep else set()
        stay |= {k for k, rule in (("sent", "erase at a member"), ("shown", "erase at a dealer")) if s.form == "turned" and not s.keeps(rule)}
        s.mem = {k: v for k, v in s.mem.items() if k in stay}

    def deadline(s):
        if s.mem.get("next") or s.keeps("erase after a stop"):
            s.erase()

    @step("table", "row")
    def field(s, table, row):
        """The field that goes with a vote. The caller has taken the root from the chain."""
        n, sid, sec = s.net, table["head"]["sid"], s.disk["bundle"]["sec"]
        s.tested(table)
        s.must(H(table["cts"]) == table["head"]["cts"])
        s.erase()
        if s.me in table["head"]["D"]:
            out = {0: s.short(n.F(sec, "own"), sid, row, s.me, 0)}
        else:
            keys = {h: s.short(n.decaps(n.F(sec, "kem"), ct), sid, row, j, h) for (j, h), ct in sorted(table["cts"].items()) if j == s.me}
            out = dict([(h, k) for h, k in keys.items() if s.gives(table, row, s.me, h, k) is not None][:s.f + 1])
        s.disk.setdefault("cache", []).extend([n.F(sec, "own"), n.F(sec, "kem")])
        return out
