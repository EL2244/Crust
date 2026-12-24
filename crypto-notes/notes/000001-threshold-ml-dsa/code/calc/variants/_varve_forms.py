"""The ideal parts and the readers for a session of Varve, as specified or with turned dealings (proofs/adaptive-seed.md, Table A). varve_missing_inputs.py builds on them.

A pad, a mask, the coin and a blinding value are one value of a small field. Values are linear forms, and each variable also has a number, which tests read.
Tests that the base makes and that no row changes have no name here, and always run.
"""
from itertools import combinations
from _inputs_kit import *

P, ROWS = PRIME, 2
U = 2 * ROWS + 1


def lag(pts, x):
    out = {}
    for i in pts:
        a = b = 1
        for j in pts:
            if j != i:
                a, b = a * (x - j) % P, b * (i - j) % P
        out[i] = a * pow(b, -1, P) % P
    return out


def after(xs, i, d): return sorted(xs - {i}, key=lambda k: (k < i, k))[:d]
def through(vals, x): return sum(vals[k] * c for k, c in lag(list(vals), x).items())


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.num, n.dealt, n.sealed, n.C, n.S = {0: 1}, {}, [], set(), {r: set() for r in range(ROWS)}

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def stream(n, key, count, *label):
        out = super().stream(key, count, *label)
        for i, x in enumerate(out):
            n.num.setdefault(next(iter(x.c)), int.from_bytes(flow(8, "number", key, label, i), "big") % P)
        return out

    def val(n, x):
        if isinstance(x, Lin):
            return sum(c * n.num[v] for v, c in x.c.items()) % P
        if isinstance(x, np.ndarray):
            return [n.val(y) for y in x]
        if isinstance(x, dict):
            return {k: n.val(y) for k, y in x.items()}
        return type(x)(n.val(y) for y in x) if isinstance(x, (list, tuple)) else x

    def dig(n, *x): return H(n.val(x))

    def keys(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def encaps(n, ek, coins):
        """A holder of the key also learns the coins, as in ML-KEM."""
        ct, ss = super().encaps(ek, coins)
        n.rule((n.sks[ek], ct), coins)
        return ct, ss

    def close(n):
        """A sealed body shows once its key is known."""
        while True:
            known = super().close()
            due, n.sealed = [b for k, b in n.sealed if k in known], [x for x in n.sealed if x[0] not in known]
            if not due:
                return known
            n.show(due)

    def opens(n, target):
        """True if the view fixes this form."""
        known = n.close()
        hidden, pivots = {v for (k, _, _), v in n.var.items() if k not in known}, {}

        def cut(form):
            r = {k: v for k, v in form.c.items() if k in hidden}
            while r and (lead := max(r)) in pivots:
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % P] if v}
            return r
        for form in n.forms:
            if r := cut(form):
                inv = pow(r[max(r)], -1, P)
                pivots[max(r)] = {k: v * inv % P for k, v in r.items()}
        return not cut(target)

    def learn(n, form): return n.val(form) if n.opens(form) else None
    def weights(n, *ctx): return [int.from_bytes(flow(8, "weigh", ctx, i), "big") % P for i in range(U)]
    def public(n, b): return n.keys("sig", b["sk"]), n.keys("kem", n.F(b["sec"], "kem"))

    def secret_of(n, head, row):
        """The form of P(0), from what the dealers of the base put at 0."""
        B = sorted(head["D"])[:head["T"]]
        return through({i: n.dealt[head["sid"], i][2 * row] for i in B}, 0)


class Reader(Party):
    """What each party, judge and outsider forms from its description and a view of the log."""

    def describe(s, dsc):
        s.dsc, s.N = dsc, len(dsc["keys"])
        s.f = (s.N - 1) // 3
        s.T, s.form = s.N - s.f, dsc["form"]
        s.sid0 = H("session", dsc)
        s.vk = {j: k[0] for j, k in dsc["keys"].items() if k}
        s.ek = {j: k[1] for j, k in dsc["keys"].items() if k}
        if not s.keeps("empty place refused"):
            s.vk.update({j: s.net.keys("sig", b"stand-in") for j, k in dsc["keys"].items() if not k})
        return s

    def keeps(s, rule): return s.net.on(rule)

    def must(s, ok, why="base"):
        if not ok:
            raise Refused(why)

    def signed(s, kind, name, by, head):
        if kind == "keys":
            name = name if s.net.on("keys signed on jid") else 0
            head = head if s.net.on("pairs signed") else sorted(head["to"])
        return "post", kind, name, by, s.net.val(head)

    def valid(s, p, name, keys): return p["by"] in keys and s.net.valid(keys[p["by"]], p["sig"], *s.signed(p["kind"], name, p["by"], p["head"]))

    def first(s, view, kind, name, keys):
        out = {}
        for p in view:
            if p["kind"] == kind and p["by"] not in out and s.valid(p, name, keys):
                out[p["by"]] = p
        return dict(sorted(out.items()))

    def joins(s, view):
        J = {j: p["head"] for j, p in s.first(view, "join", s.sid0, s.vk).items() if s.form == "links" or p["head"]["ek"] in s.net.sks}
        s.must(len(J) >= s.T)
        return J

    def jid(s, J): return H("run", s.sid0, J)
    def turned(s, jid, K): return s.net.dig("turned", jid, K if s.net.on("sid hashes posts") else sorted(K) if s.net.on("sid hashes senders") else 0)

    def members(s, view, J):
        """Heads of the posts of Keys, and the parts where pairs travel apart."""
        got = s.first(view, "keys", s.jid(J), {j: h["pk"] for j, h in J.items()})
        got = {j: p for j, p in got.items() if set(p["head"]["to"]) == set(J) - {j} or not s.keeps("whole post")}
        s.need(T_members=len(got) >= s.T)
        return got

    def run(s, J, K=None):
        """All that names a run: sid, the members and their session keys."""
        sid = s.turned(s.jid(J), K) if s.form == "turned" else s.jid(J)
        pk = {j: h["pk"] for j, h in J.items()}
        return dict(J=J, K=K, sid=sid, members=set(K or J), pk={j: pk[j] for j in (K or J)}, all=pk)

    def names(s, what, jid, j, i):
        on = s.net.on
        return jid if on(what + " names list") else 0, i if on(what + " names receiver") else 0, j if on(what + " names sender") else 0

    def late(s, K, jid, j, i, ct): return s.net.F(K, "late", s.names("late", jid, j, i), ct, size=64)
    def mark(s, B, jid, j, i): return H("digest", s.names("digest", jid, j, i), B)
    def pi(s, x, p): return s.net.dig("pi", x["sid"], p["by"], p["head"])
    def formed(s, x, p): return set(p["head"]["parts"]) == set(s.dsc["keys"]) and len(p["head"]["Z"]) == s.f + 1

    def point(s, x, p, j, part, key):
        """The test Check. It gives the point of j, or None."""
        n, i = s.net, p["by"]
        streamed = after(x["members"], i, s.f)
        if part is None or key is None or len(key) != (64 if s.form == "turned" else 32) or ("I" in part) == (j in streamed):
            return None
        v = n.stream(key, U + 1, "stream", x["sid"], i, j) + part.get("I", 0)
        w = n.weights(x["sid"], i, p["head"]["parts"])
        return v if n.val(through(dict(zip([0] + streamed, p["head"]["Z"])), j) - v[U] - sum(a * b for a, b in zip(v, w))) == 0 else None

    def passes(s, x, p, j, a):
        """The test of an answer."""
        n = s.net
        if s.keeps("answer part") and n.dig(a["part"]) != p["head"]["parts"][j] or j not in x["members"]:
            return False
        if s.form != "turned":
            ct, key = n.encaps(x["J"][j]["ek"], a["key"])
            return ct == a["part"].get("ct") and s.point(x, p, j, a["part"], key) is not None
        if "string" in a["part"] and (s.keeps("judge reads the part") or a["key"] is None):
            key = a["part"]["string"]
        else:
            key, digest = a["key"], x["K"][j]["to"][p["by"]][1]
            if s.keeps("answer digest") and s.mark(key, s.jid(x["J"]), j, p["by"]) != digest:
                return False
        return s.point(x, p, j, a["part"], key) is not None

    def said(s, view, x): return s.first(view, "says", x["sid"], x["pk"] if s.keeps("members count") else x["all"])

    def counted(s, view, x):
        deals, says, answers, D = s.first(view, "deal", x["sid"], x["pk"]), s.said(view, x), s.first(view, "answers", x["sid"], x["pk"]), {}
        for i, p in deals.items():
            on = lambda word: [j for j, q in says.items() if q["head"].get(i) == (word, s.pi(x, p))]
            got = answers[i]["head"] if i in answers else {}
            if s.formed(x, p) and len(on("good")) >= s.T and all(j in got and s.passes(x, p, j, got[j]) for j in on("complaint")):
                D[i] = p
        s.must(len(D) >= s.T)
        return D

    def missing(s, D): return [j for j in s.dsc["keys"] if j not in D and (j in s.ek or not s.keeps("no file for an empty place"))]
    def whole(s, p, rec, M): return p["head"]["rec"] == rec and set(p["head"]["to"]) == set(M)

    def listed(s, view, x, rec, M):
        files = {h: p["head"] for h, p in s.first(view, "file", x["sid"], x["pk"]).items() if s.whole(p, rec, M)}
        s.must(not M or len(files) >= 2 * s.f + 1)
        return dict(list(files.items())[:2 * s.f + 1]) if M else {}

    def decode(s, got):
        """got maps senders to dicts of values. It gives f + 1 senders whose polynomials 2f + 1 senders meet."""
        got = {h: s.net.val(v) for h, v in got.items()}
        for base in combinations(got, s.f + 1):
            keys = got[base[0]].keys()
            on = [h for h in got if got[h].keys() == keys and all(through({b: got[b].get(k, 0) for b in base}, h) % P == got[h][k] for k in keys)]
            if len(on) >= 2 * s.f + 1:
                return lambda k, at=0: through({b: got[b][k] for b in base}, at) % P
        raise Refused("base")

    def short(s, secret, sid, row, j, h): return s.net.F(secret, "key", sid, row, j, h)
    def pair(s, key, sid, row, j, h): return s.net.stream(key, 2, "pad", sid, row, j, h)
    def root(s, t): return H("table", t["head"], t["rows"])

    def tested(s, t):
        """The test of step 10 on a table with its lists."""
        s.must("J" in t and (s.form != "turned" or "K" in t), "lists")
        jid = s.jid(t["J"]) if s.keeps("jid formed") else t.get("jid")
        s.must(t["head"]["sid"] == (s.turned(jid, t["K"]) if s.form == "turned" else jid), "jid formed")

    def certified(s, root, sigs): return len({p["by"] for p in sigs if p["kind"] == "root" and p["head"] == root and s.valid(p, s.sid0, s.vk)}) >= s.T

    def gives(s, t, row, j, h, key):
        if (j, h) not in t["rows"][row]:
            return None
        (o, chi), (x, r) = t["rows"][row][j, h], s.net.val(s.pair(key, t["head"]["sid"], row, j, h))
        return (x + o) % P if (r + t["head"]["coin"] * x - chi) % P == 0 else None

    @step("table", "row", "fields")
    def opened(s, table, row, fields):
        """CheckField and OpenSeed. It gives P(0)."""
        pts = {}
        for j, keys in fields.items():
            got = {h: v for h, k in keys.items() for v in [s.gives(table, row, j, h, k)] if v is not None and (h == 0) == (j in table["head"]["D"])}
            if j in s.vk and len(got) == len(keys) == (1 if j in table["head"]["D"] else s.f + 1):
                pts[j] = got[0] if 0 in got else through(got, 0) % P
        s.must(len(pts) >= s.T)
        return through(dict(list(pts.items())[:s.T]), 0) % P

    @step("joins", "posts", "more", "deal", "says", "answers")
    def blames(s, joins, posts, more, deal, says, answers):
        """A judge outside the session. It gives the dealer that it names. more holds further posts that the accuser hands in."""
        J = s.joins(joins)
        x = s.run(J, {j: p["head"] for j, p in s.members(posts, J).items()})
        s.must(s.valid(deal, x["sid"], x["pk"]) and s.valid(says, x["sid"], x["pk"]) and s.valid(answers, x["sid"], x["pk"]) and answers["by"] == deal["by"])
        j = says["by"]
        s.must(says["head"].get(deal["by"]) == ("complaint", s.pi(x, deal)) and j in answers["head"])
        if not s.keeps("digest under sid"):
            x["K"].update({k: p["head"] for k, p in s.first(more, "keys", s.jid(J), x["pk"]).items()})
        return None if s.passes(x, deal, j, answers["head"][j]) else deal["by"]
