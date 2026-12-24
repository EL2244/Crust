"""A party of the stateless signer on checked seeds. It makes the tests of Tables A and B of proofs/stateless-seeded.md, and each rule has a name."""
from itertools import combinations

from _seeded_circuit import *

N, F, CAP = 7, 2, 1024
ALL = tuple(range(1, N + 1))
PLAN = [("deal", 0, 0), ("open", 0)] + [x for L in (1, 2) for x in (("deal", L, 1), ("check", L), ("open", L))] + [("deal", None, 1), ("check", 3), ("open", 3), ("deal", 4, 1), ("check", 4), ("open", 4)]
PLAN += [x for L in range(5, 11) for x in (("deal", L, 0), ("open", L))] + [("deal", None, 1), ("check", 5), ("E",), ("open", 11), ("deal", None, 1), ("check", 6), ("end",)]
DEG = dict(mask=F, zero=2 * F)
def cycle(i, n): return tuple((i + k - 1) % N + 1 for k in range(n))
def windows(level, n, size): return [(tuple(sorted(cycle((b + level) % N + 1, size))), np.arange(b, n, N)) for b in range(N)]      # the group of a place follows from its label
def name(dealer, pub): return G("kid", dealer, pub)
def good(x, n): return isinstance(x, np.ndarray) and x.dtype == np.int64 and x.shape == (n,)


class Lacks(Exception):
    """The party holds no state under the history that a request names."""


class Holder(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk, s.mem, s.yes, s.code, s.host, s.lie = j, {}, {}, set(), net.code, s.fresh(), {}

    def form(s, rule, x, other=None):
        """A field of a label, or a value that a rule forms. Corrupt parties run the code that honest ones run."""
        s.net.met.add(rule)
        return other if rule in s.net.drop else x

    def must(s, t):
        if not t:
            raise Refused("form")

    def expect(s, dealer, parties, blocks): s.want = (dealer, parties, blocks)      # the caller
    def approve(s, kid, ctx, msg): s.yes.add((s.form("approval kid", kid), ctx, msg))
    def restart(s): s.mem = {}

    @step("link", "pub", "share", "seeds", "pairs", "kid?")
    def take(s, link, pub, share, seeds, pairs, kid=None):
        dealer, parties, blocks = s.want
        s.need(dealer=link == dealer, own_list=(pub["parties"], pub["blocks"]) == (parties, blocks), blocks_size=all(len(set(B)) == len(B) == 2 * F and set(B) <= set(ALL) for B in blocks),
               blocks_cover=all(any(set(C) <= set(B) for B in blocks) for C in combinations(ALL, F)))
        s.must(set(seeds) == {B for B in pub["blocks"] if s.j not in B} and set(pairs) == set(ALL) - {s.j} and len(set(parties)) == N and parties[s.j - 1] == b"party %d" % s.j)
        kid = s.form("form kid", None, kid) or name(s.form("kid dealer", dealer), pub if s.form("kid salt", True) else {**pub, "salt": 0})
        s.need(new_kid=kid not in s.disk)
        rec = dict(pub, s1=share, seeds=seeds, pairs=pairs, kid=kid, ck=s.form("cookie key", s.fresh(), s.host))
        s.disk[kid] = (rec, G(rec))
        return kid

    def tag(s, c, kind, frm, to, st, body):
        return G("tag", c["pairs"][frm if to == s.j else to], s.form("tag kind", kind), s.form("tag ends", (frm, to)), s.form("tag step", st["r"]), s.form("tag V", st["V"]), s.form("tag body", body))

    def tags(s, c, kind, st, body): return {i: s.tag(c, kind, s.j, i, st, body) for i in ALL if i != s.j}

    def cookie(s, c, a, r, V, fact):
        return (r, V, G("cookie", c["ck"], *[s.form("cookie " + k, v) for k, v in (("ver", c["ver"]), ("kid", c["kid"]), ("mu", c["mu"]), ("attempt", a), ("fact", fact))], r, V))

    def draw(s, c, i, j, V, kind, n):
        """The stream of dealer i toward j: n rows and e values of the masking polynomial."""
        e, key, at_ = s.net.p.e, c["pairs"][i if j == s.j else j], (s.form("stream V", V), s.form("stream ends", (i, j)))
        rows = vals(key, n, "stream", at_, s.form("stream role", kind))
        return np.append(s.form("stream row", rows, rows[:1].repeat(n)), vals(key, e, "stream", at_, s.form("stream role", kind + "ing")))

    def fixers(s, c, i, kind): return tuple(j for j in s.form("receivers", None, c["say"].get("receivers")) or cycle(i + 1, N - 1) if j != i)[:DEG[kind] + (kind == "mask")]
    def takers(s, c, i, kind): return tuple(j for j in ALL if j != i and j not in s.fixers(c, i, kind))
    def leaf(s, V, i, j, x): return G("entry", V, i, j, {k: s.form("entry whole", y, y[:-s.net.p.e]) for k, y in x.items()})      # x holds the corrections of all kinds
    def rows(s, level): return -(-counts(s.net.p, level)[0] // (N - F))

    def deal(s, c, st, kind, level):
        V, n = s.under(st, kind, level), s.rows(level) if kind == "mask" else s.net.p.e
        pts = {j: s.draw(c, s.j, j, V, kind, n) for j in s.fixers(c, s.j, kind)}
        pts = {0: zeros(n + s.net.p.e), **pts} if kind == "zero" else pts
        off = s.lie.get((st["r"], kind), lambda j: 0)      # a corrupt dealer shifts points
        corr = {j: (at(pts, j) + off(j) - s.draw(c, s.j, j, V, kind, n)) % Q for j in s.takers(c, s.j, kind)}
        return dict(corr=corr, own=(at(pts, s.j) + off(s.j)) % Q, V=V, n=n)

    def under(s, st, kind, level):
        """The history under which a dealing is drawn: the present one, or an earlier one if the rule is dropped."""
        return (st["V"] if s.form(kind + " late", True) else st["early"][kind]) + (b"" if s.form(kind + " late", True) else bytes([st["r"]]))

    def fixed(s, c, a):
        label = [s.form("label " + k, v) for k, v in (("ver", c["ver"]), ("kid", c["kid"]), ("mu", c["mu"]), ("attempt", a))]
        return {B: vals(k, s.net.p.inputs, "fix", label) * (s.net.plant if a == 0 else 1) for B, k in c["seeds"].items()}

    def start(s, c, a):
        st = {k: c[k] for k in ("rho", "t", "s1")}
        st["streams"] = s.fixed(c, a)
        st["a16"] = sum(x * lag((0,) + B, s.j)[0] % Q for B, x in st["streams"].items()) % Q
        V = G("V", *[s.form("V " + k, v) for k, v in (("ver", c["ver"]), ("kid", c["kid"]), ("mu", c["mu"]), ("attempt", a))])
        return dict(st, V=V, r=0, phase=[], plan=[x for k, x in enumerate(PLAN) if k not in s.form("step", (), c["say"].get("skip", ()))], early=dict(mask=V, zero=V), void=False)

    def out(s, c, st):
        """The message of the round after the state st."""
        if "out" in st and not c["say"] and not s.lie:
            return st["out"]
        now, o, p = st["plan"][0], {}, s.net.p
        if now[0] == "deal":
            o["own"] = d = {kind: s.deal(c, st, kind, now[1]) for kind in ["mask"] * (now[1] is not None) + ["zero"] * now[2]}
            o["corr"] = {j: {k: x["corr"][j] for k, x in d.items() if j in x["corr"]} for j in ALL if any(j in x["corr"] for x in d.values())}
            o["leaves"] = [s.leaf(st["V"], s.j, j, x) for j, x in o["corr"].items()]
            o["H"] = G("root", o["leaves"])
        if now[0] == "open":
            m, b, pl = gates(p, st, now[1])
            o["v"] = v = np.concatenate([(m - st["mask"]) % Q if len(m) else m, b, pl])
            wide, o["parts"] = len(m) + len(b), []
            told = s.form("groups", None, c["say"].get("groups"))
            for g, idx in [(tuple(told), np.arange(len(v)))] if told else windows(now[1], wide, 2 * F + 1) + [(g, i + wide) for g, i in windows(now[1], len(pl), F + 1)]:
                if s.j in g and len(idx):
                    s.need(group_size=len(set(g)) == len(g) >= F + 1 + F * int(idx[0] < wide))
                    x = v[idx] * lag(g, 0)[g.index(s.j)] % Q
                    for i in set(g) - {s.j}:
                        pad = vals(c["pairs"][i], len(v), "pad", s.form("pad V", st["V"]), s.form("pad step", st["r"]), s.form("pad group", g))
                        x = x + s.form("pad place", pad[idx], pad[0]) * (1 if s.j < i else -1)
                    o["parts"].append((idx, x % Q))
            if len(m):
                o["T"] = st["T"]
        if now[0] == "check":
            v = np.concatenate(st["phase"])
            v = np.delete(v, s.form("phase", [], c["say"].get("omit", [])))
            o["C"] = np.append(st["W"], (comb(st["gamma"], v) + s.form("zero", st["Z"], 0)) % Q)
        if now[0] == "E":
            o["E"] = gates(p, st, 12)
        for k in set(o) & set("HTCE"):
            o[k] = dict(body=o[k], tags=s.tags(c, k, st, o[k]))
        if not c["say"] and not s.lie:
            st["out"] = o
        return o

    def listed(s, c, st, kind, entries, own, free):
        """Rule 3. Entries are (sender, body, tag). free: a cookie stands for tags and the own entry."""
        who = [e[0] for e in entries]
        s.must(all(type(i) is int for i in who) and set(who) <= set(ALL) and len(set(who)) == len(who))
        s.need(list_whole=set(who) == set(ALL), order=rising(who))
        if kind != "H":
            s.must(all(good(x, len(own)) and x.min() >= 0 and x.max() < Q for _, x, _ in entries))
        if not free:
            s.need(**{"own_" + kind: all(plain(x) == plain(own) for i, x, _ in entries if i == s.j),
                      "tags_" + kind: lambda: all(t == s.tag(c, kind, i, s.j, st, x) for i, x, t in entries if i != s.j)})
        return {i: x for i, x, _ in entries}

    def seen(s, back):
        """What the history takes from a round. It reads public values only."""
        return [s.form("V headers" if k == "H" else "V E" if k == "E" else "V points", [x[:2] for x in back["lists"][k]]) for k in sorted(back["lists"])] + [s.form("V values", back.get("values"))]

    def absorb(s, c, st, back, free, newest, defer):
        """Takes what came back in the round after st. The new state is built first and then tested."""
        now, mine, p, new = st["plan"][0], s.out(c, st), s.net.p, {k: v for k, v in st.items() if k != "out"}
        new.update(r=st["r"] + 1, plan=st["plan"][1:])
        s.must(set(back) == {"deal": {"lists", "corr"}, "open": {"values", "lists"}}.get(now[0], {"lists"}) and set(back["lists"]) == set(mine) & set("HTCE"))
        late, L = [], {k: s.listed(c, st, k, x, mine[k]["body"], free) for k, x in back["lists"].items()}
        seen = s.seen(back)
        s.must(all(type(i) is int and i in ALL for i in back.get("corr", ())))
        for i, body in L.get("H", {}).items():
            due = [k for k in mine["own"] if i != s.j and s.j in s.takers(c, i, k)]
            leaves, k, y = back["corr"].get(i, ([], 0, {}))
            s.need(correction_due=set(y) == set(due))
            s.must(all(q in mine["own"] and good(x, len(mine["own"][q]["own"])) and x.min() >= 0 and x.max() < Q for q, x in y.items()))
            if y and not (free and not s.keeps("cookie corrections")):
                to = sorted({j for q in mine["own"] for j in s.takers(c, i, q)})
                s.need(entry_place=not due or (k, len(leaves)) == (to.index(s.j), len(to)), entry_hash=lambda: G("root", leaves) == body and leaves[k] == s.leaf(st["V"], i, s.j, y))
        for kind, d in mine.get("own", {}).items():
            V, n = d["V"], d["n"]
            pts = {i: ((d["own"] if i == s.j else s.draw(c, i, s.j, V, kind, n)) + back["corr"].get(i, (0, 0, {}))[2].get(kind, 0)) % Q for i in L["H"]}
            k_ = lambda *a: vals(G(*a), p.e)
            theta = powers(k_("theta", V, kind, s.form("theta headers", sorted(L["H"].items()))), N)
            own = lambda i: k_("gamma", s.form("own gamma", V, seen), i, kind, s.form("gamma header", L["H"][i]))
            hide = lambda x: s.form("masking " + kind, x[n:], 0)
            if kind == "mask":
                new["T"] = sum(kmul(theta[i - 1], (comb(own(i), x[:n]) + hide(x)) % Q) for i, x in pts.items()) % Q
                new["mask"] = np.stack([mix([pow(s.form("matrix", i, k + 1), g, Q) for k, i in enumerate(pts)], [x[:n] for x in pts.values()]) for g in range(N - F)], 1).ravel()[:counts(p, now[1])[0]]
            else:
                new["W"], new["Z"] = sum(kmul(theta[i - 1], (kmul(own(i), x[:n]) + hide(x)) % Q) for i, x in pts.items()) % Q, sum(x[:n] for x in pts.values()) % Q
                new["gamma"] = k_("check", st["V"], s.form("gamma first", None, seen))
            new["pts", kind], new["coins", kind] = pts, (theta, {i: own(i) for i in pts})
        if now[0] == "open":
            v, (m, b, _) = back["values"], counts(p, now[1])
            s.must(good(v, len(mine["v"])))
            s.need(range=v.min() >= 0 and v.max() < Q)
            new["phase"] = st["phase"] + [(mine["v"] - v) % Q]
            new["early"] = dict(mask=st["early"]["mask"], zero=st["V"])
            after(p, new, now[1], st["mask"] if m else zeros(0), *np.split(v, [m, m + b]))
            late += [("T_fits", lambda: fits(L["T"], F))] * bool(m)
            if new["void"]:
                new["plan"] = [("deal", None, 1), ("check", now[1] + 1), ("end",)] if s.form("void checked", True) else [("end",)]
        if now[0] == "check":
            new["phase"] = []
            if s.keeps("check %d" % now[1]):
                half = {k: {i: x[p.e * h:p.e * h + p.e] for i, x in L["C"].items()} for h, k in enumerate("WQ")}
                late += [(k + "_fits", lambda k=k: fits(half[k], 2 * F)) for k in "WQ"] + [(k + "_zero", lambda k=k: not at(dict(list(half[k].items())[:2 * F + 1]), 0).any()) for k in "WQ"]
        if now[0] == "E":
            late += [("E_fits", lambda: fits(L["E"], F))] * (newest or s.keeps("E again"))
            E = digits(at(dict(list(L["E"].items())[:F + 1]), 0), 16, 5)[:p.nk]
            new["w1"] = (E + 1 - st["D"]) % 16
            new["ct"] = challenge(c["mu"] + c["tweak"], new["w1"])
            new["c"] = p.ball(new["ct"])
        new["V"] = G("V", st["V"], seen)
        if not s.keeps("keep tested"):
            s.mem[c["at"], new["V"]] = new
        if not free:
            s.need(**dict(late)) if defer is None else defer.append(late)
        return new

    @step("kid", "ctx", "msg", "a", "start", "rounds", "cookie", "rejections", "say?")
    def ask(s, kid, ctx, msg, a, start, rounds, cookie, rejections, say={}):
        """One request. say holds the fields that a party drops while it keeps the rule which forms them."""
        s.must(kid in s.disk and type(a) is int)
        rec, digest = s.disk[kid]
        s.need(digest=lambda: G(rec) == digest, approved=(s.form("approval kid", kid), ctx, msg) in s.yes, context=len(ctx) <= 255, attempt_low=a >= 0, attempt_high=a < CAP)
        code = s.form("version", None, say.get("code")) or s.code
        c = dict(rec, say=say, ver=G("ver", code, rec["blocks"]), tweak=code[1], mu=s.form("mu", None, say.get("mu")) or s.net.p.mu(s.net.p.pk(rec["rho"], rec["t"]), ctx, msg))
        try:
            return s.answer(c, a, s.replay(c, a, start, rounds, cookie), rejections)
        except Lacks:
            return dict(lacks=True)

    def answer(s, c, a, st, rejections):
        if st["plan"][0] != ("end",):
            o = s.out(c, st)
            return dict({k: x for k, x in o.items() if k not in ("v", "own")}, cookie=s.cookie(c, a, st["r"], st["V"], "passed"))
        if s.failed(c, st):
            return dict(rejected=s.cookie(c, a, st["r"], st["V"], "rejected"))
        s.need(rejections=lambda: all(s.rejected(c, b, rejections.get(b)) for b in range(a)))
        return dict(m=packed((st["m"] + 288) % Q, 1024, 2))

    def failed(s, c, st): return st["void"] or not s.form("verdict", None, c["say"].get("verdict")) and not s.net.p.test(st["w1"], st["psi"], st["psi2"], st["c"], st["t"])

    def replay(s, c, a, start, rounds, cookie):
        c["at"] = tuple(s.form("memory " + k, v) for k, v in (("kid", c["kid"]), ("ver", c["ver"]), ("mu", c["mu"]), ("attempt", a)))
        st = s.mem.get((c["at"], start)) if start else s.start(c, a)
        if st is None:
            raise Lacks()
        upto, V = cookie[0] if cookie else -1, st["V"]
        s.must(cookie is None or type(upto) is int and st["r"] <= upto <= st["r"] + len(rounds))
        for back in rounds[:max(0, upto - st["r"])]:
            V = G("V", V, s.seen(back))
        test = lambda: s.need(cookie_mac=lambda: cookie is None or cookie == s.cookie(c, a, *cookie[:2], "passed"), cookie_history=cookie is None or V == cookie[1])
        first, defer = s.keeps("cookie first"), None if s.keeps("tests in turn") or s.corrupt else []
        if first:
            test()
        for k, back in enumerate(rounds):
            if st["plan"][0] == ("end",):
                s.need(path_ends=False)
                break      # a reader without this rule stops where its path ends
            st = s.absorb(c, st, back, st["r"] < upto or cookie is not None and not s.keeps("cookie step"), k == len(rounds) - 1, defer)
            if defer is None:
                s.mem[c["at"], st["V"]] = st
        if not first and st["r"] >= upto:      # a reader without this rule tests a cookie after the last round of the request, if it has read up to the step of the cookie
            test()
        [s.need(**dict(x)) for x in defer or ()]
        s.mem[c["at"], st["V"]] = st
        return st

    def rejected(s, c, b, x):
        if isinstance(x, dict):      # a transcript, which may start from a state or hold a cookie
            st = s.replay(dict(c, say={}), b, x["start"], x["rounds"], x["cookie"])
            return st["plan"][0] == ("end",) and s.failed(dict(c, say={}), st) or not s.keeps("rejection read")
        return x is not None and (x == s.cookie(c, b, *x[:2], "rejected") or not s.keeps("rejection mac"))
