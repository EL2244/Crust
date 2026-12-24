"""Moves of the key on seeds and among four parties (Table A of proofs/adaptive-robust.md), for adaptive_robust_inputs.py."""
from _adaptive_robust_seeds import *


class Mover(Place):
    def __init__(s, net, d, corrupt=False):
        super().__init__(net, d, corrupt)
        s.gives, s.desc, s.source, s.got, s.early = set(), None, {}, {}, set()

    def may(s, mu): s.form(s.corrupt or mu in s.ok | s.early)      # early holds approvals of all steps but the last

    @step("mu", "a", "cookies")
    def last(s, mu, a, cookies):
        s.live(), s.start(mu)
        s.need(second_approval_at_an_old_place=mu in s.ok)
        return s.release(mu, a, cookies)

    @step("desc")
    def to_give(s, desc):
        """A word of the caller."""
        s.live()
        s.need(nonzero_points=0 not in desc["ek"], values_of_the_form=desc["values"] == ["key"] or not s.rec["four"])
        s.need(key_at_an_old_party=desc["t"] == s.rec["t"], source_at_an_old_party=desc["source"] == s.rec["digest"])
        s.gives.add(H(desc))
        return True

    def box(s, desc, j, ek, value, a, pts, pub=None):
        v = value if forms(s, "value in the pad") else 0
        ct, ss = s.net.encaps(ek, s.net.F(s.d["own"], "coins", H(desc), s.me, j, ek, v))
        body = [x + draw(s.net, ss, "pad", H(desc), s.me, j, v, n) for n, x in enumerate(pts)]
        return dict(by=s.me, source=s.rec["digest"], a=a, pub=pub, ct=ct, body=body, sig=s.net.sign(s.sk, *gift(s, s.rec["digest"], H(desc), j, value, a, pub, ct, body)))

    def label(s, desc, value, k, i):
        return ("move", H(desc) if forms(s, "description in the masks") else 0, value if forms(s, "value in the masks") else 0,
                k if forms(s, "number in the masks") else 0, i if forms(s, "a draw for each coefficient") else 0, 0 if forms(s, "version of the description") else s.version)

    @step("desc", "j", "value", "a?", "cookies?", "pub?", "ek?", "point?", "degree?", "also?")
    def give(s, desc, j, value, a=None, cookies=None, pub=None, ek=None, point=None, degree=None, also=None):
        s.live()
        s.need(approved_description=H(desc) in s.gives, listed_value=value in desc["values"])
        s.form(j in desc["ek"])
        ek = desc["ek"][j] if ek is None or s.keeps("key of the newcomer") else ek
        if s.rec["four"]:
            r = {(k, h): [draw(s.net, x, s.rec["digest"], *s.label(desc, value, k, i)) for i in range(D)] for h, x in s.d["seeds"].items() for k in (1, 2, 3)}
            r.update({(0, h): [s.d["share"][h][i] - sum(r[k, h][i] for k in (1, 2, 3)) for i in range(D)] for h in s.d["seeds"]})
            l = place(s, desc, j)
            return s.box(desc, j, ek, value, a, [x for (k, h), v in sorted(r.items()) if k != l or also and not s.keeps("no own number") for x in v])
        x, deg = j if point is None or s.keeps("point of the newcomer") else point, desc["f"] if degree is None or s.keeps("count of masks") else degree
        if value != "key":
            s.need(version_of_the_source=s.version == s.rec["version"], attempt_passed=s.passed(value, a, cookies), earlier_attempts_failed=s.failed(value, a, cookies))
            s.form(s.corrupt or cookies.get(-1 - a) == s.cookie("public", value, a, *pub))
        ver = s.version if forms(s, "version of the attempt") else desc["version"]
        own = s.d["share"] if value == "key" else [s.rand(ver, value, a, "m", i) for i in range(D)]
        return s.box(desc, j, ek, value, a, [own[i] + sum(x ** k * s.rand(*s.label(desc, value, k, i)) for k in range(1, deg + 1)) for i in range(D)], pub if forms(s, "public part moves") else None)

    @step("desc")
    def dealt(s, desc):
        s.live()
        s.need(approval_of_a_dealer=H(desc) in s.gives)
        return dict(by=s.me, sig=s.net.sign(s.sk, "dealt", H(desc)))

    @step("desc", "source")
    def to_take(s, desc, source):
        """A word of the caller, with the record of a committee that it has accepted."""
        s.form(desc["vk"][s.me] == flow(32, "sig", s.sk))
        s.need(one_description=s.d["place"].get("desc") in (None, H(desc)), source_at_a_newcomer=source["digest"] == desc["source"])
        s.d["place"]["desc"] = H(desc)
        s.desc, s.source[source["digest"]] = desc, source
        return True

    @step()
    def commit(s):
        """Step 8 of key generation, on the list of the ideal part A."""
        s.form(s.desc and (s.corrupt or s.d["holds"]))
        s.need(mark_of_step_8=s.d["place"].get(H(s.desc)) in (None, s.d["list"]))      # a mark belongs to one purpose
        s.d["place"][H(s.desc)] = s.d["list"]
        return dict(by=s.me, sig=s.net.sign(s.sk, "commit", H(s.desc), s.d["list"]))

    @step()
    def show_mark(s):
        s.live()
        return s.seal("mark", 0, H("show mark"), s.d["place"].get(H(s.desc)))

    @step("value", "items", "source?", "points?")
    def take(s, value, items, source=None, points=None):
        s.form(s.desc and items and value in s.desc["values"])
        src = s.source.get(items[0]["source"]) if source is None or s.keeps("record of the source") else source
        s.form(src)
        dl, v, got = H(s.desc), value if forms(s, "value in the pad") else 0, []
        for m in items:
            true = m["by"] in src["vk"] and s.net.valid(src["vk"][m["by"]], m["sig"], *gift(s, src["digest"], dl, s.me, value, m["a"], m["pub"], m["ct"], m["body"]))
            if (true or not s.keeps("gift signed")) and len(m["body"]) == (9 * D if src["four"] else D):
                ss = s.net.decaps(s.d["dk"], m["ct"])
                got.append((m["by"], [x - draw(s.net, ss, "pad", dl, m["by"], s.me, v, n) for n, x in enumerate(m["body"])], H(m["a"], m["pub"]), m["pub"]))
        s.form(got)
        run = max(got, key=lambda g: sum(g[2] == x[2] for x in got)) if s.keeps("one attempt and public part") else got[0]
        got = [g[:2] for g in got if g[2] == run[2] or not s.keeps("one attempt and public part")]
        if src["four"]:
            copies, l, old = {}, place(s, s.desc, s.me), sorted(src["vk"])
            for i, pts in got:
                for n, kh in enumerate((k, h) for k in range(4) if k != l for h in old if h != i):
                    copies.setdefault(kh, []).append((i, pts[n * D:n * D + D]))
            count = lambda c, x: len({i for i, y in c if y == x} if s.keeps("copies of distinct lines") else [i for i, y in c if y == x])
            true = {kh: next((x for _, x in c if count(c, x) >= (2 if s.keeps("two equal copies") else 1)), None) for kh, c in copies.items()}
            s.form(len(true) == 12 and all(true.values()))
            val = {sorted(s.desc["ek"])[k]: [sum(true[k, h][i] for h in old) for i in range(D)] for k in range(4) if k != l}      # value k is stored under the line that lacks it
        else:
            pts, f = dict(got) if points is None or s.keeps("points of the source") else {points[i]: x for i, x in got}, src["f"]
            need = 2 * f + 1 if s.keeps("count of gifts") else f + 1
            need -= 0 if s.keeps("gifts of distinct lines") else len(got) - len(pts)
            on = set(pts)
            for i in range(D):
                on &= set(decode({h: pts[h][i] for h in pts}, f, need) or ()) if s.keeps("gifts fit") and len(pts) > f else set(pts)
            s.form(len(on) >= max(need, 1))
            val = [at({h: pts[h][i] for h in sorted(on)[:f + 1]}, 0) for i in range(D)]
        s.got[value], s.four = (val, run[3]), src["four"]
        if s.corrupt:
            see(s.net, val)
        return True

    @step("commits")
    def store(s, commits):
        s.form("key" in s.got and "share" not in s.d)
        d, dl = s.desc, H(s.desc)
        name = H("kd", dl, s.d["list"], d["t"])
        by = {c["by"] for c in commits if c["by"] in d["vk"] and s.net.valid(d["vk"][c["by"]], c["sig"], "commit", dl, s.d["list"])}
        s.need(commits_of_one_list=len(by) > (d["N"] + d["f"]) // 2, holds_its_bytes=s.d["holds"], one_name=s.d["place"].get("name") in (None, name),
               values_before_the_echo=set(s.got) == set(d["values"]))
        s.rec = s.d["rec"] = dict(digest=name, N=d["N"], f=d["f"], vk=d["vk"], t=d["t"], order=d["order"], version=d["version"], desc=dl, four=s.four, listed=d["values"])
        s.d.update(share=s.got.pop("key")[0], moved=s.got), s.d["place"].update(name=name)
        return dict(by=s.me, name=name, sig=s.net.sign(s.sk, "stored", dl, name))

    def start(s, mu):
        s.may(mu), s.form(s.corrupt or s.d.get("holds", True))      # a place forms no seed without its bytes
        s.need(no_attempt_on_a_listed_message=mu not in s.rec.get("listed", ()))

    @step("mu")
    def open_moved(s, mu):
        s.live(), s.form(mu in s.d.get("moved", ()))
        s.need(approval_at_a_new_place=mu in s.ok)
        return dict(s.send(("moved", mu), s.d["moved"][mu][0]), pub=s.d["moved"][mu][1])

    def wipe(s):
        s.d.clear()
        s.d.update(erased=True, sk=b"", dk=b"", own=b"", seeds={}, pairs={})

    @step("trigger")
    def erase(s, trigger):
        s.live(), s.form(whole(s.net, trigger, s.rec) and trigger["desc"]["order"] > s.rec["order"])
        s.wipe()
        return True

    def chi(s, prover, w): return [[draw(s.net, s.d["seeds"][prover], s.rec["digest"], n, w, i) for i in range(D)] for n in ("chi", "K")]

    @step("prover", "w")
    def key_tags(s, prover, w):
        s.live(), s.form(len({s.me, prover, w}) == 3)
        return [c * x + k + draw(s.net, s.d["pairs"][prover], s.rec["digest"], "tags", s.me, w, i) for i, (c, k, x) in enumerate(zip(*s.chi(prover, w), s.d["share"][w]))]

    @step("prover", "piece", "tag")
    def check_piece(s, prover, piece, tag):
        s.form(all((c * x + k - u) % P == 0 for c, k, x, u in zip(*s.chi(prover, s.me), piece, tag, strict=True)))
        return True


def place(p, desc, j): return sorted(desc["ek"]).index(j) if forms(p, "place of a line") else j      # the number 0 to 3 of a newcomer, or its point
def gift(p, *m): return ("gift", *m) if forms(p, "masked points signed") else ("gift", *m[:-1])


def whole(net, tr, rec):
    """The second form of trigger: all new places on one name, and f + 1 dealers of the committee rec."""
    d, dl = tr["desc"], H(tr["desc"])
    return ({a["by"] for a in tr["acks"] if a["by"] in d["vk"] and net.valid(d["vk"][a["by"]], a["sig"], "stored", dl, tr["name"])} == set(d["vk"]) and d["t"] == rec["t"]
            and len({x["by"] for x in tr["dealers"] if x["by"] in rec["vk"] and net.valid(rec["vk"][x["by"]], x["sig"], "dealt", dl)}) > rec["f"])


def rec(K): return next((p.rec for p in K.values() if p.rec), None)
def good(K): return [j for j in K if not K[j].corrupt]


def born(net, K, N=None, f=None, bad=(), values=("key",), S=None, cls=None, **change):
    """New places with fresh keys, their description and the ideal part A."""
    r = rec(K)
    N, f = N or r["N"], f or r["f"]
    ks = keys(net, N, f)
    desc = dict(order=r["order"] + 1, N=N, f=f, vk={j: x[1] for j, x in ks["sig"].items()}, ek={j: x[1] for j, x in ks["kem"].items()}, t=r["t"], source=r["digest"], values=list(values), version=1) | change
    return again(net, K, ks, desc, bad, cls or type(K[1])), desc


def again(net, K, ks, desc, bad, cls):
    """Part A on these keys, which a retry on the same places runs anew."""
    r, S = rec(K), seeds(net, desc["N"], desc["f"], rec(K)["four"])
    if not forms(K[1], "new seeds"):
        S["seeds"] = net.true[r["digest"]][0]
    net.true[H("kd", H(desc), S["name"], desc["t"])] = S["seeds"], desc["N"]
    new = {j: cls(net, dict(disk(ks, S, j, r["four"]), list=S["name"], holds=True, place=ks["place"][j]), j in bad) for j in ks["sig"]}
    [fall(net, new[j].d) for j in bad]
    for p in new.values():
        p.keys = ks
    return new


def gifts(K, desc, j, value="key", who=None, R=None, a=None, **m):
    each = (lambda i: dict(a=a, cookies=R["cookies"][i], pub=[R["runs"][a]["w"], R["runs"][a]["psi"]])) if R else None
    return list(ask(K, "give", who, each, desc=desc, j=j, value=value, **m).values())


def move(K, new, desc, who=None, to=None, lie=None, R=None, a=None, only=None):
    """A run with all approvals. Gives the trigger, if all new places store on one name."""
    ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
    for j in to or new:
        for v in only or desc["values"]:
            items = gifts(K, desc, j, v, who, R if v != "key" else None, a)
            new[j].take(value=v, items=lie(j, items) if lie else items)
    return close(K, new, desc)


def close(K, new, desc):
    acks = list(ask(new, "store", commits=list(ask(new, "commit").values())).values())
    return len(acks) == len(new) and dict(desc=desc, name=acks[0]["name"], acks=acks, dealers=list(ask(K, "dealt", desc=desc).values()))


def moved(new, mu, f, who=None, need=None):
    """The signature that a coordinator forms from the answers of new places alone."""
    got = ask(new, "open_moved", who, mu=mu)
    for pub in {H(x["pub"]): x["pub"] for x in got.values() if x["pub"]}.values():
        if verify(new[1].net, rec(new)["t"], mu, sg := finish(dict(runs={0: dict(w=pub[0], psi=pub[1])}), 0, got, f, need)):
            return sg


def true(net, K):
    """The honest places hold true shares of the key of their record."""
    k, g = rec(K) and net.keys.get(rec(K)["t"]), good(K)
    if not k or not all("share" in K[j].d for j in g):
        return False
    if rec(K)["four"]:
        one = {h: {tuple(map(int, K[j].d["share"][h])) for j in g if j != h} for h in range(1, 5)}
        return all(len(x) == 1 for x in one.values()) and all(sum(next(iter(x))[i] for x in one.values()) % P == k[i] for i in range(D))
    return all(fits({0: k[i]} | {j: K[j].d["share"][i] for j in g}, rec(K)["f"]) for i in range(D))


def false(net, K, j): return "share" in K[j].d and not true(net, K)
def first(net, f=1, four=False, bad=None, cls=Mover, k=None): return committee(net, 3 * f + 1, f, range(1, f + 1) if bad is None else bad, k, cls=cls, four=four)
def outsiders(net, f, four=False, cls=Mover): return first(net, f, four, range(1, 3 * f + 2), cls, key(net, "outsiders"))      # places of the adversary, with a key of their own
def the_key(net, K): return all_known(net, net.keys[rec(K)["t"]])
def approve(K, mu): [p.approve(mu) for p in K.values()]
def run_ahead(K, mu, **m): return [p.early.add(mu) for p in K.values()] and ahead(K, mu, **m)


def forged(p, desc, j, pts, by=None, source=None):
    """An item that a cheater makes, under its own name or another."""
    ss_ct = p.net.encaps(desc["ek"][j], p.fresh())
    by, src = by or p.me, source or p.rec["digest"]
    body = [Q(x) + draw(p.net, ss_ct[1], "pad", H(desc), by, j, "key" if forms(p, "value in the pad") else 0, n) for n, x in enumerate(pts)]
    return dict(by=by, source=src, a=None, pub=None, ct=ss_ct[0], body=body, sig=p.net.sign(p.sk, *gift(p, src, H(desc), j, "key", None, None, ss_ct[0], body)))
