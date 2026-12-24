"""Table A of proofs/seed-engine-dealt.md and Table A of proofs/wedge-dealing.md: profiles, runs for pair keys, set-ups of groups, dealers and the store."""
from itertools import combinations

from _dealt_inputs_values import P
from _inputs_kit import H, Party, Refused, step, xor


def profile(keys, f, g, **more):
    """The rules are named by words, so that a play can hand all callers a profile that breaks one."""
    return dict(dict(holders=tuple(keys), f=f, g=g, two=False, spares=4, sub="next", maker="outside", size=f, levels=True, member=True, outsiders=False, prog="plain"), **more)


def subtract(pr, targets, dealer, start):
    """The parties that subtract: M - f - 2 in turn from 'start', with one further party in the place of a dealer among them."""
    n, s = len(targets), len(targets) - pr["f"] - 2 - (pr["sub"] == "short")
    turn = [targets[(start + i) % n] for i in range(n)]
    return tuple(turn[s] if p == dealer and pr["sub"] != "dealer" else p for p in turn[:max(s, 0)])


def the_set(pr): return tuple(range(1, pr["size"] + 1))
def maker(pr, targets): return next((p for p in targets if (p in the_set(pr)) == (pr["maker"] == "inside")), None)


def roles(pr, G):
    """Maker and next holder of a group."""
    i = sum(G) % len(G)
    return (G[i], G[(i + 1) % len(G)]) if pr["member"] else (G[i], next(p for p in range(len(pr["holders"])) if p not in G))


def name_of(*fields): return H("name", *fields)


def forms(net, rule):
    """A rule on how all parties form a value, which corrupt parties follow too."""
    net.met.add(rule)
    return rule not in net.drop


def lists(got, pr):
    """A set-up lists the holders of the key. A run lists them at their numbers, and may list more parties."""
    return got["holders"] == pr["holders"] if "g" in got else got["members"][:len(pr["holders"])] == pr["holders"]


class Holder(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.sk, s.pk = net.pair("kem")
        if corrupt:
            net.tell(s.sk)
        s.profiles, s.lists, s.dealers, s.admitted, s.named, s.runs, s.setups, s.keys = [], [], [], set(), {}, {}, {}, {}
        s.restart()

    def restart(s): s.nonce = s.joined = None

    def take(s, pr):
        """The caller sets a profile."""
        N, f, all_ = len(pr["holders"]), pr["f"], tuple(range(len(pr["holders"])))
        try:
            s.need(holders_twice=len(set(pr["holders"])) == N, majority=f >= 1 and N >= 2 * f + 1, group_size=2 <= pr["g"] <= N - f,
                   subtract_rule=all(len(set(U)) == N - f - 2 and p not in U for p in all_ for t in all_ for U in [subtract(pr, all_, p, t)]),
                   maker_outside=maker(pr, all_) not in the_set(pr), set_size=pr["size"] == f, forms=pr["levels"],
                   members=all(set(roles(pr, G)) <= set(G) for G in combinations(all_, max(pr["g"], 2))))
        except Refused as e:
            return s.net.refused.append((s.name, "take", e.args[0]))
        s.profiles.append(pr)
        s.lists.append(pr["holders"])
        return True

    def under(s, name):
        """The origin of the pair keys under a set-up or run."""
        got = s.setups.get(name) or s.runs[name]
        return s.runs[got["run"]]["origin"] if got.get("run") in s.runs else got["origin"]

    def admit(s, use, name, origin, pr, run=None):
        """The caller admits a stored set-up or run for a key or a profile, by its origin and that of its run."""
        got = s.setups.get(name) or s.runs.get(name)
        if got and (got["origin"] == origin or not s.keeps("origin")) and (got["origin"] != "own" or lists(got, pr) or not s.keeps("admitted list")):
            if got["origin"] != "own" or s.under(name) == (run or origin) or not s.keeps("origin of the run"):
                s.admitted.add((use, name))

    def draw(s, *use):
        s.nonce = s.net.out(s.fresh(64)), use
        return s.nonce[0]

    def spend(s, salts, me, use, own, gone):
        s.need(**{own: s.nonce is not None and s.nonce[1] == use and me < len(salts) and salts[me] == s.nonce[0]})
        if s.keeps(gone):
            s.nonce = None

    @step("members")
    def run_salt(s, members): return s.draw("run")

    @step("members", "salts")
    def run(s, members, salts):
        """The run for pair keys, as one ideal step of the base."""
        s.need(run_list=tuple(members) in s.lists)
        me = members.index(s.pk)
        s.spend(salts, me, ("run",), "run salt", "run salt")
        name = name_of("run", members, salts)
        s.runs.setdefault(name, dict(members=tuple(members), origin="own", keys={j: s.net.link(s.sk, k, name) for j, k in enumerate(members) if j != me}))
        return name

    def pick(s, pr):
        s.need(profile_set=pr in s.profiles)
        if s.pk not in pr["holders"]:
            raise Refused("stranger")
        return pr["holders"].index(s.pk)

    @step("pr", "run")
    def setup_salt(s, pr, run):
        """The caller has named the run with its origin."""
        s.pick(pr)
        if run not in s.runs:
            raise Refused("not held")
        s.need(named_run=s.named.get(run) == s.runs[run]["origin"])
        return s.draw("setup", pr["holders"], pr["g"], run)

    @step("pr", "holders", "f", "g", "run", "salts")
    def setup_join(s, pr, holders, f, g, run, salts):
        s.pick(pr)
        if run not in s.runs or s.pk not in holders:
            raise Refused("not held")
        got, me = s.runs[run], holders.index(s.pk)
        s.need(setup_holders=holders == pr["holders"], setup_f=f == pr["f"], setup_g=g == pr["g"], run_lists_holders=got["members"][:len(holders)] == holders)
        s.spend(salts, me, ("setup", pr["holders"], pr["g"], run), "setup salt", "setup salt spent")
        name = name_of("setup", holders, f, g if forms(s.net, "g in name") else 0, run if forms(s.net, "run in name") else 0, salts)
        o = s.joined = dict(name=name, holders=holders, f=f, g=g, run=run, me=me, pair=got["keys"], keys={}, stage=1, rule=dict(pr, holders=holders), origin="own")
        sent = {}
        for G in combinations(range(len(holders)), g):
            a, b = roles(o["rule"], G)
            if me in (a, b):
                o["keys"][G] = k = s.net.F(o["pair"][a + b - me], "key", name, G if forms(s.net, "group in key") else 0)
                for v in G if me == a else ():
                    if v not in (a, b):
                        sent[G, v] = s.net.cover(s.pad(o, G, a, v), k)
        return s.net.out(dict(name=name, sent=sent))

    def pad(s, o, G, a, v): return s.net.F(o["pair"][a + v - o["me"]], "send", o["name"], G if forms(s.net, "group in send") else 0, (a, v) if forms(s.net, "ends in send") else 0)

    def both(s, o, a, v):
        ends = (a, v) if forms(s.net, "ends in setup echo") else 0
        return s.net.F(o["pair"][a + v - o["me"]], "setup echo", o["name"], ends, H([(G, H(k, o["name"], G)) for G, k in sorted(o["keys"].items()) if a in G and v in G]))

    @step("sent")
    def setup_keys(s, sent):
        o = s.joined
        if not o:
            raise Refused("no run")
        want = {G for G in combinations(range(len(o["holders"])), o["g"]) if o["me"] in G and o["me"] not in roles(o["rule"], G)}
        s.stop_unless(setup_once=o["stage"] == 1, setup_count=set(sent) == want)
        o["stage"] = 2
        for G, x in sent.items():
            o["keys"][G] = xor(x, s.pad(o, G, roles(o["rule"], G)[0], o["me"]))
        return s.net.out({v: s.both(o, o["me"], v) for v in o["pair"] if v < len(o["holders"])})

    @step("macs")
    def setup_store(s, macs):
        o = s.joined
        if not o or o["stage"] != 2:
            raise Refused("no run")
        s.stop_unless(setup_macs=all(macs.get(v) == s.both(o, v, o["me"]) for v in range(len(o["holders"])) if v != o["me"]))
        s.joined = None
        return s.file(s.setups, o["name"], o)

    def stop_unless(s, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.joined = None
            raise

    def file(s, shelf, name, what):
        s.need(never_replaced=name not in shelf)
        shelf[name] = what
        return name

    def from_link(s, link, said): return link if forms(s.net, "dealer from link") else said

    @step("link", "dealer", "pr", "holders", "f", "g", "salt", "name?", "pair", "keys")
    def take_setup(s, link, dealer, pr, holders, f, g, salt, pair, keys, name=None):
        """Dealt keys of pairs and groups. The field 'link' is set by the private link on which the string came."""
        me, d = s.pick(pr), s.from_link(link, dealer)
        s.need(dealt_terms=(holders, f, g) == (pr["holders"], pr["f"], pr["g"]))
        name = name_of("dealt", d, holders, f, g, salt) if forms(s.net, "dealt name") else name
        s.file(s.setups, name, dict(name=name, holders=holders, f=f, g=g, run=name, me=me, pair=pair, keys=keys, origin=d))
        if g == 2:
            s.runs[name] = dict(members=holders, origin=d, keys=pair)
        return name

    @step("link", "dealer", "pr", "setup", "salt", "public", "kid?", "points", "tag")
    def take_key(s, link, dealer, pr, setup, salt, public, points, tag, kid=None):
        s.pick(pr)
        d = s.from_link(link, dealer)
        s.need(named_dealer=d in s.dealers)
        kid = name_of("dealt key", d, pr, public, salt) if forms(s.net, "dealt kid") else kid
        lift = lambda x: s.net.private.get(x, x)
        s.file(s.keys, kid, dict(pr=pr, public=public, points={k: lift(v) for k, v in points.items()}, tag=lift(tag), origin=d))
        return kid

    @step("kid")
    def report(s, kid):
        if kid not in s.keys:
            raise Refused("not held")
        k = s.keys[kid]
        used = sorted(n for u, n in s.admitted if u == kid)
        return dict(kid=kid, public=k["public"], pr=k["pr"], origin=k["origin"], groups=[(s.setups.get(n) or s.runs[n])["origin"] for n in used], runs=[s.under(n) for n in used], by=s.pk)


class Publisher(Party):
    def __init__(s, net, pr, origin, groups):
        super().__init__(net, "publisher")
        s.pr, s.origin, s.groups = pr, origin, groups

    @step("reports")
    def publish(s, reports):
        """Each report comes on the authentic link of the holder that its field 'by' names."""
        s.need(all_report=[r["by"] for r in reports] == list(s.pr["holders"]), one_key=len({(r["kid"], r["public"]) for r in reports}) == 1,
               report_profile=all(r["pr"] == s.pr for r in reports), report_origin=all(r["origin"] == s.origin for r in reports),
               origin_of_groups=all(o == s.groups for r in reports for o in r["groups"]),
               run_in_reports=all(o == s.groups or a != "own" for r in reports for a, o in zip(r["groups"], r["runs"])))
        return reports[0]["public"]


class Dealer(Party):
    """A dealer of keys. Strings on private links are handles, which only the holder at the end of the link opens."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.id = H("dealer", name)
        net.private = getattr(net, "private", {})

    def setup(s, pr, salt=None):
        N, root, salt = len(pr["holders"]), s.fresh(), salt or s.net.out(s.fresh(64))
        name = name_of("dealt", s.id, pr["holders"], pr["f"], pr["g"], salt)
        key = lambda G: s.net.F(root, "dealt", G)
        return name, [dict(link=s.id, dealer=s.id, pr=pr, holders=pr["holders"], f=pr["f"], g=pr["g"], salt=salt, name=name, pair={l: key(tuple(sorted((j, l)))) for l in range(N) if l != j},
                           keys={G: key(G) for G in combinations(range(N), pr["g"]) if j in G}) for j in range(N)]

    def key(s, pr, setup, corrupt=(), salt=None):
        """Gives the secret, kid and one string for each holder. The strings toward corrupt holders join the view."""
        N, root, salt = len(pr["holders"]), s.fresh(), salt or s.net.out(s.fresh(64))
        val = lambda *a: s.net.value(root, *a)
        s1, s2, rho, K = val("s1"), val("s2"), s.net.out(val("rho")), [val("K", v) for v in range(N)]
        public = rho, s.net.out(s1 * rho + s2)
        vals = dict(s1=s1, s2=s2, **{"K%d" % v: K[v] for v in range(N)}, **{"sig%d" % v: K[v] * s2 for v in range(N)})
        kid, out = name_of("dealt key", s.id, pr, public, salt), []
        for j in range(N):
            pts = {k: x + sum(val("poly", k, i) * pow(j + 1, i, P) for i in range(1, pr["f"] + 1)) for k, x in vals.items()}
            if j in corrupt:
                s.net.out([pts, K[j]] + ([] if s.keeps("tag key to its owner") else K))
            hide = lambda x: s.net.private.setdefault(h := H("handle", root, j, len(s.net.private)), x) and h
            out.append(dict(link=s.id, dealer=s.id, pr=pr, setup=setup, salt=salt, public=public, kid=kid, points={k: hide(x) for k, x in pts.items()}, tag=hide(K[j])))
        return dict(vals, kid=kid), out
