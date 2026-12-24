"""Plays of a lying coordinator on lists, votes and disputes (Table C), for tables_robust_inputs.py."""
from _robust_inputs_plays import *


def ballots(g, v, word, d, who=None): return {c: {l: g.P[c].ballot(dict(kid=g.kid, su=dict.fromkeys(g.P, g.runs[0])), c, l, word, d) for l in g.good} for c in who or g.C if g.runs[0] in g.P[c].runs}
def cheats(g, v, stage, who=None): return ballots(g, v, "burn", g.code.named_by(v, stage), who)
def fresh(g, a, kit, S, msg=b"m"): return dict(g.coin(g.view(a, kit, S, msg), [Lin(int(g.net.rng.integers(PRIME)))]), a=a, k=kit)
def zero(g, v, through): return g.A.poly("N", v["S"], {0: [Lin()], **{l: g.A.on("N", v["S"], v["P"], l) for l in through}})


def burn(g, v, stage, who, votes=None, more=()):
    """These parties burn, members first, and each opens if it can."""
    x = dict(votes if votes is not None else cheats(g, v, stage))
    for j in sorted(who, key=lambda j: j not in v["S"]):
        y = each(g, "d_1", [j], view=g.given(v, *more)) if stage == 2 else each(g, "e_1", [j], view=g.given(v, *more), P=v["P"], votes=g.votes(x)(j))
        x.update(y)
    return g.ask("de"[stage - 2] + "_2", who, lambda j: dict(d1=v["d1"], votes=g.votes(x)(j)), need=False), x


def second(g, v, B, who):
    x = {**ballots(g, v, "pass", H(g.code.d3(v), g.A.enc(B))), **each(g, "e_3", who, d1=v["d1"], B=B)}
    return g.ask("e_4", who, lambda j: dict(d1=v["d1"], votes=g.votes(x)(j)), need=False)


def views(net, how):
    """Two classes hold two coins, and both open their points of the number."""
    g = group(net, 6) if how == "six" else group(net)
    if None in [p.prof for p in g.P.values()]:
        return False
    v = g.view(a := g.item("attempt"), g.item("kit"), g.C + g.good[:3], b"m")
    g.listing(v)
    v, w, odd = dict(g.coin(v, [Lin(1)]), a=a), dict(g.coin(v, [Lin(2)]), a=a), [g.good[2], g.good[-1]]
    of = lambda j: w if j in odd else v
    g.ask("number", v["S"], lambda j: dict(d1=v["d1"], star=of(j)["star"]), need=False)
    if how == "twice":
        burn(g, v, 2, g.good[:2] + g.good[3:]), burn(g, w, 2, g.good[2:])
    else:
        x = g.ask("d_1", g.good, lambda j: dict(view=g.given(of(j))), need=False)
        g.ask("d_2", g.good, lambda j: dict(d1=v["d1"], votes=g.votes({**x, **cheats(g, of(j), 2)})(j)), need=False)
    return gap(g, v, w)


def sets_apart(net):
    g = group(net, 9)
    if None in [p.prof for p in g.P.values()]:
        return False
    g.go(g.start(kap=2))
    a = g.item("attempt")
    return all(signs(g, a, 1, m, g.C + S) for m, S in ((b"a", g.good[:3]), (b"b", g.good[3:6]))) and net.fixes()


def relisted(net, how):
    """Honest parties burn a list that never ran and show the blinds. The attempt is listed again."""
    g = group(net)
    a = g.item("attempt")
    burn(g, fresh(g, a, g.item("kit", 1), g.C + g.good[:3]), 2, g.good[-2:] if how == "others" else g.good[:3])
    return refused(g, signs(g, a, 0))


def late_burn(net, how):
    """The blinds show beside a Release on a refusal."""
    g = group(net, more=int(how == "stranger"))
    v, rest = signs(g, bit=0, **(dict(stop=1) if how in ("burn first", "spent") else {})), g.good[3:]
    if how in ("members", "burn first", "spent"):
        burn(g, v, 2, g.good)
    if how == "spent":
        each(g, "spend", g.good, items=[v["att"], v["kit"]])
    if how in ("burn first", "spent"):
        g.ask("release", v["S"], lambda j: dict(d1=v["d1"], key=v["keys"][j], P=v["P"]), need=False)
    if how == "other list":
        burn(g, fresh(g, v["a"], g.item("kit", 1), v["S"]), 2, g.good)
    if how in ("unburnt", "repeat", "stranger", "mirror"):
        x = burn(g, v, 2, rest, cheats(g, v, 2, g.C + [8] * (how == "stranger")))[1]
        for j in g.good:
            got = g.votes(x)(j) * (1 + (how == "repeat")) + (list(x.get(j, {}).items()) if how == "mirror" else [])
            each(g, "d_2", [j], d1=v["d1"], votes=got)
    return refused(g, v)


def other_coin(net, twice=False):
    """After Number on the true coin all burn on another one, which may have come in a second Number."""
    g = group(net)
    v = signs(g, stop=1)
    w = dict(g.coin(v, [Lin(5)]))
    twice and each(g, "number", v["S"], d1=v["d1"], star=w["star"])
    burn(g, w, 2, g.good)
    return gap(g, v, w)


def false_number(net, how):
    g = group(net)
    v = signs(g, bit=0, stop=1)
    P = lambda j: zero(g, v, g.C if how == "all" else [j, g.C[j == g.C[0]]]) if how != "long" else [[Lin()]] + [g.A.on("N", v["S"], v["P"], l) for l in v["S"]]
    g.ask("release", v["S"], lambda j: dict(d1=v["d1"], key=v["keys"][j], P=P(j)), need=False)
    return refused(g, v)


def cells(g, v, i, value=None, long=False):
    pts = {l: [g.P[l].items[v["kit"]]["cell"][i]] for l in g.P if l <= g.N}
    pts = {l: g.net.read(x) for l, x in pts.items()}
    if long:
        return [[Lin(value)]] + [pts[l] for l in v["S"] + [l for l in pts if l not in v["S"]]]
    return g.A.poly("B", v["S"], {l: pts[l] for l in (1, 2, 3)} if value is None else {0: [Lin(value)], 1: pts[1], 3: pts[3]})


def bent(net, how):
    """One member releases on a polynomial that is bent through its point, and all others burn on it."""
    g = group(net)
    v = signs(g, bit=0, stop=1)
    w = dict(v, P=zero(g, v, [1, 3]))
    each(g, "release", [3], d1=v["d1"], key=v["keys"][3], P=w["P"])
    return len(burn(g, w, 3, g.good)[0]) > 0 and bool(second(g, w, cells(g, v, 1), g.good)) and refused(g, v)


def one_on(g, v, i): return g.A.poly("B", v["S"], {0: [Lin(1)], **{c: [g.net.read(g.P[c].items[v["kit"]]["cell"][i])] for c in g.C}})


def other_cell(net, how):
    """Members release on a polynomial that is bent through their points and names another cell. Its bit shows in (E2), or by the test in (E3)."""
    g, out = group(net), []
    g.go(g.start("kits", bits=[(0, 1), (0, 0)]))
    for kit in list(g.stock["kit"]):
        v = signs(g, kit=kit, stop=1)
        who = [3, 4] if how == "E2" else [3]
        w = dict(v, P=zero(g, v, who + g.C[:2 - len(who)]))
        g.ask("release", who, lambda j: dict(d1=v["d1"], key=v["keys"][j], P=w["P"]), need=False), burn(g, w, 3, who)
        out.append(net.knows(g.A.slot(kit["c"], ("cell", kit["name"][1], 1)), False) if how == "E2" else each(g, "e_3", who, d1=v["d1"], B=one_on(g, v, 1)))
    return all(out) if how == "E2" else bool(out[0]) and not out[1]


def smuggled(net):
    """The view of (D1) carries two more fields, and the steps (E3) and (E4) follow with no list."""
    g = group(net)
    v = dict(fresh(g, g.item("attempt"), g.item("kit"), g.C + g.good[:3]), P=[[Lin()]] * 3, asked=True)
    burn(g, v, 2, g.good, more=("P", "asked"))
    Z = {j: x["z"] for j, x in second(g, v, one_on(g, v, 1), g.good).items()}
    return len(Z) > g.A.dz and bool(g.A.finish(g.pk, b"m", v["mu"], v["w"], v["e"], v["pick"], Z))


def stage3(net, how):
    g = group(net)
    v = signs(g, bit=0)
    if how != "early":
        burn(g, v, 3, g.good)
    if how in ("none", "E2"):
        how == "none" and each(g, "e_4", g.good, d1=v["d1"], votes=[])
    elif how == "early":
        second(g, v, one_on(g, v, 0), g.good)
    else:
        for _ in range(1 + (how == "twice")):
            second(g, v, cells(g, v, 0, None if how == "true" else 1, how == "long"), g.good)
    return refused(g, v)


def oracle(net, how):
    """On a list that never completes an absent party answers a right guess of the polynomial, and refuses a wrong one."""
    g, out = group(net), []
    for h, wrong in zip(g.good[-2:], (0, 1)):
        v = fresh(g, g.item("attempt"), g.item("kit"), g.C + g.good[:2] + [g.good[2] if how == "witness" else h])
        pts = {l: g.A.number(g.P[l].items[v["att"]], g.P[l].items[v["kit"]], g.P[l].keys[g.kid], g.A.c(v["pick"][0])) for l in (1, 2, 3)}
        v["P"] = [plus(x, wrong) for x in g.A.poly("N", v["S"], pts)]      # the guess
        if how == "witness":
            out.append(each(g, "e_1", [h], view=g.given(v), P=v["P"], votes=g.votes(cheats(g, v, 3))(h)))
        else:
            g.listing(v, who=[h]), each(g, "number", [h], d1=v["d1"], star=v["star"])
            out.append(each(g, "release", [h], d1=v["d1"], key=[Lin()], P=v["P"]))
    return bool(out[0]) and not out[1]


def witnesses(g, v, votes, who, more=()): return g.ask("z_2", who, lambda h: dict(view=g.given(v, *more), P=v["P"], votes=g.votes({**ballots(g, v, "open", g.code.opened(v)), **votes})(h)), need=False)


def long_release(net, how):
    g = group(net)
    rest, other = g.good[3:], g.item("attempt")
    if how == "no list":
        a, kit = g.item("attempt"), g.item("kit")
        for who in (g.good[:2], rest):
            witnesses(g, dict(fresh(g, a, kit, g.C + [j for j in g.good if j not in who][:3]), P=[[Lin()]] * 3), {}, who)
        return net.fixes()
    v = signs(g, bit=int(how not in ("unshown", "word", "unreleased")), **(dict(stop=1) if how == "unreleased" else {}))
    if how == "unreleased":
        each(g, "release", [3], d1=v["d1"], key=v["keys"][3], P=v["P"]), burn(g, v, 3, g.good)
        witnesses(g, v, each(g, "z_1", [4, 5], d1=v["d1"], key=[Lin()]), rest)
        return refused(g, v)
    keys = g.keys(v["three"], v["S"])
    votes = burn(g, v, 3, g.good[:3])[1] if how == "word" else g.ask("z_1", g.good[:3], lambda j: dict(d1=v["d1"], key=keys[j]), need=False)
    if how in ("unshown", "word"):
        witnesses(g, v, votes, rest)
        return refused(g, v)
    if how == "coin":
        witnesses(g, g.coin(v, [Lin(3)]), votes, rest)
    if how == "c":
        witnesses(g, dict(v, c=7), votes, rest, ("c",))
    if how == "d_a":
        witnesses(g, dict(v, att=other["name"], da=H("attempt", v["att"], v["w"])), votes, rest, ("da",)), signs(g, other, msg=b"next")
    if how in ("listed", "twice", "members"):
        how == "listed" and g.listing(g.view(v["a"], g.item("kit"), g.C + g.good[2:], b"x"))
        witnesses(g, v, votes, g.good), witnesses(g, g.coin(v, [Lin(3)]), votes, g.good), signs(g, v["a"], msg=b"y", S=g.C + g.good[2:])
    return net.fixes()


def listed_twice(net):
    g = group(net)
    v = signs(g)
    return bool(signs(g, v["a"], msg=b"other")) and net.fixes()


def small_sets(net, how):
    """Two lists on one attempt and kit, each with one honest signer."""
    g, got = group(net, more=2 * (how == "strangers")), []
    a, kit = g.item("attempt"), g.item("kit")
    for h in g.good[:2]:
        v = g.view(a, kit, g.C + [h] + [8, 9] * (how == "strangers"), b"m")
        if not g.listing(v, who=[h]):
            return False
        got.append(dict(g.coin(v, net.read(g.P[h].items[v["att"]]["coin"])), a=a))
        each(g, "number", [h], d1=v["d1"], star=got[-1]["star"])
    return gap(g, *got)


def unapproved(net):
    g = group(net)
    for p in g.P.values():
        p.approved = type("no", (set,), dict(__ior__=lambda s, o: s))()
    v = signs(g)
    return bool(v) and bool(g.A.finish(g.pk, b"m", v["mu"], v["w"], v["e"], v["pick"], g.unlock(v, "lock", g.code.d3(v), v["three"], g.keys(v["three"], v["S"]))))


def other_kid(net):
    """Items of one key are listed under another. The response under the second key opens, on a number whose u belongs to the first."""
    g = group(net)
    a, kit, pts = g.item("attempt"), g.item("kit", 1), g.A.keygen()[1]
    for j, p in g.P.items():
        p.hold(b"other", g.pk, pts[j]), p.admit(b"other", g.runs[0]), net.show(pts[j] if p.corrupt else 0)
    u = net.val(g.A.at("", {l: g.P[l].items[a["name"]]["u"] for l in g.good}, 0))[0]
    v = signs(g, a, kit=kit, kid=b"other", turns=H("turns", b"other"))
    return bool(v) and len(v["three"]) == g.T and u != true_u(g, a["c"], a["name"][1]) and refused(g, v)


def other_kind(net, how):
    """An attempt stands in the place of the kit, or a kit in the place of the attempt."""
    g = group(net)
    a, x = g.item("attempt"), g.item(how)
    return bool(signs(g, a, kit=x) if how == "attempt" else signs(g, dict(a, name=x["name"])))


def split_coin(net, late=False):
    """The true coin comes back in two pieces. The test on the coin reads their sum, and Pick reads the pieces. Or a second w* follows the coin. A search makes 64 divide the challenge."""
    g = group(net)
    a, kit = g.item("attempt"), g.item("kit", 1)
    v = g.view(a, kit, g.C + g.good[:3], b"m")
    k = g.A.flat(g.A.add("K", g.listing(v).values()))
    true, pieces = g.A.c(g.coin(v, k)["pick"][0]), ([k[0] - i, Lin(i)] for i in range(1, 5000))
    if late:
        v["w"] = next(x for x in (H("mine", i) for i in range(5000)) if g.A.c(g.A.pick(g.pk, v["mu"], x, k, v["d1"])[0]) % 64 == 0)
        each(g, "take_w", v["S"], item=v["att"], w=v["w"])
    v.update(g.coin(v, k if late else next(x for x in pieces if g.A.c(g.coin(v, x)["pick"][0]) % 64 == 0)), a=a)
    two = each(g, "number", v["S"], d1=v["d1"], star=v["star"])
    if len(two) < g.T:
        return False
    keys = g.keys(two, v["S"])
    P = g.A.poly("N", v["S"], g.unlock(v, "wrap", g.code.d2(v), two, keys))
    three = g.ask("release", v["S"], lambda j: dict(d1=v["d1"], key=keys[j], P=P), need=False)
    return len(three) == g.T and g.A.c(v["pick"][0]) != true and g.A.c(v["pick"][0]) % 64 == 0 and refused(g, v)


def odd_rows(net, how):
    """P or B with a longer first row, or a view with the coin in two pieces at the witnesses, beside a refusal."""
    g = group(net)
    v = signs(g, bit=0, stop=1)
    wide = lambda P: [P[0] + [Lin()]] + P[1:]
    w = dict(v, P=wide(v["P"])) if how == "P" else v
    g.ask("release", v["S"], lambda j: dict(d1=v["d1"], key=v["keys"][j], P=w["P"]), need=False)
    if how == "view":
        burn(g, g.coin(v, [v["star"][0] - 5, Lin(5)]), 2, g.good)
    else:
        burn(g, w, 3, g.good), second(g, w, wide(one_on(g, v, 0)) if how == "B" else one_on(g, v, 0), g.good)
    return refused(g, v) or net.fixes()


def outside_votes(net):
    """One cheater lies outside S. One member releases, and the others are asked to burn on its vote and those of both cheaters."""
    g = group(net)
    v = signs(g, bit=0, stop=1, S=g.C[:1] + g.good[:4])
    each(g, "release", [3], d1=v["d1"], key=v["keys"][3], P=v["P"]), burn(g, v, 3, g.good), witnesses(g, v, {}, [7])
    return refused(g, v)
