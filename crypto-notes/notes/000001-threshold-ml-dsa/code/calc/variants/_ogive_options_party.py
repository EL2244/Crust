"""The parties of ogive_options.py. Each step takes one message. base() makes a test of the built base, need() and forms() a rule of Table A or of the steps above it."""
from _ogive_options_game import *


def groups_of(r, S):
    S = sorted(S)
    return [tuple(x for x in S if x in t) for t in r["teams"]] if r["teams"] else [(S[g], S[(g + 1) % 3]) for g in range(3)]


def code(p, get, br=lambda x: x):
    """The coded half of place p, from the vectors of both own groups."""
    a, b = np.split(get(p), 2), np.split(get((p - 1) % 3), 2)
    return (br(a[0] + b[0]) - br(b[1]), br(b[1] + a[1]) - br(a[0]), br(b[0]) + br(a[1]))[p]


def add(r, groups, parts):
    if not r["teams"]:
        x = [parts[g[0]] for g in groups]
        return np.r_[x[0] + x[2], x[1] + x[2]]
    return sum(np.concatenate([parts[l] for l in g]) for g in groups)


def universe(r): return r["universe"] or tuple(range(1, r["N"] + 1))
def weights(l, u, m): return [basis(LANES, x, l, m) * (l - u) * pow(LANES[x] - u, -1, m) % m for x in range(3)]
def pads(ring, i, sd, K, size): return [ints(size, ring.mod, "pad", i, sd, j) for j in range(K)]
def carrier(G, t, k): return G[(k + t) % len(G)]


class Member(Party):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.key, s.runs, s.pools, s.blocks, s.free, s.lists, s.ok, s.file, s.files = i, None, {}, {}, {}, {}, {}, [], None, {}

    def base(s, ok):
        if not ok:
            raise Refused("base")

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def restart(s): s.runs, s.pools, s.blocks, s.free, s.lists, s.file, s.files = {}, {}, {}, {}, {}, None, {}
    def stream(s, pool, G, *label, size=32): return s.net.F(pool["k"][G], pool["pid"], G, *label, size=size)

    @step("desc")
    def take(s, desc):
        s.need(row_in_the_list=digest(desc) in s.net.rows)
        if desc["form"] == "groups":
            f, teams = desc["f"], desc["teams"]
            s.need(teams_part_1_to_N=sorted(sum(teams, ())) == list(range(1, desc["N"] + 1)), count_of_teams=len(teams) == f + 1, size_of_teams=all(len(t) > f for t in teams),
                   T_above_f=f < desc["T"], T_up_to_the_size_of_S=desc["T"] <= (f + 1)**2)
        else:
            teams = desc["teams"]
            s.base(2 <= desc["T"] <= (4 if teams else 3) and (not teams or len(teams) == 2 and sorted(sum(teams, ())) == list(range(1, desc["N"] + 1)) and min(map(len, teams)) >= 2))
        return True

    @step("gid", "S", "J", "file?", "held?", "digest?")
    def toss(s, gid, S, J, file=None, held=None, digest=None):
        r = s.key["row"]
        if held:
            s.base(file is None and held in s.files)
            file = s.files[held]
        s.base(gid == s.key["gid"] and 1 <= J <= 4096 and s.i in S and len(set(S)) == len(S) and (file is not None) == r["file"] and (not file or len(file) == s.key["ring"].size))
        inside = all(1 <= x <= r["N"] for x in S)
        if r["form"] == "groups":
            s.need(S_among_1_to_N=inside, parties_of_each_team=all(len(G) == r["f"] + 1 for G in groups_of(r, S)))
        elif r["form"] == "three":
            s.base(len(S) >= 3)
            s.need(three_among_1_to_N=inside, three_parties=len(S) == 3)
        else:
            s.base(inside and len(S) == (4 if r["teams"] else 3) and all(len(G) == 2 for G in groups_of(r, S)))
        if file:
            s.files[H(file)] = file
        name = (H(file) if s.forms("own hash of the file") or not digest else digest) if file and s.forms("file in pid") else None
        run = dict(S=tuple(sorted(S)), J=J, file=file, name=name, r=s.fresh(48))
        if file and not s.forms("the pool keeps its file"):
            s.file = file
        if r["form"] == "joint":
            run["late"] = s.fresh(48)
            run["ct"] = [H("toss", gid, run["S"], J, name, s.i, x, run[y]) for x, y in enumerate(("r", "late"))]
        s.runs[out := tuple(run.get("ct", [run["r"]]))] = run
        return out

    @step("run", "cts")
    def reveal(s, run, cts):
        s.base(s.key["row"]["form"] == "joint" and run in s.runs and cts.get(s.i) == run and "cts" not in s.runs[run])
        s.runs[run]["cts"] = cts
        return s.runs[run]["r"]

    @step("run", "strings")
    def keep(s, run, strings):
        k, x = s.key, s.runs.pop(run, None)
        s.base(x and "pid" not in x and ("cts" in x) == (k["row"]["form"] == "joint"))
        r, groups = k["row"], groups_of(k["row"], x["S"])
        s.base(sorted(strings) == sorted(set(sum(groups, ()))) and strings[s.i] == x["r"])
        if r["form"] == "joint":
            s.base(all(x["cts"][l][0] == H("toss", k["gid"], x["S"], x["J"], x["name"], l, 0, strings[l]) for l in strings))
        x.update(pid=(pid := H("pool", k["gid"], x["S"], x["J"], x["name"], x.get("cts"), strings)), toss=pid, groups=groups, next=0, lam={}, string={})
        x["own"] = [G for G in groups if s.i in G] if r["teams"] else [groups[p := [G[0] for G in groups].index(s.i)], groups[p - 1]]
        if r["form"] == "groups":
            x["k"] = {G: s.net.F(k["seeds"][groups.index(G)], "pool", pid) for G in x["own"]}
        else:
            s.base(all(sum(G) - s.i in k["pair"] for G in x["own"]))      # it refuses to read a key that it does not hold
            x["k"] = {G: s.net.F(k["pair"][sum(G) - s.i], "pool", pid) for G in x["own"]}
        if r["teams"]:
            x["share"], x["L"] = {G: k["pieces"][groups.index(G)] for G in x["own"]}, 1
        else:
            inner = set(sum(groups, ()))
            out = [u for u in range(1, r["N"] + 1) if u not in x["S"]]
            x["share"], x["L"] = {G: 3 * k["pieces"][min(inner - set(G)) - 1] + sum(k["pieces"][u - 1] for u in out) for G in x["own"]}, 3
            x["common"] = s.net.joint(tuple(k["seeds"][u - 1] for u in out), "common", pid)
        if r["form"] == "joint":
            s.runs[run] = x
            return x["late"]      # the circuit and its check are ideal, so Show follows
        s.pools[pid] = x
        return True

    @step("run", "late", "file?")
    def finish(s, run, late, file=None):
        x = s.runs.pop(run, None)
        s.base(x and "pid" in x and all(x["cts"][l][1] == H("toss", s.key["gid"], x["S"], x["J"], x["name"], l, 1, late[l]) for l in x["cts"]))
        x["toss"], s.pools[x["pid"]] = H("coins", x["pid"], late), x
        if file and not s.forms("file at Toss"):
            x["file"] = file
        return True

    def piece_of_class(s, G, u, pid, j, e):
        k = s.key
        label = [x for x, rule in ((pid, "pool in a class"), (G, "group in a class"), (j, "index in a class"), (e, "draw in a class")) if s.forms(rule)]
        return k["ring"].stream(k["sigma"][u], k["ring"].p1, k["ring"].d, "class", k["gid"], label)

    def outside(s, G): return [u for u in universe(s.key["row"]) if u not in G][:None if s.forms("all sets in a class") else 1]
    def lasting(s, u): return s.key["ring"].stream(s.key["sigma"][u], s.key["ring"].p1, s.key["ring"].d, "lasting", s.key["gid"])
    def mate(s, pool, G): return G[pool["own"][0].index(s.i) % len(G)]
    def others(s, pool): return [G for G in pool["groups"] if G not in pool["own"]]

    @step("pid", "a", "K")
    def commit(s, pid, a, K):
        k, x = s.key, s.pools.get(pid)
        s.base(x and 1 <= K <= 64 and a >= x["next"] and a + K <= x["J"])
        r, ring, x["next"], drawn = k["row"], k["ring"], a + K, []
        for j in range(a, a + K):
            drawn.append({})
            for G in x["own"]:
                cls = lambda e: sum(s.piece_of_class(G, u, pid, j, e) for u in s.outside(G)) % ring.p1 if r["packed"] else None
                drawn[-1][G] = next((y, e) for e in range(1, 1025) if (y := ring.nonce(k["pub"], x["k"][G], cls(e), x["toss"], G, j, e)))
        sd = s.net.F(k["own"], "token", k["gid"], pid, a, K, s.i, size=48)
        if r["teams"]:
            G = x["own"][0]
            parts = [np.array_split(ring.index(y[G][0][1]), len(G))[G.index(s.i)] for y in drawn]
        else:
            parts = [code(x["groups"].index(x["own"][0]), lambda g: y[x["groups"][g]][0][1], ring.index) for y in drawn]
        s.blocks[pid, a] = dict(K=K, sd=sd, cm=H("cm", k["gid"], pid, a, K, s.i, sd), drawn=drawn, stage="committed")
        out = dict(cm=s.blocks[pid, a]["cm"], parts=[(u + v) % ring.mod for u, v in zip(parts, pads(ring, s.i, sd, K, len(parts[0])))])
        if r["packed"]:
            out["numbers"] = [y[x["own"][0]][1] for y in drawn]
        if r["teams"]:
            out["links"] = {}
            for G in s.others(x):
                key, pad = s.stream(x, x["own"][0], "link", s.mate(x, G)), s.net.F(k["pair"][s.mate(x, G)], "link", s.i, pid)
                out["links"][s.mate(x, G)] = xor(key, pad)
                s.net.rule((pad,), key)
        return out

    @step("pid", "a", "K", "cms", "total", "links?", "numbers?")
    def open(s, pid, a, K, cms, total, links=None, numbers=None):
        k, x, b = s.key, s.pools.get(pid), s.blocks.pop((pid, a), None)
        s.base(x and b and b["stage"] == "committed" and b["K"] == K and cms.get(s.i) == b["cm"] and sorted(cms) == sorted(set(sum(x["groups"], ()))) and len(total) == K)
        s.base((numbers is not None) == k["row"]["packed"] and bool(links) == bool(k["row"]["teams"]) and (not x["lam"] or links == x["string"]))
        if numbers:
            s.base(sorted(numbers) == x["groups"] and all(len(v) == K for v in numbers.values()))
            s.need(range_of_numbers=all(1 <= e <= 1024 for v in numbers.values() for e in v), own_numbers=numbers[x["own"][0]] == [y[x["own"][0]][1] for y in b["drawn"]])
        if links and not x["lam"]:
            s.base(sorted(links) == s.others(x) and all(len(v) == 32 for v in links.values()))
            x["string"], x["lam"] = links, {G: xor(v, s.net.F(k["pair"][s.mate(x, G)], "link", s.mate(x, G), pid)) for G, v in links.items()}
        b.update(stage="opened", cms=cms, total=total, numbers=numbers, ct=H("content", k["gid"], pid, x["S"], a, K, cms, total, numbers if not numbers or s.forms("numbers in ct") else None))
        s.blocks[pid, a], partners = b, sorted(set(sum(x["own"], ())) - {s.i})
        gate = lambda giver, l: s.net.F(k["pair"][l], "gate", giver, b["ct"], size=48)
        return dict(sd=xors(b["sd"], *[gate(l, l) for l in partners]), gates={l: gate(s.i, l) for l in partners})

    @step("pid", "a", "K", "sds")
    def stock(s, pid, a, K, sds):
        k, x, b = s.key, s.pools.get(pid), s.blocks.pop((pid, a), None)
        s.base(x and b and b["stage"] == "opened" and b["K"] == K and sorted(sds) == sorted(b["cms"]) and all(H("cm", k["gid"], pid, a, K, l, sds[l]) == b["cms"][l] for l in sds))
        for j, w in enumerate(sums(k["row"], k["ring"], x["groups"], b["total"], sds)):
            s.free[pid, a + j] = dict(w=w, ct=b["ct"], y={G: y[0][0] for G, y in b["drawn"][j].items()}, numbers=b["numbers"] and {G: v[j] for G, v in b["numbers"].items()})
            for G, y in b["drawn"][j].items():
                if s.net.watch(G) and isinstance(k["ring"], Forms):
                    s.net.nonces[pid, a + j, G] = y[0][0] if k["row"]["packed"] else k["ring"].high(y[0][0])
        return True

    def lam(s, x, l, G): return x["lam"][G] if l == s.i else s.stream(x, G, "link", l)
    def far(s, x, rule): return [l for G in s.others(x) for l in (G if s.key["row"]["form"] != "groups" or s.forms(rule) else G[:1])]
    def near(s, G, rule): return G if s.key["row"]["form"] != "groups" or s.forms(rule) else G[:2]

    def piece(s, x, G, d1):
        parts = [s.stream(x, G, "half", d1, l) for l in s.near(G, "all halves")]
        if s.key["row"]["teams"]:
            parts += [s.net.F(s.lam(x, l, G), "across", d1) for l in s.far(x, "all across")]
        s.net.rule(parts, xors(*parts))
        return xors(*parts)

    @step("pid", "S", "approvers", "w", "places", "msg")
    def listing(s, pid, S, approvers, w, places, msg):
        k, x = s.key, s.pools.get(pid)
        r = k["row"]
        s.base(x and S == x["S"] and (x["lam"] or not r["teams"]) and len(set(approvers)) == len(approvers) == r["T"] and set(approvers) <= set(S))
        s.base(1 <= len(places) <= 64 and (1 <= w <= 8 if r["slots"] else w == 0) and len(set(places)) == len(places) and all(j in s.free and s.pools[j[0]]["S"] == S for j in places))
        if s.i in approvers and not s.corrupt:
            s.base(msg in s.ok)
            s.ok.remove(msg)
        mu = k["ring"].mu(k["pub"], msg)
        d1 = H("list", k["gid"], pid, S, approvers, w, mu, [(j, s.free[j]["ct"]) for j in places])
        s.lists[d1] = dict(pid=pid, w=w, mu=mu, places=places, held=[s.free.pop(j) for j in places], done=0, seen={})
        s.net.listed.setdefault(d1, set()).add(s.i)
        s.net.true.update({} if s.corrupt else {(d1, G): s.piece(x, G, d1) for G in x["own"]})
        out = dict(halves={G: s.stream(x, G, "half", d1, s.i) for G in x["own"]})
        if r["teams"]:
            out["across"] = {G: s.net.F(x["lam"][G], "across", d1) for G in s.others(x)}
        return out

    def coin(s, x, t, name, coin):
        s.base(sorted(coin) == sorted(x["groups"]) and all(len(v) == 32 for v in coin.values()) and (s.corrupt or coin[x["own"][0]] == s.piece(x, x["own"][0], name)))
        if len(x["own"]) == 2:
            s.need(both_own_pieces=coin[x["own"][1]] == s.piece(x, x["own"][1], name))
        t.update(coin=coin, d=H("opened", name, coin))
        s.net.coins[t["d"]] = coin
        s.net.lists[t["d"]] = (name, sum(x["groups"], ()), x["groups"], len(t["places"]))

    def pick(s, t, name, k):
        k_, home = s.key, s.pools[t["places"][k][0] if not s.key["row"]["file"] or s.forms("file of the own pool") else t["pid"]]
        return k_["ring"].pick(k_["pub"], t["mu"], t["held"][k]["w"], (t["coin"], name, k), t.get("file") or s.file or home["file"])

    @step("name", "coin", "file?")
    def score(s, name, coin, file=None):
        """The first stage of three signers under one test, as far as the picks."""
        t = s.lists.pop(name, None)
        s.base(t and s.key["row"]["form"] == "joint")
        s.coin(s.pools[t["pid"]], t, name, coin)
        if file and not s.forms("file at Toss"):
            t["file"] = file
        for k, j in enumerate(t["places"]):
            s.net.picks[name, s.i, k] = (j, s.pick(t, name, k))
        return True

    @step("W")
    def open_mask(s, W):
        k = s.key
        ring, r = k["ring"], k["row"]
        s.base(r["packed"] and s.i in W and len(set(W)) == len(W) == 2 and set(W) <= set(range(1, r["N"] + 1)))
        s.need(one_of_each_team=all(len(set(W) & set(t)) == 1 for t in r["teams"]))
        mask = ring.stream(k["pair"][sum(W) - s.i], ring.p1, ring.d, "open", k["gid"], W) * (1 if s.i == min(W) else -1)
        share = ring.low(next(iter(k["pieces"].values()))) * pow(len(set(W) & set(next(t for t in r["teams"] if s.i in t))), -1, ring.p1)      # split among the holders in W
        return (share + sum(s.lasting(u) for u in universe(r) if s.i == min(set(W) - {u})) + mask) % ring.p1


def sums(r, ring, groups, total, sds):
    size = {l: len(x) for G in groups for l, x in zip(G, np.array_split(np.arange(ring.cells), len(G)))}
    pad = {l: pads(ring, l, sds[l], len(total), size[l]) for l in sds}
    return [ring.opened(x - add(r, groups, {l: pad[l][j] for l in pad}), len(groups) if r["teams"] else 2) for j, x in enumerate(total)]
