"""Places, key runs and set-ups of proofs/key-moves-by-rows.md. A net has a set of dropped rules. A corrupt place runs the same code, with the lies that a play names.
A step makes the tests of Tables A to D there. The argument say holds what a coordinator says of keys and numbers, and a place reads it only if the rule is dropped.
The rule "held" refuses a step that reads a value which the place does not hold. If it is dropped, zeros stand for the value, and keys that all can use for the keys of a peer."""
from _rows_move_rings import *

pair = lambda a, b: (min(a, b), max(a, b))
rising = lambda xs: all(a < b for a, b in zip(xs, xs[1:]))
ZERO = bytes(32)
ENDED = 99      # the step of a run that has stopped


class Com:
    def __init__(K, net, epoch, N, f, corrupt=(), cover=None, tweak=None, large=False, fillers=(), named=True):
        K.net, K.S, K.epoch, K.N, K.f, K.all, K.T, K.cover, K.tweak, K.large = net, net.S, epoch, N, f, tuple(range(1, N + 1)), N - f, cover, tweak, large
        K.p = {j: Place(K, j, j in corrupt) for j in K.all if j not in fillers}
        K.line = {j: (K.p[j].ek, K.p[j].vk) if j in K.p else None for j in K.all}
        K.dsc, K.C = H("dsc", epoch, f, K.line), set(corrupt)
        K.good = [j for j in K.p if j not in K.C]
        net.coms[K.dsc] = K
        net.chain |= {K.dsc} if named else set()

    def true(K, j, tag, body, sig): return bool(K.line.get(j)) and K.net.valid(K.line[j][1], H("claims", K.dsc, j, tag, body), sig)

    def layout(K, kind, L):
        """The public rule: family, degree, parents and the order at each top."""
        X = L if kind == "own" else K.all
        fam = [] if kind == "pairs" else list(K.cover) if kind == "cover" else list(combinations(X, K.f))
        d, par, loose = len(fam[0]) if fam else K.f, {}, list(fam)
        for size in range(d + 1, len(X) - (K.f + 2 if kind == "whole" else 2) + 1):
            for W in combinations(X, size):
                low = [U for U in loose if set(U) < set(W)]
                if len(low) > 1 and len(set(L) - set(W)) > 1:
                    par.update(dict.fromkeys(low, W)); loose = [U for U in loose if U not in low] + [W]
        out = dict(fam=fam, d=d, par=par, top={T: sorted((j for j in K.all if j not in T), key=lambda j: (j + sum(T)) % K.N) for T in loose})
        return K.tweak(out, L) if K.tweak else out


def up(y, W): return [W] + (up(y, y["par"][W]) if W in y["par"] else [])
def makers(y, T, L): return tuple(j for j in y["top"][T] if j in L)[:2]
def giver(T, yz, x): return yz[(sum(T) + x) % 2]


def adds(y, L, g, x):
    """The nodes that add x under tops for which g is the giver toward x."""
    nodes = sorted(set(y["par"]) | set(y["top"]), key=lambda W: (-len(W), W))
    return [W for W in nodes for T in up(y, W)[-1:] for yz in [makers(y, T, L)] if x not in yz and x not in W and giver(T, yz, x) == g and (x in y["par"][W] if W in y["par"] else True)]


class Place:
    def __init__(s, K, j, corrupt):
        s.K, s.j, s.corrupt, s.lie, s.net, s.S = K, j, corrupt, {}, K.net, K.S
        s.dk, s.salt = s.fresh(), s.fresh()
        s.ek = flow(32, "ek", s.dk)
        s.net.sks[s.ek] = s.dk
        s.signer, s.vk = s.net.signer()
        s.kept, s.runs, s.rows, s.sets, s.admitted, s.work, s.gone, s.voted, s.claims, s.spent = {}, {}, {}, {}, {}, {}, False, [], {}, set()
        s.gen, s.firsts, s.asked, s.cells, s.sheets, s.left = s.net.gen if K.epoch else None, {}, {}, {}, {}, []

    def fresh(s):
        x = s.net.rng.bytes(32)
        if s.corrupt:
            s.net.tell(x)
        return x

    def keeps(s, rule): return not s.corrupt and rule not in s.net.drop
    def fails(s, **tests): return any(not ok and s.keeps(rule.replace("_", " ")) for rule, ok in tests.items())
    def count(s, said, ok): return len((set if s.keeps("distinct") else list)(j for j, t in (said.items() if isinstance(said, dict) else said) if ok(j, t)))
    def does(s, lie, peer=None): return s.corrupt and lie in s.lie and (s.lie[lie] is True or peer in s.lie[lie])
    def sign(s, tag, body): return s.signer(H("claims", s.K.dsc, s.j, tag, body))
    def restart(s): s.runs, s.kept, s.spent, s.asked, s.cells, s.sheets = {}, {}, set(), {}, {}, {}
    def see(s, *coms): s.voted += [K.dsc for K in coms][len(s.voted):]      # the voters in its view, which only grows

    def toward(s, dsc, j, ek, vk=None):
        """The kept encapsulation toward a place."""
        if (dsc, j, ek) not in s.kept:
            m = s.fresh()
            s.kept[dsc, j, ek] = (*s.net.encaps(ek, m), m)
        return s.kept[dsc, j, ek]

    def read(s):
        """A read of the machine shows all that this place still holds."""
        n = s.net
        if not s.gone:
            n.tell(s.dk, s.salt, *(m for _, _, m in s.kept.values()))
        for st in s.runs.values():
            n.tell(*st["half"].values(), *st["tagkey"].values(), *st.get("rk", {}).values(), *st.get("keys", {}).values(), *st.get("made", {}).values(), st.get("seed", b""))
            for V in st.get("row", []) + [st[x] for x in ("m", "W", "point") if st.get(x)]:
                n.show(V)
        for x in s.sets.values():
            n.tell(*x["pair"].values(), *x["keys"].values(), *x["nodes"])
        n.tell(*s.left)
        for V, _ in (c for x in s.cells.values() for c in x.values()):
            n.show(V)
        for r in s.rows.values():
            for V in [r["point"]] + (r["row"] or []):
                n.show(V)

    def erase(s):
        s.rows, s.work, s.runs, s.admitted, s.asked, s.sheets = {}, {}, {}, {}, {}, {}
        s.left = [] if s.keeps("erase nodes") else [k for x in s.sets.values() for k in x["nodes"]]
        s.cells = {} if s.keeps("erase cells") else s.cells
        if s.keeps("erase seeds"):
            s.sets = {}
        s.gone, s.kept, s.left = True, {}, s.left + [s.dk] * (not s.keeps("erase keys"))

    # rounds 0 and 1 of a signed key run, and the task
    def zero(s, inv, num, say={}):
        rows, who = inv["kind"] == "rows", inv["invite"]
        side, at = lambda l: s.net.coms[inv["old"] if rows and l < 128 else inv["new"]], lambda l: l - 128 * (rows and l > 128)
        said = {} if s.keeps("peer keys") else say.get("keys", {})
        keys = {l: said.get(l) or side(l).line.get(at(l)) for l in who if l != num and min(l, num) < 128}
        if s.gone or (inv["id"], num) in s.runs or s.does("silent 0") or (num not in who and not s.corrupt) or (rows and (not s.gen or (num < 128 and inv["name"] not in s.rows))) or \
                s.fails(own_committee=side(num) is s.K, own_number=at(num) == s.j, view=not rows or inv["new" if num < 128 else "old"] in s.net.chain, rising=rising(who), lines=all(side(l).line.get(at(l)) for l in who), held=all(keys.values())):
            return None
        peers = {l: (side(l).dsc, at(l), *(k or s.net.filler)) for l, k in keys.items()}
        share = s.rows[inv["name"]] if rows and num < 128 else {}
        st = s.runs[inv["id"], num] = dict(inv=inv, num=num, nc=s.fresh(), peers=peers, half={}, tagkey={}, out={}, made={}, shown=set(), step=0, point=share.get("point"), key=share.get("key"))
        st.update(dict(f=side(0).f, g=side(129).f, T=side(0).T, T2=side(129).T), **({} if s.keeps("numbers") else say.get("numbers", {})))
        for l, o in peers.items():
            ct, ss, st["made"][l] = s.toward(*o)
            st["half"][l], st["tagkey"][l] = (s.net.F(ss, w, inv, st["nc"], num, l, ct) for w in ("half", "tag"))
            st["out"][l] = (flow(32, "junk", ct) if s.does("ciphertext", l) else ct, H(st["half"][l]), H(st["tagkey"][l]))
        leaves = {l: H(num, l, peers[l][2], v) for l, v in st["out"].items()}
        return dict(nc=st["nc"], out=st["out"], leaves=leaves, sig=s.signer(H("root", inv, st["nc"], num, leaves, *[0] * s.does("false root"))))

    def one(s, key, got):
        st = s.runs.get(key)
        if not st or st["step"] != 0 or got.get(key[1], {}).get("nc") != st["nc"] or s.does("silent 1") or s.fails(listed=set(got) <= set(st["inv"]["invite"])):
            return None
        st.update(step=1, theirs={}, totag={}, ct={}, list={l: m["nc"] for l, m in got.items()}, bad={})
        for l, m in got.items():
            if l not in st["inv"]["invite"] and l != key[1] and min(l, key[1]) < 128:      # with the rule dropped: the keys come from the description, and the place has made no leaf toward this peer
                K = s.net.coms[st["inv"]["new" if l > 128 or not st["inv"]["old"] else "old"]]
                i = l - 128 * (l > 128 and bool(st["inv"]["old"]))
                if s.fails(lines=K.line.get(i), held=K.line.get(i)):
                    del s.runs[key]
                    return None
                st["peers"][l] = (K.dsc, i, *(K.line.get(i) or s.net.filler))
            if l in st["peers"]:
                v = m["out"].get(key[1])
                leaf = m["leaves"].get(key[1]) if "formed leaf" in s.net.drop else H(l, key[1], s.ek, v)
                if s.fails(held=v, leaf=v and s.net.valid(st["peers"][l][3], H("root", st["inv"], m["nc"], l, {**m["leaves"], key[1]: leaf}), m["sig"])):
                    del s.runs[key]
                    return None
                if not v:
                    st["theirs"][l] = st["totag"][l] = st["ct"][l] = ZERO
                    continue
                ss = s.net.decaps(s.dk, v[0])
                st["theirs"][l], st["totag"][l] = (s.net.F(ss, w, st["inv"], m["nc"], l, key[1], v[0]) for w in ("half", "tag"))
                st["ct"][l] = v[0]
                if (H(st["theirs"][l]), H(st["totag"][l])) != v[1:] or s.does("dispute", l):
                    st["bad"][l] = s.signer(H("dispute", st["inv"], m["nc"], leaf, key[1]))
                if s.does("false dispute", l):
                    st["bad"][l] = s.signer(H("no dispute"))
        return st["bad"]

    def coins(s, key, l, sig):
        st = s.runs.get(key)
        if not st or st["step"] > 1 or l not in st["peers"] or s.does("no answer") or not s.net.valid(st["peers"][l][3], H("dispute", st["inv"], st["nc"], H(key[1], l, st["peers"][l][2], st["out"][l]), l), sig):
            return None
        m, o = st["made"][l], st["peers"][l][:3]
        st["shown"].add(o[:2])
        if o in s.kept and s.kept[o][2] == m:      # a later run draws anew
            del s.kept[o]
        s.net.tell(m)
        return m

    def task(s, key, task):
        st, who = s.runs.get(key), sum(task["sets"], ())
        if not st or st["step"] != 1 or key[1] not in who or not set(who) <= set(st["list"]) or set(who) & set(st["bad"]) or any(task[x] != st["inv"][x] for x in ("kind", "old", "new", "name")):
            return False
        rows, sets = task["kind"] == "rows", task["sets"]
        if len(sets) != 1 + rows or max(sets[0], default=0) > 128 or (rows and min(sets[1], default=129) < 128) or s.fails(shown_coins=not any(st["peers"][l][:2] in st["shown"] for l in who if l in st["peers"]), rising=rising(who),
                held=all(l in st["half"] for l in who if l in st["peers"]), old_size=not rows or len(sets[0]) >= st["T"], new_size=not rows or len(sets[1]) >= st["T2"], task_key=not rows or task["key"] == s.gen["key"],
                share_key=not rows or key[1] > 128 or task["key"] == st["key"]):
            return False
        st.update(step=2, task=task, rid=H(task, H(st["inv"], st["list"])), rk={})
        st["th"] = st["rid"]
        for l in who:
            if l in st["peers"]:
                st["half"].setdefault(l, ZERO), st["tagkey"].setdefault(l, ZERO), st["out"].setdefault(l, (ZERO,) * 3)
                a, b = s.net.F(st["half"][l], "pair", key[1], l, st["rid"], st["ct"][l]), s.net.F(st["theirs"][l], "pair", l, key[1], st["rid"], st["out"][l][0])
                st["rk"][l] = xor(a, b)
                s.net.rule((a, b), st["rk"][l])
        if st["inv"]["kind"] != "rows" and not s.shape(st):
            del s.runs[key]
            return False
        return True

    def tag(s, st, l, label, x, th=None): return flow(32, "tag", st["totag"][l], label, st["num"], l, th or st["th"], st["out"][l][0], x, s.does("tag " + label, l))
    def auth(s, st, l, label, x, t, th=None): return t == flow(32, "tag", st["tagkey"][l], label, l, st["num"], th or st["th"], st["ct"][l], x, False)

    def complain(s, key, l):
        u = s.runs.pop(key)["tagkey"][l]
        s.net.tell(u)
        return ("complaint", l, u)

    def disclose(s, key):
        st = s.runs.get(key)
        if not st or not 2 <= st["step"] < ENDED or (st.get("locked") and s.keeps(st["locked"])) or s.fails(held=set(st["rk"]) <= set(st["half"])) or s.does("no answer"):
            return None
        out = dict(half={l: st["half"].get(l, ZERO) for l in st["rk"]}, seed=st.get("seed"), salts=st.get("salts"))
        s.net.tell(*out["half"].values(), *[out["seed"]] * bool(out["seed"]), *(out["salts"] or {}).values())
        if s.keeps("stop after disclosure"):
            st["step"] = ENDED
        if s.keeps("erase at disclosure"):
            del s.runs[key]
        if s.does("false half"):
            out["half"] = {l: H(x)[:32] for l, x in out["half"].items()}
        return out

    # the set-up
    def shape(s, st):
        K, kind, L = s.K, st["inv"]["kind"], st["task"]["sets"][0]
        y = st["y"] = K.layout(kind, L)
        X, nodes = K.all if kind == "whole" else L, list(y["par"]) + list(y["top"])
        tests = dict(kinds=K.large == (kind == "pairs"), size=len(L) >= (K.N - K.f if kind == "whole" else 0 if kind == "pairs" else 2 * y["d"] + 1), covers=kind == "pairs" or all(any(set(c) <= set(U) for U in y["fam"]) for c in combinations(X, K.f)),
                     parent=all(set(W) < set(V) for W, V in y["par"].items()), top=all(sorted(h) == [j for j in K.all if j not in T] for T, h in y["top"].items()))
        st["keys"], st["kappa"] = {}, {l: s.net.F(k, "setup", *s.rid(st), pair(s.j, l)) for l, k in st["rk"].items()}
        return all(ok or not s.keeps(r) for r, ok in tests.items()) and y["d"] >= K.f and all(len(U) == y["d"] and set(U) <= set(K.all) for U in y["fam"]) and len(set(nodes)) == len(nodes) and len(set(y["fam"])) == len(y["fam"]) and set(y["fam"]) <= set(nodes) and all(len(makers(y, T, L)) == 2 for T in y["top"])

    def rid(s, st): return [st["rid"]] * ("rid" not in s.net.drop)

    def node(s, st, W):
        y, L = st["y"], st["task"]["sets"][0]
        if W not in st["keys"]:
            yz = makers(y, W, L) if W in y["top"] else None
            st["keys"][W] = s.net.F(st["kappa"][sum(yz) - s.j], "top", *s.rid(st), W) if yz else s.net.F(s.node(st, y["par"][W]), "down", *s.rid(st), W)
        return st["keys"][W]

    def send(s, key):
        st = s.runs.get(key)
        if not st or st["step"] != 2 or s.does("silent send"):
            return None
        st["step"], L, out = 3, st["task"]["sets"][0], {}
        for x in L:
            if x != s.j and adds(st["y"], L, s.j, x):
                ks = [flow(32, "false", s.node(st, W)) if s.does("part", x) else s.node(st, W) for W in adds(st["y"], L, s.j, x)]
                for k in ks:
                    s.net.rule((st["kappa"][x],), k)
                body = xor(b"".join(ks), flow(32 * len(ks), "send", st["kappa"][x], *s.rid(st), s.j, x))
                body = body[:-32] if s.does("short part", x) else body
                out[x] = (body, s.tag(st, x, "part", H(body)))
        return out

    def roots(s, key, parts):
        st = s.runs.get(key)
        if not st or st["step"] != 3 or s.does("silent roots"):
            return None
        L, y = st["task"]["sets"][0], st["y"]
        for g in L:
            if s.does("complain", g) and g != s.j:
                return s.complain(key, g)
            if g != s.j and adds(y, L, g, s.j):
                nodes, (body, t) = adds(y, L, g, s.j), parts.get(g, (None, None))
                if body is None or (len(body) != 32 * len(nodes) and s.keeps("length")):
                    del s.runs[key]
                    return None
                body = body.ljust(32 * len(nodes), b"\0")
                if not s.auth(st, g, "part", H(parts[g][0]), t) and s.keeps("tags"):
                    return s.complain(key, g)
                clear = xor(body, flow(len(body), "send", st["kappa"][g], *s.rid(st), g, s.j))
                for i, W in enumerate(nodes):
                    st["keys"][W] = clear[32 * i:32 * i + 32]
                    s.net.rule((st["kappa"][g],), st["keys"][W])
        st["step"], st["pair"] = 4, {l: s.net.F(k, "pairkey", *s.rid(st), pair(s.j, l)) for l, k in st["rk"].items()}
        st["entry"] = {l: entry(st["rid"], pair(s.j, l), st["pair"][l], [(W, s.node(st, W)) for W in y["fam"] if s.j not in W and l not in W], s.does("entry", l)) for l in st["rk"]}
        return st["entry"]

    def accept(s, key, lst):
        """lst: the entries by pairs, or by ordered pairs where two entries for a pair are let pass."""
        st = s.runs.get(key)
        if not st or st["step"] != 4 or s.does("silent accept"):
            return None
        L, two = st["task"]["sets"][0], not s.keeps("one entry")
        if (not two and set(lst) != set(combinations(L, 2))) or (s.keeps("own entries") and any(lst.get((s.j, l) if two and (s.j, l) in lst else pair(s.j, l)) != e for l, e in st["entry"].items())):
            return None
        su = H("setup", st["rid"], lst)
        s.sets[su] = dict(L=L, kind=st["inv"]["kind"], y=st["y"], pair=st["pair"], keys={W: s.node(st, W) for W in st["y"]["fam"] if s.j not in W}, dsc=st["inv"]["new"])
        s.sets[su]["nodes"] = [k for W, k in st["keys"].items() if W not in st["y"]["fam"]]
        st.update(step=5, locked="lock")
        if s.keeps("erase run"):
            del s.runs[key]
        if not s.keeps("admit first"):
            s.admitted[su] = None
        return H("other", su) if s.does("false name") else su, s.sign("accept", H("other", su) if s.does("false accept") else su)

    def admit(s, su, sigs, task, both, lst):
        """A record: the task, the hash of invitation and nonces, the list and the signatures."""
        L = task["sets"][0]
        if s.does("no admit") or su not in s.sets or (H("setup", H(task, both), lst) != su and s.keeps("form su")) or sum(j in sigs and s.K.true(j, "accept", su, sigs[j]) for j in L) < (2 * s.K.f + 1 if "all sign" in s.net.drop else len(L)):
            return False
        s.admitted[su] = (task, both, lst)
        return True

    def drop(s, su):
        s.sets.pop(su, None); s.admitted.pop(su, None)
        if not s.keeps("drop keeps points"):
            s.rows = {R: x for R, x in s.rows.items() if s.work.get(R, {}).get("su") != su}
        s.work = {k: w for k, w in s.work.items() if w["su"] != su}
        if s.runs.get("salt", {}).get("su") == su:
            del s.runs["salt"]
        if "drop ends loads" not in s.net.drop:
            s.runs = {k: x for k, x in s.runs.items() if x.get("req", {}).get("su") != su}


def entry(rid, jl, k, leaves, lie=False): return H("root", rid, jl, [H("leaf", W, H("seedmark", rid, W, x)) for W, x in leaves], lie), H("print", rid, jl, k)
