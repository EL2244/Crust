"""Flags, chains, slots, calls and parts for ogive_options.py, and an honest coordinator that works on the bytes of replies."""
from _ogive_options_party import *

chain = lambda n, parents, *label: n.joint(tuple(parents), "chain", *label)
shown = lambda n, ch, keys: n.joint((ch, *keys), "show")
lock_pad = lambda keys: H("lock", keys)
body_pad = lambda ch, i, strings, size: flow(size, "body", ch, i, strings)
slot_pad = lambda ch, show, i, strings: flow(32, "slot", ch, show, i, strings)
cover = lambda ring, seed, d, k, i, l: ring.stream(seed, ring.p1, -(-ring.d // 3), "point-cover", d, k, i, l)


class Signer(Member):
    def labels(s, *named): return [x for x, rule in named if s.forms(rule)]

    def trio(s, x, sender, toward, what, d, *more):
        """A key or a start among three pairs."""
        if not s.forms("keys from the stream of the pair"):
            return s.net.F(s.key["every"], x["pid"], sender, what, d, more)
        G = next(G for G in x["own"] if set(G) == {sender, toward})
        named = [(d, "d in a key"), (sender, "sender in a key"), *zip(more, ("place in a key", "bit in a key"))] if more else []
        return s.stream(x, G, what, s.labels(*named) if more else s.labels((d, "d in a start")) + [sender])

    def toward(s, x, d, l, to, what, *more):
        return s.net.F(s.lam(x, l, to), what, d, more) if s.key["row"]["teams"] else s.trio(x, l, to, what, d, *more)

    def two(s, x, rule): return [l for l in sorted(set(sum(x["groups"], ())) - {s.i})][:None if s.forms(rule) else 1]

    @step("name", "start", "n", "coin?", "file?")
    def flags(s, name, start, n, coin=None, file=None):
        k_, t = s.key, s.lists.pop(name, None)
        s.base(t and k_["row"]["form"] != "joint" and start == t["done"] and 1 <= n <= len(t["places"]) - start and (not t["w"] or n == len(t["places"])) and (coin is not None) == (start == 0))
        r, ring, x, net, out = k_["row"], k_["ring"], s.pools[t["pid"]], s.net, {}
        G, me, strings = x["own"][0], x["own"][0] if r["teams"] else s.i, x["string"]
        targets = s.others(x) if r["teams"] else sorted(set(sum(x["groups"], ())) - {s.i})
        if coin:
            s.coin(x, t, name, coin)
            d = t["d"]
            if file and not s.forms("file at Toss"):
                t["file"] = file
            out["start"] = {to: s.toward(x, d, s.i, to, "start") for to in targets}
            if r["teams"]:
                out["mate"] = s.stream(x, G, "mate", d, s.i)
                t["ch"] = chain(net, [s.stream(x, G, "mate", d, l) for l in s.near(G, "all mate")] + [s.toward(x, d, l, G, "start") for l in s.far(x, "all start")], d, G)
            else:
                t["ch"] = chain(net, [s.toward(x, d, l, s.i, "start") for l in s.two(x, "both starts")], d, s.i)
        d, used, out["bodies"], out["slots"] = t["d"], 0, {}, []
        parts = lambda *name: [s.stream(x, g, "fill", d, s.i, strings, name, size=name[-1]) for g in x["own"][:None if r["teams"] or s.forms("both streams in the fill") else 1]]
        fill = lambda *name: xors(*parts(*name))
        for k in range(start, start + n):
            if not (pick := s.pick(t, name, k)):
                continue
            j, held, ch = t["places"][k], t["held"][k], t["ch"]
            home = s.pools[j[0]]
            flag = {g: ring.accept(held["y"][g], x["share"][g], x["L"], pick, s.stream(home, g, "accept", j[1])) for g in x["own"]}
            for g in x["own"]:
                if not s.corrupt or set(g) <= net.C:
                    net.flags.setdefault((d, g, k), flag[g])
                if net.watch(g) and isinstance(ring, Forms):
                    net.shifts.setdefault((d, k), {})[g] = ((*j, g), np.r_[ring.times(pick[1], ring.low(x["share"][g])), ring.times(pick[1], ring.high(x["share"][g]))][0 if r["packed"] else ring.d:] * pow(x["L"], -1, PRIME))
            b = min(flag.values()) if r["teams"] or s.forms("the product of both flags") else flag[G]
            bit = lambda to: b if r["teams"] else flag[next(g for g in x["own"] if to not in g)]
            keys = [s.toward(x, d, s.i, to, "key", k, bit(to)) for to in targets]
            theirs = lambda bit, who: [s.toward(x, d, l, me, "key", k, bit) for l in who]
            if r["form"] == "groups":
                go = s.stream(x, G, "go", s.labels((d, "d in go"), (k, "place in go")))
                for number_, g in enumerate(s.others(x)):
                    under = theirs(0, g if s.forms("all keys in a lock") else g[:1])
                    if carrier(G, number_, k) == s.i:
                        keys.append(xor(go, lock_pad(under)))
                        net.rule((keys[-1], *under), go)
                who = [l for g in s.others(x)[:None if s.forms("all groups in show") else 1] for l in (g if s.forms("all keys in show") else g[:1])]
                onward = [go]
            else:
                who = s.others(x)[0] if r["teams"] else s.two(x, "both keys in show")
                onward = theirs(0, who if r["teams"] else s.two(x, "both keys in a chain"))
            show, sent, meta = shown(net, ch, theirs(1, who)), not t["w"] or used < t["w"], dict(open=False, d=d, k=k, name=j, tilde=pick[0], who=s.i, watched=not s.corrupt and any(map(net.watch, x["own"])))
            size = 1 + 32 * len(keys)
            out["bodies"][k] = xor(bytes([b]) + b"".join(keys), body_pad(ch, s.i, strings, size)) if sent else fill("body", k, size)
            if sent:
                net.boxes.append(dict(meta, kind="body", under=(ch,), holds=keys))
            if t["w"] and sent and b:
                handle, used = net.rng.bytes(32), used + 1
                net.vault[handle] = s.part(x, t, k, pick)
                net.boxes.append(dict(meta, kind="slot", under=(ch, show), holds=net.vault[handle]))
                out["slots"].append(xor(handle, slot_pad(ch, show, s.i, strings)))
            t["seen"][k], t["ch"] = dict(show=show, flag=b, sent=sent, pick=pick), chain(net, [ch] + onward * b, b)
        out["slots"] += [fill("slot", u, 32) for u in range(used, t["w"])]
        t["done"], t["used"], t["fill"], s.lists[name] = start + n, used, [parts("slot", u, 32) for u in range(t["w"])], t
        return out

    @step("name", "k", "value")
    def call(s, name, k, value):
        t = s.lists.pop(name, None)
        s.base(t and k in t["seen"] and t["seen"][k]["sent"] and value == t["seen"][k]["show"] and t["seen"][k]["flag"])
        s.free.update(zip(t["places"][k + 1:], t["held"][k + 1:]))
        return True if t["w"] else s.part(s.pools[t["pid"]], t, k, t["seen"][k]["pick"])

    def seed(s, d, k, l, g):
        """The seed that g sends for the point of l."""
        other = l + g - s.i
        return s.net.F(s.key["pair"][other], "point-lock", s.labels((d, "d in a lock seed"), (k, "place in a lock seed"), (l, "order of ends in a lock seed")))

    def part(s, x, t, k, pick):
        r, ring, held, d, (pid, j) = s.key["row"], s.key["ring"], t["held"][k], t["d"], t["places"][k]
        m = ring.p2 if r["packed"] else ring.P
        z = lambda G: (ring.high(held["y"][G]) + ring.times(pick[1], ring.high(x["share"][G])) * pow(x["L"], -1, m)) % m
        G = x["own"][0]
        if not r["teams"]:
            p = x["groups"].index(G)
            mask = ring.stream(x["common"], m, ring.d // 2, "blind", s.labels((d, "d in the mask"), (k, "place in the mask"))) * int(s.forms("the common mask"))
            return dict(high=(code(p, lambda g: z(x["groups"][g])) + mask * (-1 if p == 2 else 1)) % m)
        out = dict(high=np.array_split(z(G), len(G))[G.index(s.i)])
        if r["packed"]:
            rest, pid = sorted(set(sum(x["groups"], ())) - {s.i}), pid if s.forms("class of the own pool") else t["pid"]
            point = 0
            for u in set(universe(r)) - {s.i}:
                a = sum(s.piece_of_class(g, u, pid, j, held["numbers"][g]) for g in x["groups"] if u in s.outside(g)) - ring.times(pick[1], s.lasting(u))
                a = np.r_[a % ring.p1, [0] * (-ring.d % 3)].reshape(-1, 3)
                point = (point + sum(a[:, y] * w % ring.p1 for y, w in enumerate(weights(s.i, u, ring.p1)))) % ring.p1
            under = (rest if s.forms("covers from all three") else [sum(G) - s.i]) * s.forms("covers on a point")
            out.update(seeds={l: s.seed(d, k, l, s.i) for l in rest}, point=(point + sum(cover(ring, s.seed(d, k, s.i, l), d, k, s.i, l) for l in under)) % ring.p1)
        return out


class Lead:
    """The coordinator. It holds no secret and shows each reply to the adversary."""

    def __init__(c, n, parties):
        c.n, c.p, c.stock, c.pools, c.mask, c.ct = n, parties, {}, {}, None, {}
        k = parties[1].key
        c.gid, c.row, c.ring, c.pub = k["gid"], k["row"], k["ring"], k["pub"]

    def ask(c, who, name, msg):
        out = {l: c.n.show(getattr(c.p[l], name)(**(msg(l) if callable(msg) else msg))) for l in who}
        return None if any(x is None for x in out.values()) else out

    def pool(c, S, J=64, file=None, late=None, told=None, held=False):
        groups = groups_of(c.row, S)
        who = sorted(set(sum(groups, ())))
        if not (runs := c.ask(who, "toss", lambda l: dict(dict(gid=c.gid, S=S, J=J, **({"held": H(file)} if held else {"file": file} if file else {})), **(told(l) if told else {})))):
            return None
        strings = c.ask(who, "reveal", lambda l: dict(run=runs[l], cts=runs)) if c.row["form"] == "joint" else {l: x[0] for l, x in runs.items()}
        before, kept = {l: set(c.p[l].pools) for l in who}, c.ask(who, "keep", lambda l: dict(run=runs[l], strings=strings))
        if kept and c.row["form"] == "joint":
            kept = c.ask(who, "finish", lambda l: dict(run=runs[l], late=kept, **(late(runs, kept) if late else {})))
        names = {next(iter(set(c.p[l].pools) - before[l]), None) for l in who}      # names are public, and under all rules the coordinator forms them itself
        if kept and len(names) == 1:
            assert c.n.drop or told or names == {H("pool", c.gid, tuple(sorted(S)), J, file and H(file), runs if c.row["form"] == "joint" else None, strings)}
            c.pools[pid := names.pop()] = dict(S=tuple(sorted(S)), groups=groups, who=who, next=0, file=file, string={l: {} for l in who})
            return pid

    def block(c, pid, K, numbers=None):
        x, r = c.pools[pid], c.row
        a, x["next"] = x["next"], x["next"] + K
        if not (sw := c.ask(x["who"], "commit", dict(pid=pid, a=a, K=K))):
            return None
        total, more = [add(r, x["groups"], {l: sw[l]["parts"][j] for l in sw}) % c.ring.mod for j in range(K)], {l: {} for l in sw}
        true = r["packed"] and {G: sw[G[0]]["numbers"] for G in x["groups"]}
        for l in sw:
            if "links" in sw[l]:
                x["string"][l] = more[l]["links"] = {G: sw[g]["links"][l] for G in x["groups"] for g in G if l in sw[g]["links"]}
            if true:
                more[l]["numbers"] = numbers(l, true) if numbers else true
        if not (rv := c.ask(x["who"], "open", lambda l: dict(pid=pid, a=a, K=K, cms={g: sw[g]["cm"] for g in sw}, total=total, **more[l]))):
            return None
        sds = {l: xors(rv[l]["sd"], *[rv[g]["gates"][l] for g in rv[l]["gates"]]) for l in rv}
        if c.ask(x["who"], "stock", dict(pid=pid, a=a, K=K, sds=sds)):
            c.stock.update({(pid, a + j): w for j, w in enumerate(sums(r, c.ring, x["groups"], total, sds))})
            c.ct.update({(pid, a + j): not numbers and H("content", c.gid, pid, x["S"], a, K, {g: sw[g]["cm"] for g in sw}, total, true or None) for j in range(K)})
            return [(pid, a + j) for j in range(K)]

    def listing(c, pid, places, msg, w=0, approvers=None, who=None, approve=True):
        """Gives the name of the list and its coin, as far as the replies give it."""
        x = c.pools[pid]
        approvers = approvers or x["S"][:c.row["T"]]
        for l in set(approvers) & set(who or x["who"]) if approve else ():
            c.p[l].ok.append(msg)
        before = set(c.n.listed)
        if not (h := c.ask(who or x["who"], "listing", dict(pid=pid, S=x["S"], approvers=approvers, w=w, places=places, msg=msg))) or len(new := set(c.n.listed) - before) != 1:
            return None
        assert c.n.drop or not all(map(c.ct.get, places)) or new == {H("list", c.gid, pid, x["S"], approvers, w, c.ring.mu(c.pub, msg), [(j, c.ct[j]) for j in places])}
        keep = lambda rule, who, count: who if c.row["form"] != "groups" or rule not in c.n.drop else who[:count]
        coin = {G: xors(*[h[l]["halves"][G] for l in keep("all halves", G, 2) if l in h], *[h[l]["across"][G] for g in x["groups"] if g != G and c.row["teams"] for l in keep("all across", g, 1) if l in h], bytes(32))
                for G in x["groups"]}
        return new.pop(), coin

    def walk(c, pid, d, rs):
        """Opens bodies in order. Gives the first joint pass with the values show, the chain values and the number of each slot, or None."""
        x, r, n = c.pools[pid], c.row, c.n
        teams, groups, who = r["teams"], x["groups"], x["who"]
        owner = lambda l: next(G for G in groups if l in G) if teams else l
        rest = lambda o: [l for G in groups if G != o for l in G] if teams else [l for l in who if l != o]
        targets = lambda l: [G for G in groups if l not in G] if teams else rest(l)
        ch, used = {o: chain(n, [rs[l]["mate"] for l in o] * bool(teams) + [rs[l]["start"][o] for l in rest(o)], d, o) if teams else chain(n, [rs[l]["start"][o] for l in rest(o)], d, o) for o in map(owner, who)}, dict.fromkeys(who, 0)
        for k in sorted(rs[who[0]]["bodies"]):
            m = {l: xor(b := rs[l]["bodies"][k], body_pad(ch[owner(l)], l, x["string"][l], len(b))) for l in who}
            flag, key = {owner(l): m[l][0] for l in who}, {(l, to): m[l][1 + 32 * t:33 + 32 * t] for l in who for t, to in enumerate(targets(l))}
            if any(m[l][0] > 1 or m[l][0] != flag[owner(l)] or 0 < len(rs[l]["slots"]) <= used[l] for l in who):
                return None
            if all(flag.values()):
                return k, {l: shown(n, ch[owner(l)], [key[g, owner(l)] for g in rest(owner(l))]) for l in who}, {l: ch[owner(l)] for l in who}, used
            for o in ch:
                onward = [key[l, o] for l in rest(o)]
                if r["form"] == "groups" and flag[o]:
                    t, g = next((t, g) for t, g in enumerate(targets(o[0])) if not flag[g])
                    onward = [xor(m[carrier(o, t, k)][-32:], lock_pad([key[l, o] for l in g]))]
                ch[o] = chain(n, [ch[o]] + onward * flag[o], flag[o])
            used = {l: used[l] + flag[owner(l)] for l in who}

    def lasting(c, W=None):
        if out := c.ask(W := W or tuple(t[0] for t in c.row["teams"]), "open_mask", dict(W=W)):
            c.mask = sum(out.values()) % c.ring.p1

    def join(c, pid, d, k, pick, parts):
        x, ring = c.pools[pid], c.ring
        high = add(c.row, x["groups"], {l: parts[l]["high"] for l in parts})
        if not c.row["packed"]:
            return (high,)
        point = {l: (parts[l]["point"] - sum(cover(ring, parts[g]["seeds"][l], d, k, l, g) for g in parts if g != l)) % ring.p1 for l in parts}
        lanes = [sum(point[l] * basis(x["who"], t, y, ring.p1) % ring.p1 for t, l in enumerate(x["who"])) for y in LANES]
        return (np.stack(lanes, 1).ravel()[:ring.d] + ring.times(pick[1], c.mask)) % ring.p1, high

    def truth(c, pid, name, k, pick):
        """On forms this stands for Verify: the sum of the nonces and the challenge times the key."""
        if isinstance(c.ring, Forms):
            y = sum(c.p[G[0]].lists[name]["held"][k]["y"][G] for G in c.pools[pid]["groups"])
            both = [f(y) + c.ring.times(pick[1], f(c.n.total)) for f in (c.ring.low, c.ring.high)]
            return both if c.row["packed"] else both[1:]

    def attempt(c, pid, places, msg, w=0, stage=64, **more):
        """One list. Gives True for a signature, False if the list ends without one, and None if a party refuses."""
        x = c.pools[pid]
        if not (got := c.listing(pid, places, msg, w, **more)):
            return None
        (name, coin), rs, done, held = got, {l: dict(bodies={}) for l in x["who"]}, 0, [c.stock.pop(j) for j in places]
        d = H("opened", name, coin)
        while done < len(places):
            size = min(stage, len(places) - done)
            if not (out := c.ask(x["who"], "flags", dict(name=name, start=done, n=size, **({} if done else {"coin": coin})))):
                return None
            done += size
            for l in out:
                rs[l] = {**out[l], **rs[l], "bodies": {**rs[l]["bodies"], **out[l]["bodies"]}} if done > size else out[l]
            if found := c.walk(pid, d, rs):
                k, show, ch, used = found
                pick = c.ring.pick(c.pub, c.ring.mu(c.pub, msg), held[k], (coin, name, k), c.pools[places[k][0]]["file"])
                want = c.truth(pid, name, k, pick)
                parts = c.ask(x["who"], "call", lambda l: dict(name=name, k=k, value=show[l]))
                if w:
                    parts = {l: c.n.vault[xor(rs[l]["slots"][used[l]], slot_pad(ch[l], show[l], l, x["string"][l]))] for l in x["who"]}
                c.stock.update(zip(places[k + 1:], held[k + 1:]))
                return c.ring.finish(c.pub, msg, pick, c.join(pid, d, k, pick, parts), want)
        for l in x["who"]:
            c.p[l].lists.pop(name, None)      # the host closes the list
        return False

    def sign(c, pids, msg, L, w=0, stage=64, **more):
        for t in range(40):
            while len(c.stock) < L or not all(c.pools[pid]["next"] for pid in pids):
                if not c.block(min(pids, key=lambda pid: c.pools[pid]["next"]), 8):
                    return None
            if (out := c.attempt(pids[t % len(pids)], sorted(c.stock, key=lambda j: (j[1], j[0]))[:L], msg, w, stage, **more)) is not False:
                return out
