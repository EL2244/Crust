"""The coordinator for moulin_options_keys_inputs.py. run() follows the tables, and opens a box only on tags that parties have sent. Plays call its parts with changes."""
import functools
import itertools

from _moulin_options_keys import *


class Lead(Party):
    def __init__(c, W, C, K=2, memory=None, opts=None):
        super().__init__(W, "lead")
        c.C, c.p, c.K, c.f, c.T, c.opts, c.mem = C, dict(C["p"]), K, C["dsc"]["f"], C["dsc"]["T"], set(C["opts"] if opts is None else opts), {} if memory is None else memory
        c.chan, c.head = {j: W.rng.bytes(8) for j in C["all"]}, dict(dsc=H(C["dsc"]), name=C["name"], kh=C["kh"], opts=c.opts)
        c.named, c.pairs, c.silent, c.failed, c.delays, c.z, c.S = set(), set(), set(), False, 0, [], []
        c.inv, c.tuples, c.tags, c.sigs, c.handed, c.hist, c.ph, c.last, c.raw, c.gave = None, {}, {}, {}, set(), {}, {}, {}, {}, {}
        c.honest, c.seen, c.kept = False, set(), {}

    def call(c, j, what, chan=None, **m):
        g = c.net.show(getattr(c.p[j], what)(chan=chan or c.chan[j], **m))
        if isinstance(g, dict) and "box" in g:
            c.seen |= set((g.get("view") or g["failed"]).values())
        return g

    def opened(c, g, th=None):
        """The adversary opens all that its view opens. An honest coordinator reads a box only on tags that parties sent, and an answer on its own th."""
        if not (g and "box" in g):
            return g
        (keys, _, at), m = c.net.boxes[g["box"]], c.net.unseal(g["box"])
        return m if not c.honest or set(keys) <= c.seen and at == th else None

    def known(c): return c.mem.setdefault(c.head["dsc"] if c.keeps("pairs by committee") else 0, set())
    def at(c, phase): return c.ph[phase] if phase else c.B
    def due(c, phase=0): return None if phase and c.ph[phase]["rnd"] == 4 and c.ph[phase]["m"].startswith(b"miss") else (PHASE if phase else BATCH)[c.at(phase)["rnd"]]
    def group(c, phase=0): return c.S if not phase and c.B["rnd"] <= 5 else c.W

    def invite(c, to=None, inv=None):
        c.inv = inv or c.head | dict(to=to or c.C["all"])
        c.lst = {j: g["nonce"] for j in c.inv["to"] for g in [c.call(j, "invite", inv=c.inv)] if g}
        return c

    def listed(c, lst=None):
        c.lst = lst or c.lst
        c.hashes = {j: g for j in c.lst for g in [c.call(j, "listed", lst=c.lst)] if g is not None}
        return c

    def choose(c):
        """Drops silent parties and a least cover of the pairs."""
        part = lambda h: h[:1] * c.keeps("roots compared") + h[1:] * c.keeps("tag keys compared")
        pairs = [(i, j) for i in c.hashes for j in c.hashes if i < j and part(c.hashes[i][j]) != part(c.hashes[j][i])] * c.keeps("no pair in the sets")
        cover = next(s for k in range(len(c.hashes)) for s in itertools.combinations(sorted(c.hashes, reverse=True), k) if all(set(p) & set(s) for p in pairs))
        return [j for j in sorted(c.hashes) if j not in cover]

    def task(c, S, signers=None, to=None, **change):
        c.S, c.D, c.W = S, S[:2 * c.f + 1], S[:signers or len(S)]
        c.t = c.head | dict(S=S, W=len(c.W), K=c.K, pairs=sorted(p for p in c.known() if set(p) <= set(S))) | change
        c.part, got = set(c.t["pairs"]), {j: c.call(j, "task", task=c.t) for j in to or S}
        if c.inv is None:
            lst = {j: g["nonce"] for j, g in got.items() if g}
            got = {j: c.call(j, "reply", phase=0, common=dict(nonces=lst), private={}) for j in lst}
        c.rid = c.net.rid(c.t, c.inv, c.lst if c.inv else lst)
        c.B = dict(th=c.rid, rnd=2)
        return c.take(0, got)

    def open(c, size=None, signers=None, late=()):
        """late holds parties whose hashes of step 2 miss the deadline."""
        if "keys" in c.opts:
            c.hashes = {j: h for j, h in c.invite().listed().hashes.items() if j not in late}
        S = c.choose() if "keys" in c.opts else c.C["all"]
        S = S if c.keeps("hashes in time") else sorted(S + list(late))
        c.failed = len(S) < c.T
        return c if c.failed else c.task(S[:size or c.T], signers)

    def take(c, phase, got):
        """Records the messages of a round and the tuples under their tags."""
        c.raw[phase] = c.raw.get(phase, {}) | got
        R, due = c.at(phase), c.due(phase)
        c.last[phase] = {j: m for j, g in c.raw[phase].items() for m in [c.opened(g)] if m}
        for i, m in c.last[phase].items():
            c.hist.setdefault((i, R["rnd"] * (not phase)), []).append(m)
            for j, t in m.get("tags", {}).items():
                x = m["hashes"][j] if due == "deal" else Q(m["body"], j) if due == "long" else m["body"] if due in ("check", "entry", "w") else None
                c.tuples[phase, R["rnd"], i, j], c.tags[phase, R["rnd"], i, j] = (R.get("label", due) if due == "pick" else due, i, j, R["th"], x), t
            if c.honest and "sig" in m and c.keeps("signature tested"):
                c.fail([i]) if not all(c.valid(i, j, m["sig"], c.tuples[phase, R["rnd"], i, j]) for j in dict(m["sig"][0])) else None
        return c.settle()

    def settle(c):
        """Tests each kept signature of an answer once the message with its entry has come whole and has opened. A box that then stays shut is a false signature."""
        for key, g in list(c.kept.items()):
            p, r, i, j = key
            t = c.tuples.get(key) or (None if c.keeps("message has come whole") else ((PHASE if p else BATCH)[r], i, j, c.at(p)["th"], None))
            if t:
                g = c.opened(c.kept.pop(key), t[3]) or dict(lst=[], sig=ZERO)
                c.sigs[key] = g["lst"], g["sig"]
                if not c.valid(i, j, c.sigs[key], t) and c.keeps("signature tested"):
                    c.fail([i])
        return c

    def valid(c, i, j, g, t):
        vk = c.C["dsc"]["vks"][i]
        return not (c.net.weak(vk) and c.keeps("no weak key at the coordinator")) and [h for l, h in g[0] if l == j] == [c.net.tuple(*t)] and c.net.valid(vk, g[1], "tuples", g[0])

    def form(c, phase=0):
        """The common part and each private part of the reply."""
        R, due, got, G = c.at(phase), c.due(phase), {j: m for j, m in c.last[phase].items() if "tags" in m}, c.group(phase)
        common = dict(salt=c.net.rng.bytes(8)) if due == "deal" else dict(salt=c.net.rng.bytes(8), sum=sum(got[j]["term"] for j in c.D if j in got)) if due == "dealt" else dict(list={j: m["body"] for j, m in got.items()}) if due in ("check", "entry", "w") else {}
        private = {j: dict(tags={i: m["tags"][j] for i, m in got.items() if j in m["tags"]}) for j in G}
        for j, x in private.items():
            x["sigs"] = {i: g for i, m in got.items() for g in (m.get("sig"), c.sigs.get((phase, R["rnd"], i, j))) if g and j in dict(g[0]) and c.valid(i, j, g, c.tuples[phase, R["rnd"], i, j])}
            c.handed |= {(phase, R["rnd"], i, j) for i in x["sigs"]}
            if due == "deal":
                x.update(points={i: m["body"][j] for i, m in got.items() if j in m["body"]}, hashes={i: m["hashes"][j] for i, m in got.items() if j in m["hashes"]})
            if due == "long":
                x["shares"] = {i: Q(m["body"], j) for i, m in got.items() if i != j}
            if "layer" in c.t["opts"] and not phase and R["rnd"] >= 3:
                x["view"] = functools.reduce(xor, [g["view"][j] for i, g in c.raw[0].items() if g and j in g.get("view", ())], ZERO)
        return common, private

    def hand(c, j, phase, common, private, chan=None):
        if "layer" in c.t["opts"] and not phase:
            common = common | dict(priv={l: H(x) for l, x in private.items()})
        return common, c.call(j, "reply", chan, phase=phase, common=common, private=private[j])

    def side(c, j, edit, phase=0):
        """A changed reply to a new copy of j. Gives the copy's channel and answer."""
        chan, (common, private) = c.net.rng.bytes(8), c.form(phase)
        c.p[j].copy(c.chan[j], chan)
        edit(common, private)
        return chan, c.hand(j, phase, common, private, chan)[1]

    def reply(c, phase=0, edit=lambda common, private: None, to=None, hold=()):
        R, (common, private) = c.at(phase), c.form(phase)
        edit(common, private)
        got = {j: c.hand(j, phase, common, private) for j in (to or (c.W if c.due(phase) == "commit" else c.group(phase)))}
        c.gave |= dict.fromkeys(got, (phase, R["rnd"]))
        common = next(iter(got.values()))[0]
        c.hist[0, R["rnd"] * (not phase)] = common, private
        if c.due(phase) == "w":
            R["w"] = value(common["list"], 0, c.f)
            R["label"] = "pick", num("c", R["m"], R["w"], 0)
        R["th"], R["rnd"], c.raw[phase], c.flying = H(R["th"], common), R["rnd"] + 1, {}, {j: got[j][1] for j in hold}
        return c.take(phase, {j: g for j, (_, g) in got.items() if j not in hold})

    def upto(c, due, phase=0):
        while c.due(phase) != due:
            c.reply(phase)
        return c

    def request(c, a, m=None, to=None):
        m = m or c.net.rng.bytes(8)
        [c.p[j].approved.add(m) for j in to or c.W]
        th = H(c.B["th"], a, m)
        c.ph[th] = dict(th=th, rnd=1, a=a, m=m)
        c.take(th, {j: c.call(j, "request", a=a, m=m) for j in to or c.W})
        return th

    def end(c, to=None):
        got = {j: c.call(j, "end") for j in to or c.S}
        return {j: c.opened(g) for j, g in got.items()}

    def fail(c, named=(), silent=(), pair=None):
        c.named, c.silent, c.failed = c.named | set(named), c.silent | set(silent), True
        c.pairs |= {pair} if pair else set()

    def serve(c, j, m):
        """A complaint under option 3."""
        phase, rnd, short, c.honest = m["phase"], m["rnd"], False, True
        if (phase, rnd) != c.gave.get(j) and c.keeps("round of the complaint"):
            return None if (phase, rnd) == (0, 7) else c.fail([j])
        for i in m["complaint"]:
            if (phase, rnd, i, j) not in c.tags and c.keeps("a due tag") or (phase, rnd, i, j) in c.handed and c.keeps("no signature handed"):
                return None if c.due(phase) is None else c.fail([j])
        for i in m["complaint"]:
            pair, answer = tuple(sorted((i, j))), c.call(i, "ask", phase=phase, rnd=rnd, to=j)
            if not answer and (phase, rnd) == (0, 2) and c.inv and "opening" in (c.raw[0].get(i) or ()) and c.keeps("no silence after an opening"):
                short = True
                continue
            if not answer:
                return c.fail(silent=[i] if c.keeps("silence goes to the sender") else [i, j])
            c.known().add(pair), c.part.add(pair)
            c.kept |= {(p, r, i, j): g for p, r, g in answer}
            if i in c.settle().named:
                return None
            lst, sig = c.sigs[phase, rnd, i, j]
            c.handed.add((phase, rnd, i, j))
            c.delays += 1
            got = c.call(j, "forward", phase=phase, sender=i, lst=lst, sig=sig)
            many = {x for x in pair if sum(x in p for p in c.known()) > c.f}
            if many:
                return c.fail(many)
        if short:          # the party waits on, and its complaint stays its message
            return None
        if got and "complaint" in got:
            return c.fail([j])
        if rnd + 1 == c.at(phase)["rnd"]:
            c.take(phase, {j: got})

    def keys(c, got):
        """Round 3 under option 2: openings, and ends whose hashes differ."""
        W, deal = c.net, {j: c.hist[j, 2][0]["hashes"] for j in c.S}
        off = [(i, j) for i in c.S for j in deal[i] if deal[i][j] != deal[j][i]] * c.keeps("run keys compared")
        for j, m in got.items():
            if "opening" in m:
                l, c.failed = m["opening"], True
                if H("root", H(c.inv, c.lst), m["root"]) != (c.hashes[j][l] if j in c.hashes else c.hashes[l][j])[0] and c.keeps("root meets its hash"):
                    c.fail([j])
                    continue
                h = H("rk", W.run_key(m["root"], c.rid))
                c.fail([a for a, b in ((j, l), (l, j)) if deal[a][b] != h] + [j] * (deal[l][j] == h and c.keeps("opener with no cause")))
        for i, l in off:
            m = got.get(i, {})
            toward = [m["opening"]] if "opening" in m else m.get("complaint", [])
            c.fail([i] * bool(m and c.keeps("an end must open") and not (toward if c.keeps("toward anyone") else l in toward)))

    def judge(c, phase=0):
        """One round of an honest coordinator. False if the batch has failed."""
        W, R, due = c.net, c.at(phase), c.due(phase)
        for j, m in list(c.last[phase].items()):
            if "complaint" in m and "sign" in c.opts:
                c.serve(j, m)
            elif "complaint" in m and "tagkeys" in c.opts:
                i, key = m["complaint"][0], (m["phase"], m["rnd"], m["complaint"][0], j)
                if H("tagkey", H(c.inv, c.lst), i, j, m["key"]) not in c.hashes[j][i] and c.keeps("tag key meets its hash") or key not in c.tags and c.keeps("a tag was handed"):
                    c.fail([j])
                else:
                    c.fail([j if key in c.tags and c.tags[key] == W.tag(m["key"], *c.tuples[key]) else i])
            elif "complaint" in m:
                c.fail(pair=tuple(sorted((j, m["complaint"][0]))))
            if c.failed and "sign" in c.opts:
                break
        got = c.last[phase]
        if due == "dealt" and c.inv:
            c.keys({j: g for j, g in c.raw[0].items() if g} | got)
            c.silent |= {j for j in c.S if not c.raw[0].get(j)}
        if due is None or c.failed and "sign" in c.opts:
            return not c.failed
        c.silent |= {j for j in c.group(phase) if not c.raw[phase].get(j)}
        for (i, j), (a, m) in itertools.product(c.part, got.items()):
            key = phase, R["rnd"], a, i + j - a
            if a in (i, j) and key in c.tags and not any(g and c.valid(*key[2:], g, c.tuples[key]) for g in (c.sigs.get(key), m.get("sig"))) and c.keeps("a partner signs"):
                c.fail([a])
        c.failed |= bool(c.silent) or len(got) < len(c.group(phase))
        if not c.failed and due == "check" and not tested(dict(f=c.f, sum=c.hist[0, 3][0]["sum"]), dict(due=due), c.form()[0], None):
            c.replay()
        return not c.failed

    def replay(c):
        shown = c.end()
        c.fail(silent=[j for j in c.S if not shown[j]])
        c.fail([j for j in c.S if shown[j] and {l: H("rk", k) for l, k in shown[j]["keys"].items()} != c.hist[j, 2][0]["hashes"]])
        c.pairs |= {(i, j) for i in c.S for j in (shown[i] or {}).get("keys", ()) if i < j and shown[j] and shown[i]["keys"][j] != shown[j]["keys"][i]}
        if c.named or c.silent or c.pairs:
            return
        first = {}
        for j in c.S:
            B, x = dict(j=j, S=c.S, D=c.D, f=c.f, task=c.t, rk=shown[j]["keys"], th=c.rid), None
            for r in (2, 3, 4):
                B["rnd"], m = r, c.hist[j, r][-1 if c.keeps("replay skips complaints") else 0]
                if not all(same(v, m.get(k)) for k, v in body(c.net, B, x).items()):
                    first.setdefault(r, []).append(j)
                    break
                if r < 4:
                    common, private = c.hist[0, r]
                    B["th"], x = H(B["th"], common), dict(common=common, private=private[j])
        c.fail(first[min(first)] if first else [])

    def run(c, phases=1, miss=()):
        """The batch and its phases. Gives the opened responses."""
        c.honest = True
        while not c.failed and c.due() and c.judge():
            c.reply()
        if not c.failed and c.keeps("no phase during a complaint"):
            c.judge()
        [c.call(j, "timeout") for j in c.S if j not in c.W]
        for a in range(phases):
            phase = None if c.failed else c.request(a, b"miss" + c.net.rng.bytes(4) if a in miss else None)
            while phase and c.due(phase) and c.judge(phase) and c.due(phase) != "z":
                c.reply(phase)
            if a in miss and not c.failed and c.keeps("no phase during a complaint"):
                c.judge(phase)
            if not c.failed and a not in miss:
                c.z.append((a, c.ph[phase]["label"][1], value({j: m["body"] for j, m in c.last[phase].items()}, 0, c.f)))
        return c
