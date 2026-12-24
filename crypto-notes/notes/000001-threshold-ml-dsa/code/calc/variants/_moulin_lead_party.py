"""Members of a committee for moulin_lead_inputs.py: the ideal engine, and a party with its end of the channel."""
from _moulin_lead_sets import *

K, WAIT, LIFE, LAST = 4, 10, 150, 6  # attempts; a party's wait for a reply; the life of a batch; the last round of a batch
CAP, ROOM, OPEN = 4, 12, 32  # the largest cap on live runs; live runs, and notes on channels with no task, that the memory of a host bears
def base(ok):
    if not ok:
        raise Refused("base")
def num(*a): return int.from_bytes(H(*a)[:8], "little") % PRIME
def dither(seed, rid, salt): return 2 * int.from_bytes(H("dither", seed, rid, salt)[:8], "little").bit_count() - 64
def audited(rid, salt): return sorted(sorted(range(2 * K), key=lambda p: H("audit", rid, salt, p))[:K])
def rounded(i, p, seed, keys, rid, salt): return (num("mask", p, i, rid, keys) + dither(seed, rid, salt)) % PRIME
def is_int(x): return isinstance(x, int) and 0 <= x < PRIME
def life(s): return LIFE if s.keeps("a batch lives long enough") else 2 * WAIT
def dealers(task, f): return task["W"][:2 * f + 1]


class Ideal:
    """The clock, the engine of a batch (masks, nonces, coins and the residues of the audit), and signatures under group keys."""

    def __init__(I, net): I.net, I.now, I.out, I.masks, I.bad, I.secret, I.kid = net, 0, {}, {}, {}, {}, {}

    def key(I):
        sk, pk = I.net.pair("sig")
        I.secret[pk], I.kid[pk] = int(I.net.rng.integers(1, PRIME)), sk
        return pk

    def outputs(I, rid, f, i):
        r = I.net.rng
        o = I.out.setdefault(rid, dict(m=poly(r, int(r.integers(PRIME)), f), v=[poly(r, int(r.integers(PRIME)), f) for _ in range(K)],
                                       y=[poly(r, int(r.integers(PRIME)), f) for _ in range(K)], b=[bool(r.random() < .58) for _ in range(K)]))
        return dict(m=value(o["m"], i), v=[value(c, i) for c in o["v"]], y=[value(c, i) for c in o["y"]])

    def error(I, rid, p, total, dithers): return (total - sum(m[p] for m in I.masks[rid].values()) - dithers) % PRIME
    def accepts(I, rid, a): return I.out[rid]["b"][a]
    def verifies(I, pk, rid, a, M, z): return I.accepts(rid, a) and a not in I.bad[rid] and z == (I.out[rid]["y"][a][0] + num("c", M, a) * I.secret[pk]) % PRIME


def frame(net, sk, sender, chan, lead, batch, phase, rnd, body, to=0):
    f = dict(sender=sender, to=to, chan=chan, lead=lead, batch=batch, phase=phase, round=rnd, body=body)
    return dict(f, sig=net.sign(sk, f))


def signed(net, vk, fr): return net.valid(vk, fr["sig"], {k: v for k, v in fr.items() if k != "sig"})


class Member(Party):
    """A host with stored shares by the hash of their description. Its link key serves one line."""

    def __init__(s, net, I, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.I, s.shares, s.approved, s.runs, s.newest, s.memory = I, {}, set(), {}, None, {}
        s.leads, s.hellos, s.used, s.opened, s.door = set(), {}, {}, [], s.fresh()  # leads is the list in the setting; opened is a note for the judge
        s.sk, s.lk = net.pair("sig")

    def keeps(s, rule):
        """A cheater runs the same code, and a play changes what it sends."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def restart(s): s.runs, s.approved, s.memory, s.hellos, s.used, s.door = {}, set(), {}, {}, {}, s.fresh()
    def cap(s): return min(CAP, ROOM // (len(s.leads) * len(s.shares))) if s.keeps("the caps fit the room") else CAP
    def stamp(s, a, lead, head): return head + H("door", s.door, a, lead, head)[:20]
    def tags(s, r, label, entry, to): return {j: H("tag", r["sh"]["keys"][j], label, r["i"], j, r["th"], entry) for j in to if j != r["i"]}
    def send(s, r, body):
        r["sent"] = s.I.now
        return frame(s.net, s.sk, r["i"], r["chan"], r["lead"], r["batch"], r["phase"], r["round"], body)

    def auth(s, r, label, entries, tags, senders):
        """The first sender whose tag fails."""
        base(isinstance(tags, dict) and set(tags) == set(senders) - {r["i"]})
        return next((j for j in sorted(tags) if tags[j] != H("tag", r["sh"]["keys"][j], label, j, r["i"], r["th"], entries.get(j))), None)

    @step("desc")
    def report(s, desc):
        sh = s.shares.get(desc)
        base(sh)
        rep = (desc, sh["name"], sh["pk"], sh["old"])
        return sh["i"], rep, s.net.sign(s.sk, "report", rep)

    @step("fr")
    def hello(s, fr):
        """The start of a channel. The party adds the time, fresh bytes and a tag on both under a key of this start, and keeps nothing."""
        sh, own = s.shares.get(fr["body"]["desc"]), s.stamp(fr["chan"], fr["lead"], s.I.now.to_bytes(4, "big") + (s.fresh(8) if s.keeps("bytes of the party in a channel") else bytes(8)))
        base(signed(s.net, fr["lead"], fr) and sh)
        s.need(a_coordinator_from_the_list=fr["lead"] in s.leads)
        if not s.keeps("no memory before the task"):
            s.hellos = {k: t for k, t in s.hellos.items() if s.I.now - t <= WAIT}
            base(len(s.hellos) < OPEN)
            s.hellos[own] = s.I.now
        return frame(s.net, s.sk, sh["i"], fr["chan"], fr["lead"], fr["batch"], 0, 0, dict(bytes=own))

    @step("fr")
    def open(s, fr):
        """The task, on a new channel. The key of the coordinator is noted."""
        task, end, s.runs = fr["body"], (fr["chan"], fr["lead"]), {k: r for k, r in s.runs.items() if s.I.now - r["born"] <= life(s)}
        s.used = {k: t for k, t in s.used.items() if s.I.now - t <= WAIT}
        a, own = fr["chan"][:32], fr["chan"][32:]
        sh = s.shares.get(task["desc"])
        base(signed(s.net, fr["lead"], fr) and sh and sh["name"] == task["name"] and sh["pk"] == task["pk"])
        s.need(the_tag_of_a_channel=own == s.stamp(a, fr["lead"], own[:12]), a_channel_expires=s.I.now - int.from_bytes(own[:4], "big") <= WAIT,
               one_run_for_each_channel=end not in s.used, the_task_names_this_line=fr["to"] == sh["i"])
        S, W, G, f = task["S"], task["W"], task["G"], sh["f"]
        base(rising(S) and sh["i"] in S and S[0] >= 1 and S[-1] <= sh["N"] and W == S[:len(W)] and len(W) >= sh["T"] and rising(G) and set(G) <= set(W) and len(G) == (sh["T"] if sh["helped"] else len(W)))
        s.need(**{"2f + 1 holders": len(W) >= 2 * f + 1})
        mine = [r for r in s.runs.values() if r["lead"] == fr["lead"] and (r["task"]["desc"] == task["desc"] or not s.keeps("a cap for each description"))]
        if len(mine) >= s.cap() and s.keeps("a cap for each coordinator"):
            s.drop(mine[0])
        base(len(s.runs) < ROOM)
        s.used[end] = s.I.now
        r = dict(sh=sh, i=sh["i"], task=task, chan=fr["chan"], lead=fr["lead"], batch=fr["batch"], phase=0, round=1, born=s.I.now, phases={},
                 nonce=s.fresh(), seeds=[s.fresh() for _ in range(2 * K)] if sh["i"] in dealers(task, f) else [])
        s.runs[fr["chan"], fr["lead"]] = s.newest = r
        return s.send(r, dict(nonce=r["nonce"], seeds=[H("seed", x) for x in r["seeds"]]))

    def find(s, fr):
        """The run of a frame from the coordinator. A frame that fails these tests is dropped and changes nothing."""
        r = s.runs.get((fr["chan"], fr["lead"])) if s.keeps("a reply names its channel") else next((x for x in reversed(s.runs.values()) if x["lead"] == fr["lead"]), None)
        base(r)
        s.need(a_reply_comes_from_its_coordinator=lambda: signed(s.net, r["lead"], fr), a_reply_names_its_batch=fr["batch"] == r["batch"], a_reply_names_its_receiver=fr["to"] == r["i"])
        late = s.I.now - r["born"] > life(s) or r["round"] <= LAST and s.I.now - r["sent"] > WAIT
        if late:
            s.drop(r)
        base(not late)
        return r

    def drop(s, r): s.runs = {k: x for k, x in s.runs.items() if x is not r}

    def failed(s, r, j):
        s.drop(r)
        return s.send(r, ("complaint", j))

    @step("fr")
    def reply(s, fr):
        r = s.find(fr)
        x = r["phases"].get(fr["phase"]) if fr["phase"] else r
        if not s.keeps("a reply names its phase"):
            x = list(r["phases"].values())[-1] if r["phases"] else r
        base(x and x["round"] <= LAST)
        s.need(a_reply_names_its_round=fr["round"] == x["round"])
        if fr["body"] == "End":
            y = r if s.keeps("End names its batch") else s.newest
            base(x is r and r["round"] >= 2 and "keys" in y)
            s.drop(r), s.drop(y)
            return s.send(dict(r, round=100 + r["round"]), dict(seeds=y["seeds"], keys=y["keys"]))
        try:
            return s.batch(r, **fr["body"]) if x is r else s.online(r, x, **fr["body"])
        except (Refused, KeyError, TypeError, IndexError):
            s.drop(r)
            raise Refused("base")

    def batch(s, r, common, private):
        t, i, n, f = r["task"], r["i"], r["round"], r["sh"]["f"]
        S, W = t["S"], t["W"]
        base(n == 1 or set(common) - {"next"} == ({"salt"} if n < 4 else {"list"} if n == 6 else set()))  # Form and Own come before Auth
        base(n < 6 or list(common["list"]) == W and common["list"][i] == r["own"])
        if n in (3, 5, 6) and i in W:
            j = s.auth(r, n, common["list"] if n == 6 else {}, private, W if n == 6 else S)
            if j:
                r["round"] += 1
                return s.failed(r, j)
        if n == 1:
            base(list(common) == S and common[i] == r["nonce"])
            r["rid"] = r["th"] = H(t, common)
            r["batch"] = r["rid"] if s.keeps("rid names the batch") else r["batch"]
            r["keys"] = {j: H("run", r["sh"]["keys"][j], r["rid"]) for j in S if j != i}
        else:
            r["th"] = H(r["th"], common)
        r["round"] += 1
        if n == 1:
            return s.send(r, dict(keys={j: H("key", k) for j, k in r["keys"].items()}))
        if n == 2:
            s.I.masks.setdefault(r["rid"], {})[i] = [num("mask", p, i, r["rid"], r["keys"]) for p in range(len(r["seeds"]))] or [0] * (2 * K)
            return s.send(r, dict(vals=[rounded(i, p, x, r["keys"], r["rid"], common["salt"]) for p, x in enumerate(r["seeds"])], tags=s.tags(r, 3, None, W)))
        if n == 3:
            return s.send(r, dict(open={p: r["seeds"][p] for p in audited(r["rid"], common["salt"])} if r["seeds"] else {}))
        if n == 4:
            del r["keys"], r["seeds"]
            out = s.send(r, dict(tags=s.tags(r, 5, None, W)))
            if i not in W:
                s.drop(r)
            return out
        if n == 5:
            r["out"] = s.I.outputs(r["rid"], f, i)
            own = [(r["sh"]["x"] - r["out"]["m"]) % PRIME]
            r["own"] = own
            return s.send(r, dict(share=own, tags=s.tags(r, 6, own, W)))
        base(fits({j: v[0] for j, v in common["list"].items()}, f))
        s.opened.append((r["rid"], at({j: v[0] for j, v in common["list"].items()}, 0)))
        s.memory[r["rid"], "party" if s.keeps("the batch of its own role") else ""] = r["left"] = set(range(K))

    @step("fr")
    def request(s, fr):
        r = s.find(fr)
        I, M, kind = fr["body"]["I"], fr["body"]["M"], fr["body"]["kind"]
        base("left" in r and fr["phase"] not in r["phases"] and ((r["sh"]["name"], M) in s.approved or r["i"] not in r["task"]["G"]) and I and rising(I) and set(I) <= r["left"])
        r["left"] -= set(I)
        x = r["phases"][fr["phase"]] = dict(r, phase=fr["phase"], round=1, th=H(r["th"], I, M, kind), I=I, M=M)
        W, z = r["task"]["W"], [(r["out"]["y"][a] + num("c", M, a) * r["sh"]["x"]) % PRIME for a in I]
        x["z"] = z
        if kind == 6:
            return s.send(x, dict(tags=s.tags(x, 1, None, W)))
        pad = lambda k: sum((1 if j > r["i"] else -1) * num("pad", r["sh"]["keys"][j], x["th"], k) for j in W if j != r["i"])
        x["round"] = LAST + 1
        return s.send(dict(x, round=1), dict(terms=[(weight(W, r["i"]) * v + pad(k)) % PRIME for k, v in enumerate(z)]))

    def online(s, r, x, common, private):
        W, n = r["task"]["W"], x["round"]
        base(s.I.now - x["sent"] <= WAIT and set(common) == ({"list"} if n == 2 else set()))
        base(n == 1 or list(common["list"]) == W and common["list"][r["i"]] == x["own"])
        j = s.auth(x, n, common["list"] if n == 2 else {}, private, W)
        x["round"] += 1
        if j:
            s.drop(r)
            return s.send(x, ("complaint", j))
        x["th"] = H(x["th"], common)
        if n == 1:
            x["own"] = [r["out"]["v"][a] for a in x["I"]]
            return s.send(x, dict(share=x["own"], tags=s.tags(x, 2, x["own"], W)))
        L = common["list"]
        base(all(fits({j: v[k] for j, v in L.items()}, r["sh"]["f"]) for k in range(len(x["I"]))))
        left, x["round"] = [k for k, a in enumerate(x["I"]) if s.I.accepts(r["rid"], a)], LAST + 1
        return s.send(dict(x, round=3), dict(share=[x["z"][k] for k in left])) if left else None
