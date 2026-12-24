"""Key generation on a chain with erasure and with the signed round (proofs/adaptive-gyre.md, Table D), for adaptive_chain_inputs.py.

It keeps the steps and tests of _lasting_key_launch.py. Here a run starts from two seeds, lists the secrets that it holds, and erases them one by one.
The names of the rules of Tables D and E start with "new". The rules of the base stay in force, and their plays stand in lasting_key_tied.py.
"""
from _lasting_key_launch import *
from _lasting_key_moves import Coins


class Ours(set):
    def add(s, rule): return rule.startswith("new ") and super().add(rule)


class Chain(Coins):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.round = Ours(), False
        n.masks, n.shown, n.opening, n.seeds = {}, {}, {}, []      # notes for the judges, which no party and no move reads

    def join(n, a, b, *label):
        """A hash of two keys."""
        out = flow(32, "join", a, b, label)
        n.rule((a, b), out)
        return out

    def keypair(n, sk):
        n.sks[flow(32, "kem", sk)] = sk
        return sk, flow(32, "kem", sk)


class Seeded(Run):
    def __init__(r, s, K, S, f, start, given=None):
        super().__init__(s, K, S, f, start)
        n, a, b = s.net, s.bytes(), s.bytes()
        top = n.join(n.join(a, s.seed, start), b)
        r.open, r.closed = given or n.F(top, "open"), n.F(top, "closed")
        r.coins, r.kept, r.bar = [n.F(r.open, "coin", i) for i in range(2)], n.F(r.closed, "kept"), False
        r.live = dict(open=r.open, closed=r.closed, kept=r.kept)      # what a fall shows of this run
        n.seeds += [r.open] * (not s.corrupt)
        if not s.keeps("new fresh bytes go"):
            r.live["fresh"] = a, b

    def greet(r):
        n = r.n
        keys = {j: n.keypair(n.F(r.open, "key", j)) for j in r.peers if j < r.me}
        body = dict(seed=H(r.open), coins=[H(c) for c in r.coins], keys={j: ek for j, (_, ek) in keys.items()})
        first = (yield dict(entry=dict(body=body, sig=r.s.sign("first", r.view, r.me, body))))["entries"]
        r.s.need(first_signed=lambda: all(r.s.valid(r.K[j - 1], e["sig"], "first", r.before, j, e["body"]) for j, e in first.items()))
        r.rid, r.first = r.view, {j: e["body"] for j, e in first.items()}
        coins = {j: n.F(r.open, "kem", r.rid, j) for j in r.peers if j > r.me}
        out = {j: n.encaps(r.first[j]["keys"][r.me], x) for j, x in coins.items()}
        got = (yield dict(entry={j: ct for j, (ct, _) in out.items()}))["entries"]
        ss = {j: out[j][1] if j > r.me else n.decaps(keys[j][0], got[j][r.me]) for j in r.peers}
        r.pair = {j: n.F(x, "pair", r.rid) for j, x in ss.items()}
        r.live |= dict(pair=r.pair, coins=coins, keys=[dk for dk, _ in keys.values()], plain=ss)

    def wipe(r):
        for item, rule in (("open", "open seed goes"), ("closed", "closed seed goes"), ("pair", "pair seeds go"), ("coins", "kem coins go"), ("keys", "kem keys go"), ("plain", "plaintexts go"), ("pads", "pads go"),
                           ("zeros", "zeros go"), ("mask", "mask goes"), ("dealing", "dealing goes"), ("shares", "engine shares go"), ("points", "engine points go"), ("openings", "openings go")):
            if r.s.keeps("new " + rule):
                r.live.pop(item, None)


class Maker(Founder):
    def bytes(s):
        """32 bytes of the source of the host."""
        if s.keeps("new source forgets"):
            return s.fresh()
        s.mem["drawn"] = s.mem.get("drawn", 0) + 1
        return s.net.F(s.mem.setdefault("source", s.fresh()), s.mem["drawn"])

    @step("link", "lk", "hand", "number", "S", "nonce")
    def generate(s, link, lk, hand, number, S, nonce):
        K = s.list[0]
        s.linked(link, lk, hand, number, S, nonce)
        s.need(coordinator_of_the_number=link == K[number % len(K)], cap=number < CAP, rising=number > s.store.get("number", -1), reached=s.height >= number * SPAN,
               set_in_first=lambda: all(1 <= j <= len(K) for j in S) and place(K, s.vk) in S, set_once=rising(S), set_size=len(S) == quorum(K))
        s.store["number"] = number
        r = Seeded(s, K, S, faults(K), (s.net.chain, K, S, link, number, nonce), getattr(s, "given", None))
        r.coordinator, r.number = link, number
        return s.begin(("key", number), r, s.making(r))

    def said(s, view): return "round" if s.net.on("new round context") else "commit", view if s.net.on("new view signed") else b""

    def round(s, r):
        """The signed round."""
        view, r.bar = r.view, True
        got = (yield dict(entry=dict(sig=s.lie.get("round") or s.sign(*s.said(view)))))["entries"]

        def holds(j, e):
            keys = [r.K[j - 1]] if s.keeps("new own place") else [r.K[i - 1] for i in r.S]
            keys += [] if s.keeps("new listed key") else [e.get("vk")]
            return any(s.valid(vk, e["sig"], *s.said(view if s.keeps("new own view") else e.get("view", view))) for vk in keys)
        if not s.corrupt and sum(not holds(j, e) for j, e in got.items()) > (0 if s.keeps("new all sign") else 1):      # without the rule one signature may fail
            raise Refused("new all sign")

    def making(s, r):
        n, S = s.net, sorted(r.L)
        yield from r.greet()
        yield from r.deal(7 + 2 + 4 + 1, 4)
        if n.round and n.on("new round first"):
            yield from s.round(r)
        (s1, s2, e1, e2, me), (g, h, m, a) = r.take(5), r.numbers[:4]
        r.key, k = vec([s1, s2]), r.draw(2, "mask")
        kept = vec([e1, e2, me]) * r.L[r.me] + r.zero(3, "zero on listed values", "tie")
        head = np.concatenate([-k, r.draw(2, "seed and mask")])
        coef = [head] + [r.draw(4, "coef", i) for i in range(r.f)]
        r.live |= dict(mask=k, dealing=[value(coef, j) for j in S], shares=kept, points=vec(r.forms), zeros=kept - vec([e1, e2, me]) * r.L[r.me],
                       pads=[r.stream(r.pair[j], 4, "deal", *x) for j in r.peers for x in ((r.me, j), (j, r.me))])
        n.masks.setdefault((r.number, r.me), k)
        jobs = [(Lin(1), s1 + e1, Lin(0)), (Lin(1), s2 + e2, Lin(0)), (g, h, m), (Lin(1), m, Lin(0))]
        toward = [value(coef, j) + r.stream(r.pair[j], 4, "deal", r.me, j) if j != r.me else vec([0] * 4) for j in S]
        got = yield dict(entry=k - kept[:2], terms=np.concatenate([r.terms(jobs)] + toward))
        r.note(jobs, got["sums"][:4])
        r.test, listed, at = (const(got["sums"][2] + got["sums"][3]), g, h), got["entries"], 4 + 4 * S.index(r.me)
        s.need(key_test=r.test[0] is not None and r.test[0] % 4 != 0)
        shift = got["sums"][:2] + sum(listed.values())
        point = got["sums"][at:at + 4] + value(coef, r.me) - sum(r.stream(r.pair[i], 4, "deal", i, r.me) for i in r.peers)
        o = [n.F(r.open, "key opening", i) for i in range(2)]
        o = [n.F(r.open, "opening", 0), n.F(r.open if n.on("new openings apart") else o[0], "opening", 1)] + o
        mine = np.concatenate([head, kept[2:]])
        r.live["openings"], own = o[:2], dict(dealer=n.commit(mine, o[0]), point=n.commit(point, o[1]), keys=[n.commit(point[:2], o[2]), n.commit(point[2:3], o[3])])
        n.shown.setdefault((r.number, r.me), own["dealer"]), n.opening.setdefault((r.number, r.me), o[1])
        coms = (yield dict(entry=own))["entries"]
        if n.round and not n.on("new round first"):
            yield from s.round(r)
        c, low = (yield from r.coin(0)), int(n.on("weights from the coin"))      # as in the base: without the rule the first value has the weight 1, as the mask has
        st = lambda j, e: (dict(com=coms[j]["dealer"], g=c, low=low, row=e["dealer"], tie=e["tie"], listed=listed[j]), dict(com=coms[j]["point"], keys=coms[j]["keys"], g=c, low=low, row=e["point"]))
        e = dict(dealer=row(c, head[:3], head[3], low), tie=row(c, -head[:2] - listed[r.me], kept[2], low), point=row(c, point[:3], point[3], low))
        source = r.closed if n.on("new later seed apart") else r.kept
        e["proofs"] = [n.prove(dealt, st(r.me, e)[0], (mine, o[0]), n.F(source, "proof", 0)), n.prove(held, st(r.me, e)[1], ((point, o[1]), o[2], o[3]), n.F(source, "proof", 1))]
        job = [(Lin(1), row(c, [e1, e2], me, low), Lin(0))]
        got = yield dict(entry=e, terms=r.terms(job))
        r.note(job, got["sums"])
        E = got["entries"]
        s.need(proofs_of_dealers=lambda: all(n.holds(dealt, st(j, x)[0], x["proofs"][0]) for j, x in E.items()), proofs_of_receivers=lambda: all(n.holds(held, st(j, x)[1], x["proofs"][1]) for j, x in E.items()),
               row_degree=lambda: fits({j: x["point"] for j, x in E.items()}, r.f), row_at_zero=lambda: same(read({j: E[j]["point"] for j in S[:r.f + 1]}), sum(x["dealer"] for x in E.values())),
               rows_on_the_engine=lambda: same(got["sums"][0], sum(x["tie"] for x in E.values())))
        yield from r.check(a)
        fields = dict(number=r.number, S=tuple(r.S), view=r.view, shift=shift, keys={j: coms[j]["keys"] for j in S})
        s.store.setdefault("runs", {})[name(fields)] = dict(fields=fields, point=point[:3], o=o[2:], coins=r.kept, more=[] if s.keeps("new two openings stored") else o[:2])
        n.truth.setdefault(name(fields), {})[r.me] = (r.key, r.test, s.corrupt)
        r.signed = True
        if s.keeps("new erase with the signature"):
            r.wipe()
        yield dict(entry=s.sign("commit", name(fields)), fields=fields)

    def pick(s, **msg):
        [r.wipe() for r in s.mem.values() if isinstance(r, Run) and r.signed]
        return super().pick(**msg)

    def reply(s, **msg):
        """A failed check brings an exit, but after the signed round it erases the run."""
        r = s.mem.get(msg["tag"])
        was = r and r.program
        out = super().reply(**msg)
        if out is None and was and r.program is None:
            del s.mem[msg["tag"]]
            if not r.signed and not (r.bar and s.keeps("new silent at a failure")):
                return dict(exit=r.open)
        elif out is None and was and r.bar and not s.keeps("new other refusals close nothing"):
            del s.mem[msg["tag"]]
        return out

    @step("tag")
    def exit(s, tag):
        r = s.mem.get(tag)
        if r is None:
            raise Refused("no run")
        s.need(no_exit_after_signing=not r.signed, new_no_exit_after_the_round=not r.bar)
        if s.keeps("new exit ends the run"):
            del s.mem[tag]
        return dict(exit=r.open)

    def fall(s):
        """The adversary gets keys, store and memory."""
        s.net.tell(s.sk, s.lsk, s.seed)
        s.net.show([s.store, s.mem, [r.live for r in s.mem.values() if isinstance(r, Run)]])


class Lead(Party):
    """What an honest coordinator finds at the signed round."""

    def __init__(s, net, K, S, view):
        super().__init__(net, "lead")
        s.K, s.S, s.view, s.took, s.named = K, S, view, set(), set()

    @step("j", "sig")
    def take(s, j, sig):
        if s.keeps("new lead tests") and not s.net.valid(s.K[j - 1], sig, s.net.chain, "round", (s.view,)):
            s.named.add(j)
        else:
            s.took.add(j)

    @step("exits", "missing")
    def give_up(s, exits, missing):
        """The parties that it counts as silent, after it has asked all to exit. missing holds the signers whose next message did not come."""
        owing = set(s.S) - s.named - (s.took if s.keeps("new signer owes no exit") else set())
        return sorted(owing - set(exits) | (set(missing) if s.keeps("new later silence counts") else set()))


def start(n, N, C, signed=False):
    ms = machines(n, N, C, Maker)
    K, n.truth, n.round = committee(ms), {}, signed
    for m in ms:
        m.list, m.height, m.wider, m.links = [K], 99, K, {x.vk: x.lk for x in ms}
    return ms, K


def lead(n, ms, K, num, before=None, change=None, stop=99):
    """One run on the first T places. before(k, who, log) acts ahead of reply k, and change(k, messages) rewrites what the coordinator took. It gives the last messages."""
    S, link, tag = tuple(range(1, quorum(K) + 1)), K[num % len(K)], ("key", num)
    who = {j: ms[j - 1] for j in S}
    msgs, log = {j: ask(ms, m, num, S) for j, m in who.items()}, []
    for k in range(1, stop):
        n.show(msgs)
        if any(x is None or "exit" in x for x in msgs.values()) or all("fields" in x for x in msgs.values()):
            break
        msgs = change(k, msgs) if change else msgs
        terms = [x["terms"] for x in msgs.values() if "terms" in x]
        if before and before(k, who, log) is False:
            break
        log.append({j: dict(tag=tag, link=link, entries={i: msgs[i].get("entry") for i in S}, sums=sum(terms) if terms else None, parts={i: x["parts"][j] for i, x in msgs.items() if j in x.get("parts", {})}) for j in S})
        msgs = {j: who[j].reply(**log[-1][j]) for j in S}
    return n.show(msgs)


def record(out): return all(x and "fields" in x for x in out.values()) and dict(fields=out[1]["fields"], sigs={j: x["entry"] for j, x in out.items()})


def ghost(n, ms, j, num, seed, log):
    """The adversary plays party j from the seed of its exit and the replies so far."""
    x, K = Maker(n, "ghost", True), ms[0].list[0]
    x.vk, x.own, x.given, x.list, x.height, x.wider, x.links = K[j - 1], x.vk, seed, [K], 99, K, ms[0].links
    ask(ms, x, num, tuple(range(1, quorum(K) + 1)))
    [x.reply(**rep[j]) for rep in log]
    return x
