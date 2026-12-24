"""Operators, hosts and processes of helped Whiteout (Table A of proofs/whiteout-helped.md). The steps of a batch come from the toy on variants."""
from _whiteout_variants import Base, Proc
from _whiteout_variants_lead import Group, head
from _whiteout_variants_values import World
from _inputs_kit import H, Refused, step

FIVE = head(sizes=((4, "merge"),), T=2, N=5, f=1)
gives = lambda disk: H("key", *[disk[0]["rec"][x] for x in ("head", "rho", "t")])


class Own(set):
    """The rules of Tables A and B. Other rules are played in whiteout_variants_inputs.py."""

    def add(s, x): x[:3] in ("op ", "co ") and super().add(x)


class Field(World):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.met = Own()


class Site:
    """What lasts at one operator: its keys, terms and entries, its disks with all copies, the processes and starts under way, and their words on failed writes, on the way or stored. open names the process of the operator that opened a mark, and flight holds, for each disk to which a copy is under way, the act that lands it."""

    def __init__(x, w): x.sk, x.vk, x.path, x.terms, x.entry, x.hosts, x.copies, x.running, x.starting, x.words, x.open, x.ops, x.flight, x.heard = *w.pair("sig"), w.rng.bytes(32), {}, {}, {}, [], {}, {}, [], {}, [], {}, []


class Run(Proc):
    def __init__(s, op, at, mark):
        super().__init__(op.net, op.site.hosts[at], at[0], op.corrupt or at[1] in op.site.bad)
        s.path = op.path(at)
        s.op, s.at, s.mark, s.blind = op, at, mark, False

    def seed(s): return s.fresh() if s.corrupt or s.keeps("op seeds apart") else H("source", s.kid, s.i, s.last[0], s.ctr)
    def end(s): s.up, s.nonce, s.held = False, None, {}

    def write(s, **book):
        """With blind set, the write passes and the process does not learn it."""
        word = dict(kid=s.at[0], i=s.at[1], held=s.last[0], tried=H("link", s.last[0], dict(s.last[1], **book)))
        try:
            super().write(**book)
        except Refused:
            s.op.site.words.append(dict(word, known=True))
            raise
        s.op.site.copies.append(s.host.disk[s.kid])
        if s.blind:
            s.end(), s.op.site.words.append(dict(word, known=False))
            raise Refused("write")

    @step("rid", "tags")
    def confirm(s, rid, tags):
        x = s.held.get(rid)
        s.base(x)
        s.need(op_tags_first=all(tags.get(j) == s.tag("dealt", rid, j, s.i) for j in x["M"] if j != s.i))
        x["ready"] = True
        return dict(kid=s.kid, i=s.i, rid=rid, name=s.mark, tag=s.net.F(s.path, "notice", s.kid, s.i, rid, s.mark))


class Op(Base):
    """One process of an operator. crash ends it after the first write of a restore, marked runs other steps just after this write, slow just before the copy to the disk begins, and flying while it is under way."""

    def __init__(s, net, o, site, corrupt=False):
        super().__init__(net, "operator %d" % o, corrupt)
        s.o, s.site, s.asked, s.loaded, s.crash, s.slow, s.flying = o, site, {}, dict(site.entry), False, None, None
        s.heard, s.hand, s.marked = [], set(), None
        site.ops.append(s)

    def own(s, kid): return [i for i, o in s.site.terms[kid]["ops"].items() if o == s.o]
    def path(s, at): return s.net.F(s.site.path, s.net.shapes("op path of place") and at)
    def shut(s, at): return at not in s.site.open and (at in s.site.entry or not s.keeps("op missing entry"))

    def g(s, kid):
        h = next(x.disk[kid][0]["rec"]["head"] for (k, _), x in s.site.hosts.items() if k == kid)
        (m, rule), = h["sizes"]
        return 0 if rule == "split" and s.keeps("op no turn on split") else 2 * m - h["N"] - h["f"] - 1

    def put(s, at, state, name=None): s.site.entry[at] = s.loaded[at] = (state, name)

    def get(s, at):
        book = s.site.entry if s.keeps("op reads store") else s.loaded
        return book.get(at) or ("mark" if s.keeps("op missing entry") else "clear", None)

    def known(s, kid, i=None): s.base(kid in s.site.terms and (i is None or i in s.own(kid)))

    def string(s, x):
        key, terms, to = [x["kind"] == "ask" or s.net.shapes("op %s in answer" % y) for y in ("key", "terms", "receiver")]
        return x["kind"], key and x["kid"], terms and x["digest"], x["by"], to and x["to"], x["req"], x.get("states")

    def word(s, **x): return dict(x, by=s.o, sig=s.net.sign(s.site.sk, *s.string(dict(x, by=s.o))))
    def true(s, kid, x): return s.net.valid(s.site.terms[kid]["keys"].get(x["by"]), x["sig"], *s.string(x))

    @step("terms")
    def take(s, terms):
        kid, named = terms["kid"], terms["named"]
        s.base(terms["rule"] in (1, 2) and len(set(named)) == len(named) and set(named) <= terms["ops"].keys())
        s.need(op_named_at_most_g=len(named) <= s.g(kid), op_terms_once=kid not in s.site.terms)
        new, s.site.terms[kid] = kid not in s.site.terms, terms
        [s.put((kid, i), "clear") for i in s.own(kid) if new and not s.keeps("op entry with first disk")]
        return True

    def first(s, at, host):
        """The act in which the host stores the first disk."""
        s.site.hosts[at] = host
        s.site.copies.append(host.disk[at[0]])
        s.put(at, "clear")

    @step("copy")
    def reload(s, copy):
        """The store of entries is lost, and a copy of it is at hand."""
        s.site.entry.clear(), s.site.open.clear()
        [s.put(at, *x) for at, x in copy.items() if not s.keeps("op store never back")]
        return True

    def words(s, at): return [x for book in (s.site.words, s.site.heard, s.heard) for x in book if (x["kid"], x["i"]) == at]

    def forget(s, at):
        """The words on this place go in the act that restores it, or writes its mark or bar. A spare drops its own word alone."""
        for book in (s.site.words, s.site.heard, s.heard):
            book[:] = [x for x in book if (x["kid"], x["i"]) != at]

    def mark(s, at):
        state, name = s.get(at)
        s.put(at, "turn" if state == "turn" else "mark", s.fresh() if s.keeps("op fresh name") or not name else name)
        s.site.open[at] = s
        s.forget(at)

    def end(s, at, processes=True, starts=True):
        """It waits for a copy that is under way, which lands before the step goes on."""
        if processes:
            [p.end() for p in s.site.running.pop(at, [])]
        if starts:
            s.site.starting = {k: v for k, v in s.site.starting.items() if v[0] != at}
        if s.keeps("op end waits for copies"):
            [land() for land in list(s.site.flight.get(at, []))]

    @step("kid", "i", "n")
    def restore(s, kid, i, n):
        """n picks among all copies that the operator holds."""
        s.known(kid, i)
        at, t, copy = (kid, i), s.site.terms[kid], s.site.copies[n]
        s.base(gives(copy) == kid)
        s.need(op_named=t["rule"] == 2 or i in t["named"], op_own_disk=copy[0]["i"] == i)
        return s.lay(at, copy)

    def lay(s, at, copy=None):
        """The acts of a restore, on a copy or on the disk as it stands."""
        kid, t, named = at[0], s.site.terms[at[0]], []

        def land():
            if land in s.site.flight.get(at, []):
                s.site.hosts[at].disk[kid] = copy or s.site.hosts[at].disk[kid]
                s.site.flight[at].remove(land)

        def change():
            slow, flying, s.slow, s.flying = s.slow, s.flying, None, None
            slow and slow()
            s.site.flight.setdefault(at, []).append(land)
            flying and flying()
            land()
            if not s.keeps("op store apart"):
                s.put(at, "clear"), s.site.open.pop(at, None)
        if t["rule"] == 1:
            change()
            at in s.site.entry or s.keeps("op clear under rule 1") and s.put(at, "clear")
            s.forget(at)
            return True
        s.need(op_one_restore=at not in s.site.open or s.site.open[at].crash, op_missing_waits=at in s.site.entry or all(o.crash for o in s.site.ops if o is not s or at in s.hand),
               op_no_copy_in_flight=not s.site.flight.get(at))
        order = [lambda: (s.mark(at), named.append(s.get(at)[1])), lambda: (s.end(at, s.keeps("op ends processes"), s.keeps("op ends starts")), change())]
        first, second = order if s.keeps("op mark first") else order[::-1]
        s.hand.add(at)
        first()
        s.base(not s.crash, "crash")
        marked, s.marked = s.marked, None
        marked and marked()
        second()
        s.hand.discard(at)
        s.base(not s.crash and s.site.open.get(at) is s and s.get(at)[1] == named[0], "crash")
        s.site.open.pop(at)
        return True

    @step("kid", "i", "held", "tried", "known")
    def failed(s, kid, i, held, tried, known):
        """It gives True once it has acted. A restore that has to wait gives None, and the word stays."""
        s.end((kid, i))
        t, link = s.site.terms[kid], s.site.hosts[kid, i].disk[kid][1][0]
        spared = s.keeps("op reads link") and (link == tried or not known and link == held)
        if spared or not s.keeps("op failed write"):
            return True
        if t["rule"] == 2 or i in t["named"]:
            return s.lay((kid, i))
        s.put((kid, i), "bar")
        return True

    def hear(s):
        while s.site.words:
            (s.site.heard if s.keeps("op word stored") else s.heard).append(s.site.words.pop(0))

    def listen(s):
        s.hear()
        for words in (s.site.heard, s.heard):
            for x in list(words):
                x in words and s.failed(**x) and x in words and words.remove(x)

    @step("kid", "i")
    def ask(s, kid, i):
        s.known(kid, i)
        t, (state, name) = s.site.terms[kid], s.get((kid, i))
        s.base(t["rule"] == 2 and state != "turn")
        s.need(op_ask_after_mark=state == "mark" and name, op_open_mark=s.shut((kid, i)))
        req = s.fresh() if s.keeps("op fresh request") else H("request", kid, i)
        s.asked[kid, i] = req, name
        return {o: s.word(kind="ask", kid=kid, digest=H(t), to=o, req=req) for o in t["keys"] if o != s.o}

    @step("kind", "kid", "digest", "by", "to", "req", "sig")
    def answer(s, **x):
        s.known(x["kid"])
        t = s.site.terms[x["kid"]]
        s.base(x["kind"] == "ask" and x["to"] == s.o and len(x["req"]) == 32 and t["rule"] == 2)
        s.need(op_request_signed=s.true(x["kid"], x), op_same_terms=x["digest"] == H(t))
        counted = {"turn"} | ({"mark"} if s.keeps("op mark counts") else set()) | (set() if s.keeps("op bar not counted") else {"bar"})
        return s.word(kind="answer", kid=x["kid"], digest=H(t), to=x["by"], req=x["req"], states={i: s.get((x["kid"], i))[0] in counted for i in s.own(x["kid"])})

    @step("kid", "i", "answers")
    def count(s, kid, i, answers):
        s.base((kid, i) in s.asked)
        (req, name), t, clear, busy = s.asked[kid, i], s.site.terms[kid], set(), set()
        for x in answers:
            tests = [("answer signed", s.true(kid, x)), ("this request", x["req"] == req), ("key in answer", x["kid"] == kid), ("terms in answer", x["digest"] == H(t)), ("receiver in answer", x["to"] == s.o)]
            if x["kind"] == "answer" and all([ok or not s.keeps("op " + rule) for rule, ok in tests]):
                [(busy if r else clear).add(j) for j, r in x["states"].items() if t["ops"].get(j) == x["by"] or not s.keeps("op named operator")]
        others = {j for j in t["ops"] if j not in s.own(kid) and j not in clear and (s.keeps("op silence counts") or j in busy)}
        mine = {j for j in s.own(kid) if s.get((kid, j))[0] in ("mark", "turn") and s.keeps("op own places")} | {i}
        state, now = s.get((kid, i))
        s.need(op_at_most_g=len(others | mine) <= s.g(kid), op_mark_stands=state == "mark" and name == now, op_open_mark=s.shut((kid, i)))
        s.put((kid, i), "turn", now or name)
        return True

    @step("kid", "i")
    def bar(s, kid, i):
        s.known(kid, i)
        s.base(s.get((kid, i))[0] in ("mark", "turn") and s.site.terms[kid]["rule"] == 2)
        s.need(op_bar_without_turn=s.get((kid, i))[0] == "mark")
        s.need(op_open_mark=s.shut((kid, i)))
        s.keeps("op bar ends processes") and s.end((kid, i))
        s.put((kid, i), "bar"), s.forget((kid, i))
        return True

    @step("kid", "i")
    def begin(s, kid, i):
        """The first half of a start, at the host."""
        s.known(kid, i)
        s.keeps("op one process") and s.end((kid, i))
        s.keeps("op words before start") and s.listen()
        s.need(op_words_before_start=not s.words((kid, i)))
        state, name = s.get((kid, i))
        s.need(op_no_start_on_bar=state != "bar", op_no_start_without_turn=state != "mark", op_open_mark=s.shut((kid, i)))
        n = s.fresh()
        s.site.starting[n] = (kid, i), name if state == "turn" else None
        return n

    @step("n")
    def ours(s, n):
        """The test on the disk that a start is about to read. A refusal ends the start."""
        at, mark = s.site.starting.pop(n)
        disk = s.site.hosts[at].disk[at[0]]
        s.base(gives(disk) == at[0])
        s.need(op_own_disk_at_start=disk[0]["i"] == at[1])
        s.site.starting[n] = at, mark
        return True

    def finish(s, n):
        if n in s.site.starting and s.ours(n=n):
            p = Run(s, *s.site.starting.pop(n))
            s.site.running.setdefault(p.at, []).append(p)
            p.approved.add(b"m")
            return p

    @step("kid", "i", "rid", "name", "tag")
    def notice(s, kid, i, rid, name, tag):
        s.known(kid, i)
        s.need(op_own_path=tag == s.net.F(s.path((kid, i)), "notice", kid, i, rid, name))
        state, now = s.get((kid, i))
        s.base(state == "turn")
        s.need(op_name_in_notice=name == now)
        s.put((kid, i), "clear")
        return True

    @step("kid", "i")
    def timer(s, kid, i):
        s.need(op_no_timer=False)
        s.put((kid, i), "clear")
        return True


class Key(Group):
    """One key with its operators. owner maps places to operators, and odd gives some operators other terms."""

    def __init__(g, w, h=FIVE, C=(1,), owner=(), rule=2, named=(), odd=(), sites=None):
        super().__init__(w, h, C)
        g.owner, g.rule, g.named, g.odd, g.ready, g.true = {i: i for i in g.hosts} | dict(owner), rule, named, dict(odd), False, [0] * w.ar.roots
        g.sites = sites or {o: Site(w) for o in set(g.owner.values())}
        for x in g.sites.values():
            x.bad = C
        g.op = {o: Op(w, o, x, o in C) for o, x in g.sites.items()}

    def terms(g, **k): return dict(kid=g.kid, rule=g.rule, named=list(g.named), ops=g.owner, keys={o: x.vk for o, x in g.sites.items()}) | k

    def dealt(g):
        super().dealt()
        [g.op[g.owner[i]].first((g.kid, i), host) for i, host in g.hosts.items()]
        g.ready = all([op.take(terms=g.terms(**g.odd.get(o, {}))) for o, op in g.op.items() if o not in g.C] + [g.op[o].take(terms=g.terms()) for o in g.C if o in g.op])
        [g.boot(i) for i in g.hosts]
        return g

    def boot(g, i, n=None):
        if g.ready:
            op = g.op[g.owner[i]]
            p = op.finish(n or op.begin(kid=g.kid, i=i))
            g.p.update({p.i: p}) if p else g.p.pop(i, None)
            return p

    def copy(g, i, n=0): return [k for k, c in enumerate(g.sites[g.owner[i]].copies) if c[0]["i"] == i and c[0]["rec"]["rho"] == g.rec["rho"]][n]
    def back(g, i, n=0, of=None): return g.op[g.owner[i]].restore(kid=g.kid, i=i, n=g.copy(of or i, n))
    def ask(g, i, hold=()): return [a for o, x in (g.op[g.owner[i]].ask(kid=g.kid, i=i) or {}).items() if o not in hold for a in [g.op[o].answer(**x)] if a]
    def count(g, i, answers): return g.op[g.owner[i]].count(kid=g.kid, i=i, answers=answers)
    def bar(g, i): return g.op[g.owner[i]].bar(kid=g.kid, i=i)
    def state(g, i): return g.sites[g.owner[i]].entry.get((g.kid, i), (None, None))

    def recover(g, i, n=0, hold=(), more=lambda req: []):
        """An operator at work: restore, ask, count, and a start or a bar."""
        if g.back(i, n) and g.sites[g.owner[i]].terms[g.kid]["rule"] == 2 and g.state(i)[0] == "mark":
            got = g.ask(i, hold)
            g.count(i, got + more(g.op[g.owner[i]].asked.get((g.kid, i), [b""])[0])) or g.bar(i)
        return g.boot(i)

    def confirm(g, b, i): return g.p[i].confirm(rid=b["rid"], tags={j: r["tags"][i] for j, r in b["got"].items() if j != i})
    def tell(g, x): return x and g.op[g.owner[x["i"]]].notice(**x)

    def session(g, b, k):
        out = super().session(b, k)
        if out:
            g.true = [x + y for x, y in zip(g.true, g.last[0]["spec"])]
        return out

    def top(g): return g.limit(g.h["sizes"][0][0], "merge")[0] / g.h["unit"]
    def lost(g): return max(g.true) > g.top()

    def wear(g, M, S, share=9.0, K=2):
        """Batches until the true sum reaches this share of the limit, or no room is left."""
        while max(g.true) < share * g.top() and (b := g.batch(g.request(M, S, K))):
            [g.session(b, k) for k in range(K)]
            g.close(b)
        return g
