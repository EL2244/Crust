"""A small timed Simplex for freshet_variants_inputs.py. A node wraps a voter and takes messages only. The card stands on the chain from the start, and nodes assemble on the coordinator's copy of table and t0."""
import heapq

from _freshet_variants_dealing import rounds
from _freshet_variants_lead import Run
from _freshet_variants_party import Outsider, in_terms, message, parent_of, view_of
from _inputs_kit import H, wire

DELTA, START = 10, message(0, b"start")


def block(view, parent, **records):
    body = dict(parent=parent, **records)
    return message(view, H(body), view_of(parent)), body


class Chain:
    """The clock and the links. delay gives ticks for a message between honest nodes, or None to hold it back. spy sees each honest message as it leaves."""

    def __init__(s, r, last, delay=lambda frm, to, m: DELTA, spy=lambda s, frm, m: None):
        s.r, s.now, s.heap, s.count, s.last, s.delay, s.spy = r, 0, [], 0, last, delay, spy
        s.node = {l: Node(s, l) for l in r.good}

    def put(s, at, f, *a): s.count += 1; heapq.heappush(s.heap, (at, s.count, f, a))
    def send(s, frm, to, m, after=1): [s.put(s.now + after, s.node[l].take, frm, wire(m)) for l in to]
    def leader(s, v): return 1 + (v - 1) % s.r.N

    def cast(s, frm, m):
        for l in s.node:
            d = 0 if l == frm else s.delay(frm, l, m)
            if d is not None:
                s.send(frm, [l], m, d)
        s.spy(s, frm, wire(m))

    def run(s, until=10 ** 6):
        if not s.now:
            [x.enter(1) for x in s.node.values()]
        while s.heap and s.heap[0][0] <= until:
            s.now, _, f, a = heapq.heappop(s.heap)
            f(*a)
        return s

    def forked(s):
        """Two blocks with a finalization that an honest node took, on no common chain."""
        got = [(M, x) for x in s.node.values() for M in x.taken]
        return any(M != N and view_of(M) <= view_of(N) and M not in y.line(N) for M, _ in got for N, y in got)


class Node(Outsider):
    unlock, gather, shares, assemble = Run.unlock, Run.gather, Run.shares, Run.assemble

    def __init__(s, chain, l):
        r = chain.r
        super().__init__(r.net, r.par, r.keys)
        assert s.card(**r.card)
        s.name, s.i, s.chain, s.p, s.N, s.f, s.T, s.nu, s.e, s.entries, s.t0, s.named = "node %d" % l, l, chain, r.p[l], r.N, r.f, r.T, r.nu, r.e, r.entries, r.t0, set()
        s.mixes, s.holder = r.par["variant"] == "mixed", getattr(s.p, "tab", None) == s.tab and s.p.at == len(rounds(r.par))
        s.view, s.body, s.offer, s.votes, s.nulls, s.fins, s.later = 0, {}, {}, {}, {}, {}, []
        s.cert, s.lock, s.skip, s.done, s.waits, s.nulled, s.ended, s.taken, s.final, s.retire, s.signed, s.when = {0: (START, None)}, {}, {}, set(), {}, set(), set(), {}, [START], {}, False, {}

    def line(s, M):
        out = [M]
        while out[-1] != START:
            out.append(s.body[out[-1]]["parent"])
        return out

    def pack(s, M): return {x: s.body[x] for x in s.line(M)[:-1]}
    def records(s, M):
        """The records in the ancestry of M, oldest first. Without the rule they come from the blocks that the node has seen final."""
        line = s.line(M)[-2:0:-1] if s.par["variant"] != "clean" or s.keeps("return by ancestry") else s.final[1:]
        return [(view_of(x), u, marks) for x in line for u, marks in sorted(s.body[x].get("back", ()), key=lambda y: y[0])]

    def retired(s, M): return any("retire" in s.body[x] for x in s.line(M)[:-1])
    def shut(s, M): return s.holder and in_terms(s.terms, M) and not s.retired(M) and s.p.form(M=M, records=s.records(M)) is not False
    def longer(s, name): return 2 * DELTA if s.mixes and s.keeps(name) else 0

    def learn(s, M, bodies):
        """Bodies count by their hashes, down to the start."""
        x, new = M, {}
        while x != START and x not in s.body:
            b = bodies.get(x)
            if b is None or H(b) != x[19:] or view_of(b["parent"]) != parent_of(x) or parent_of(x) >= view_of(x):
                return False
            new[x], x = b, b["parent"]
        s.body.update(new)
        return True

    def enter(s, v):
        if v <= s.view or v > s.chain.last:
            return
        s.view, s.when[v] = v, s.chain.now
        s.chain.put(s.chain.now + 2 * DELTA + s.longer("leader timer") + 0.5, s.alarm, v, True)
        s.chain.put(s.chain.now + 3 * DELTA + s.longer("advance timer") + 0.5, s.alarm, v, False)
        s.count(v)
        if s.chain.leader(v) == s.i:
            top = max(s.cert)
            parent, old = s.cert[top][0], [s.body[x] for x in s.line(s.cert[top][0])[:-1]]
            back = [(u, [(l, g) for l, bit, g in items if bit]) for u, items in sorted(s.skip.items()) if s.holder and s.entries[u - s.terms["first"]] and sum(x[1] for x in items) >= s.T and not any(u == y[0] and (s.passing(*y) or not s.keeps("first that passes")) for b in old for y in b.get("back", ()))]
            more = dict(back=back) if back else {}
            more |= dict(retire=dict(s.retire)) if len(s.retire) > s.f and not s.retired(parent) else {}
            M, s.body[M] = block(v, parent, leader=s.i, **more)
            s.chain.cast(s.i, dict(what="offer", M=M, bodies=s.pack(M), cert=s.cert[top][1], skips={u: s.skip[u] for u in range(top + 1, v) if u in s.skip}))
        old, s.later = s.later, []
        [s.take(*x) for x in old]

    def alarm(s, v, first):
        if s.view == v and v not in s.done and v not in s.nulled and not (first and (v in s.offer or v in s.cert)):
            s.nulled.add(v)
            s.chain.cast(s.i, dict(what="null", view=v, item=s.p.nullify(chain=s.terms["chain"], epoch=s.terms["epoch"], view=v)))

    def count(s, v):
        """The rule on retirement, over the last N views but the newest two."""
        every = s.keeps("counts read all views")
        views = [u for u in range(max(1, v - 2 - s.N), v - 2) if 0 <= u - s.terms["first"] < s.terms["views"] and (s.entries[u - s.terms["first"]] or every)]
        kind = {view_of(M): k for M, k in s.taken.items()}
        one = {s.chain.leader(u) for u in views if u in s.skip or s.mixes and s.keeps("count reads lists") and kind.get(u) == "list" and s.entries[u - s.terms["first"]]}
        two = {s.chain.leader(u) for u in views if u not in kind}
        if not s.signed and (not s.holder or len(one) > s.f or len(two) >= s.f + min(s.f + 1, max(4, -(-s.f // 2)))):
            s.signed = True
            s.chain.cast(s.i, dict(what="retire", sig=s.p.sign("retire", s.tab)))

    def passes(s, M, cert):
        if cert[0] == "locked":
            return s.locked(M, s.dig(M, cert[3]), cert[1], cert[2])
        return s.plain_list(kind="notarize", M=M, sigs=cert[1]) if cert[0] == "list" else s.mixed(M=M, items=cert[1])

    def take(s, frm, m): getattr(s, "on_" + m["what"])(frm, **{k: v for k, v in m.items() if k != "what"})
    def on_retire(s, frm, sig): s.retire.update({frm: sig} if s.valid(frm, sig, "retire", s.tab) else {})

    def on_offer(s, frm, M, bodies, cert, skips):
        v = view_of(M)
        if v > s.view:
            return s.later.append((frm, dict(what="offer", M=M, bodies=bodies, cert=cert, skips=skips)))
        if v < s.view or frm != s.chain.leader(v) or not s.learn(M, bodies):
            return
        if s.offer.setdefault(v, M) != M:
            return s.ended.add(v)
        body, top = s.body[M], parent_of(M)
        fine = top >= view_of(s.final[-1]) and (s.cert[top][0] == body["parent"] if top in s.cert else s.passes(body["parent"], cert))
        fine = fine and all(u in s.skip or u in skips and s.nullification(view=u, items=skips[u]) for u in range(top + 1, v))
        fine = fine and ("retire" not in body or len(body["retire"]) > s.f and all(s.valid(l, g, "retire", s.tab) for l, g in body["retire"].items()))
        if fine and (v not in s.cert or s.keeps("vote after mixed")):
            s.vote(M)

    def vote(s, M):
        if view_of(M) not in s.nulled and s.i not in s.votes.get(view_of(M), {}):
            row = s.shut(M)
            data = s.p.notarize(M=M, records=s.records(M)) if row else s.p.plain(kind="notarize", M=M)
            if data:
                s.chain.cast(s.i, dict(what="vote", M=M, bodies=s.pack(M), bit=int(row), data=data))

    def on_vote(s, frm, M, bodies, bit, data):
        v, got = view_of(M), s.votes.setdefault(view_of(M), {})
        if frm in got or v in s.cert and not (s.mixes and s.keeps("lock first")) or not s.learn(M, bodies):
            return
        if not (s.valid(frm, data["sig"], "notarize", M, s.tab, data["chk"]) if bit else s.valid(frm, data, "plain notarize", M)):
            return
        got[frm] = (M, bit, data)
        rows, flat = ({l: x[2] for l, x in got.items() if x[0] == M and x[1] == b} for b in (1, 0))
        if len(rows) >= s.T and v not in s.lock and (opened := s.gather(M, rows)):
            s.holds(M, ("locked", opened["phi"], opened["sigs"], opened["u"]))
        elif v not in s.cert and len(flat) >= s.T:
            s.holds(M, ("list", flat))
        elif v not in s.cert and s.mixes and len(rows) + len(flat) >= s.T:
            s.holds(M, ("mixed", [(l, 1, x["sig"], x["chk"], M) for l, x in rows.items()] + [(l, 0, x, b"", M) for l, x in flat.items()]))

    def on_cert(s, frm, M, bodies, cert):
        v = view_of(M)
        if frm != s.i and not (v in s.cert and cert[0] == "locked" and not (s.mixes and s.keeps("lock first"))) and s.learn(M, bodies) and s.passes(M, cert):
            s.holds(M, cert)

    def holds(s, M, cert):
        v, shut = view_of(M), cert[0] == "locked"
        first = v not in s.cert
        if not first and (s.cert[v][0] != M or shut and v in s.lock):
            return
        s.cert.setdefault(v, (M, cert))
        s.lock.update({v: (M, cert)} if shut else {})
        if first or shut and s.keeps("forward"):
            s.chain.cast(s.i, dict(what="cert", M=M, bodies=s.pack(M), cert=cert))
        if v < s.view or v in s.done:
            return s.close(M)
        s.enter(v)
        if shut or not (s.mixes and s.shut(M)):
            return s.certify(v, None)
        if s.keeps("vote after mixed"):
            s.vote(M)
        if first or not s.keeps("wait once"):
            s.waits[v] = s.chain.now
            s.chain.put(s.chain.now + 2 * DELTA + 0.25, s.certify, v, s.chain.now)

    def certify(s, v, since):
        if v in s.done or v != s.view or since is not None and s.waits[v] != since:
            return
        s.done.add(v)
        M, row = s.cert[v][0], s.holder and v in s.lock
        if v not in s.nulled and v not in s.ended and (s.holder or s.cert[v][1][0] != "mixed" or s.keeps("no state votes")):
            data = s.p.finalize(M=M, phi=s.lock[v][1][1], sigs=s.lock[v][1][2], u=s.lock[v][1][3]) if row else s.p.plain(kind="finalize", M=M)
            if data:
                s.chain.cast(s.i, dict(what="fin", M=M, bit=int(row), data=data))
        s.enter(v + 1)

    def on_null(s, frm, view, item):
        got = s.nulls.setdefault(view, {})
        got.setdefault(frm, item)
        if len(got) >= s.T and view not in s.skip:
            s.on_skip(None, view, list(got.values()))

    def on_skip(s, frm, view, items):
        if view not in s.skip and s.nullification(view=view, items=items):
            s.skip[view] = items
            s.chain.cast(s.i, dict(what="skip", view=view, items=items))
            s.enter(view + 1)

    def on_fin(s, frm, M, bit, data):
        if bit or s.valid(frm, data, "plain finalize", M):
            s.fins.setdefault(M, {}).setdefault(frm, (bit, data))
            s.close(M)

    def close(s, M):
        rows, flat = ({l: x[1] for l, x in s.fins.get(M, {}).items() if x[0] == b} for b in (1, 0))
        if M in s.taken or M not in s.body:
            return
        if len(flat) >= s.T:
            s.on_final(None, M, {}, ("list", flat))
        elif len(rows) >= s.T and s.lock.get(view_of(M), [0])[0] == M and (got := s.assemble(M, dict(phi=s.lock[view_of(M)][1][1], u=s.lock[view_of(M)][1][3]), rows)):
            s.on_final(None, M, {}, ("signature", got))

    def on_final(s, frm, M, bodies, cert):
        if M in s.taken or not s.learn(M, bodies) or not (s.plain_list(kind="finalize", M=M, sigs=cert[1]) if cert[0] == "list" else s.accept(M=M, **cert[1])):
            return
        s.taken[M] = cert[0]
        s.chain.cast(s.i, dict(what="final", M=M, bodies=s.pack(M), cert=cert))
        for x in s.line(M)[::-1] if s.final[-1] in s.line(M) else ():
            if x not in s.final:
                s.final.append(x)
