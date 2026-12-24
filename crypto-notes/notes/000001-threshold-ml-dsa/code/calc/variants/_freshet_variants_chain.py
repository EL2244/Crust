"""Plays on a chain for freshet_variants_inputs.py: four parties, one cheater, and signatures for the stock verifier."""
from _freshet_variants_engine import DELTA, START, Chain, block
from _freshet_variants_lead import Lead, terms, values
from _freshet_variants_party import Voter, message, view_of
from _freshet_variants_values import OnRing


def on(f, *a):
    def run(net):
        inner = OnRing(int(net.rng.integers(1 << 30)), net.drop)
        out = f(inner, *a)
        net.met |= inner.met
        net.refused += inner.refused
        return out
    return run


def session(net, variant, views, c, out=(), N=4, **t):
    t = terms(views, **t)
    return Lead(net, values(N, variant, ny=-(-t["block"] * ((N - 1) // 3 + 1) // N), L=16, ell=(N - 1) // 3 + 1), c, t).prepare(out)


def kinds(ch, views): return [{x.taken.get(x.cert.get(v, [0])[0]) for x in ch.node.values()} for v in views]
def unsigned(ch, views): return sum(None in k for k in kinds(ch, views))
def retired(ch): return any(x.retired(x.final[-1]) for x in ch.node.values())
def offer(M, body, more={}, cert=None, skips={}): return dict(what="offer", M=M, bodies={M: body} | more, cert=cert, skips=skips)


def first_block(net, variant):
    """The cheater, party 1, leads view 1. Parties 3 and 4 finalize its block, and only the cheater sees both votes. Party 2 hears nothing of it."""
    r, seen = session(net, variant, 3, (1,)), {}
    A, body = block(1, START, leader=1)
    ch = Chain(r, 2, lambda frm, to, m: None if m["what"] == "fin" and m["M"] == A or 2 in (frm, to) and (m.get("M") == A or m.get("view") == 1) else 1, lambda s, frm, m: seen.setdefault((m["what"], frm, m.get("M", m.get("view"))), m))
    ch.send(1, (3, 4), offer(A, body)), ch.send(1, (3, 4), dict(what="vote", M=A, bodies={A: body}, bit=1, data=r.p[1].notarize(M=A)), 8)
    ch.run(12)
    cert = seen["cert", 3, A]["cert"]
    got = r.assemble(A, dict(phi=cert[1]), {l: seen["fin", l, A]["data"] for l in (3, 4)} | {1: r.p[1].finalize(M=A, phi=cert[1], sigs=cert[2])})
    return r, ch, seen, A, dict(what="final", M=A, bodies={A: body}, cert=("signature", got))


def rival(net, how):
    """A false mixed notarization on a block that leaves out a final one."""
    r, ch, seen, A, final = first_block(net, "mixed")
    both = lambda M: [(1, 1, r.p[1].sign("notarize", M, r.tab, bytes(32)), bytes(32), M), (1, 0, r.p[1].sign("plain notarize", M), b"", M)]
    vote = lambda l, M: (lambda d: (l, 1, d["sig"], d["chk"], M))(seen["vote", l, M]["data"])
    B, body = block(2, START, leader=2)
    bodies = {B: body}
    if how == "distinct":      # party 2 votes for a second block of view 1, takes it as notarized, and leads view 2 on it
        A2, body = block(1, START, leader=1, other=1)
        ch.send(1, (2,), offer(A2, body)), ch.run(ch.now + 2)
        ch.send(1, (2,), dict(what="cert", M=A2, bodies={A2: body}, cert=("mixed", both(A2) + [vote(2, A2)]))), ch.run(ch.now + 2 * DELTA + 3)
        m = next((m for (w, l, M), m in seen.items() if (w, l) == ("vote", 2) and view_of(M) == 2), None)
        if m is None:
            return False
        B, bodies = m["M"], m["bodies"]
    items = dict(count=lambda: both(B)[:1], signed=lambda: both(B)[:1] + [(l, 0, net.rng.bytes(32), b"", B) for l in (3, 4)], copy=lambda: both(B)[:1] + [vote(l, A) for l in (3, 4)], distinct=lambda: both(B) + [vote(2, B)])[how]()
    ch.send(1, r.good, dict(what="cert", M=B, bodies=bodies, cert=("mixed", items))), ch.send(1, r.good, dict(what="fin", M=B, bit=0, data=r.p[1].sign("plain finalize", B)), 2)
    ch.run(20 * DELTA), ch.send(1, r.good, final)
    return ch.run().forked()


def skipped(net, how):
    """A false nullification of a view with a final block."""
    r, ch, seen, A, final = first_block(net, "clean")
    ch.run(2 * DELTA + 1)
    x, plain = r.p[1], (1, 0, r.p[1].sign("plain nullify", *r.null(r.terms, 1)))
    items = dict(count=[plain], signed=[plain] + [(l, 0, net.rng.bytes(32)) for l in (3, 4)], distinct=[plain, (1, 1, x.sign(*r.mark(r.terms, 1))), seen["null", 2, 1]["item"]])[how]
    ch.send(1, (2,), dict(what="skip", view=1, items=items)), ch.run(20 * DELTA), ch.send(1, r.good, final)
    return ch.run().forked()


def two_sessions(net, a, b):
    """Two sessions on one list cover view 1. The host of a key runs a process for each, on the one record."""
    r = session(net, a, 1, (1,))
    par, places = values(4, b, ny=1, L=16), {}
    for l, p in r.p.items():
        places[l] = q = Voter(net, l, par, p.corrupt)
        q.sk, q.vk, q.rec = p.sk, p.vk, p.rec
    got = r.sign(message(1, b"a"))
    one = got and r.outsider().accept(M=message(1, b"a"), **got)
    u = Lead(net, par, (1,), terms(1), places=places).prepare()
    got = u.sign(message(1, b"b"))
    return bool(one and got and u.outsider().accept(M=message(1, b"b"), **got))


def beside(net, variant, views, out, spy=lambda r: lambda s, frm, m: None, delay=lambda frm, to, m: DELTA, c=4):
    """Timely links. Party c cheats. The base of the locks is parties 1 to 3."""
    r = session(net, variant, views, (c,), out)
    return r, Chain(r, views, delay, spy(r)).run()


def silent(net, slow):
    """One honest party is left out and the cheater is silent. A view of an honest leader ends with no finalization."""
    delay = (lambda frm, to, m: DELTA) if slow else lambda frm, to, m: DELTA if m["what"] == "offer" else 1
    return unsigned(beside(net, "mixed", 4, (3,), delay=delay)[1], (1, 2)) > 0


def again(net):
    """The cheater sends a new mixed notarization before each wait ends."""
    def spy(r):
        def see(s, frm, m):
            if m["what"] == "cert" and m["cert"][0] == "mixed" and frm == 1:
                for k in range(1, 4):
                    chk = net.rng.bytes(32)
                    s.send(4, r.good, m | dict(cert=("mixed", m["cert"][1][:2] + [(4, 1, r.p[4].sign("notarize", m["M"], r.tab, chk), chk, m["M"])])), k * (2 * DELTA - 2))
        return see
    return unsigned(beside(net, "mixed", 4, (3,), spy, lambda frm, to, m: 1)[1], (1, 2)) > 0


def early(net, late):
    """All honest parties hold the state. The cheater's plain vote makes a mixed notarization before the last honest message of this kind arrives."""
    spy = lambda r: lambda s, frm, m: m["what"] == "offer" and s.send(4, r.good, dict(what="vote", M=m["M"], bodies=m["bodies"], bit=0, data=r.p[4].sign("plain notarize", m["M"])))
    last = lambda m: 1 + view_of(m["M"]) % 3 if view_of(m["M"]) % 4 != 1 + view_of(m["M"]) % 3 else 1 + (view_of(m["M"]) + 1) % 3
    delay = lambda frm, to, m: DELTA if m["what"] == "offer" and to == last(m) and late == "offer" or m["what"] == "vote" and frm == last(m) and late == "vote" else 1
    return retired(beside(net, "mixed", 12, (), spy, delay)[1])


def rows(net, to, after, share):
    """One honest party is left out. The cheater shows its row to these holders, some ticks after the offer, and may send its share to all."""
    def spy(r):
        seen = {}

        def see(s, frm, m):
            if m["what"] == "offer":
                seen.setdefault(m["M"], {})[4] = r.p[4].notarize(M=m["M"])
                s.send(4, to, dict(what="vote", M=m["M"], bodies=m["bodies"], bit=1, data=seen[m["M"]][4]), after)
            if m["what"] == "vote" and m["bit"]:
                seen[m["M"]][frm] = m["data"]
            if m["what"] == "fin" and m["bit"] and share:      # the cheater opens the first lock from the votes that it has seen
                s.send(4, r.good, m | dict(data=r.p[4].finalize(M=m["M"], phi=r.unlock(seen[m["M"]], "check", r.dig(m["M"]))[0], sigs={})))
        return see
    return beside(net, "mixed", 4, (3,), spy, lambda frm, to, m: 1)[1]


def omits(net): return unsigned(rows(net, (1,), 6, True), (1, 2)) > 0
def lasts(net): ch = beside(net, "mixed", 14, (3,), delay=lambda frm, to, m: 1, c=4)[1]; return not retired(ch) and min(x.when[14] - x.when[13] for x in ch.node.values() if x.holder) >= 2 * DELTA


def lag(net):
    """The leader of view 4 is silent, and view 7 gains its nonce. Finalize votes and finalizations take Delta to reach party 1."""
    r = session(net, "clean", 8, (4,), block=6, span=8)
    ch = Chain(r, 8, lambda frm, to, m: DELTA if to == 1 and m["what"] in ("fin", "final") else 1).run()
    return all(7 in x.skip for x in ch.node.values())


def false_record(net, lost):
    """The cheater leads view 2 with a false record on view 6, and is silent after."""
    r = session(net, "clean", 16, (2,), block=10, span=16)

    def spy(s, frm, m):
        if m["what"] == "cert" and view_of(m["M"]) == 1 and frm == 1:
            M, body = block(2, m["M"], leader=2, back=[(6, [(l, net.rng.bytes(32)) for l in (1, 3, 4)])])
            s.send(2, r.good, offer(M, body, m["bodies"], m["cert"]), 2)
    ch = Chain(r, 16, lambda frm, to, m: 1, spy).run()
    return all(k[1] != 6 for k in r.p[1].moved) and not retired(ch) if lost else retired(ch)


def run_of(net, how):
    """Views that gained a nonce form a run at the end of the key. Their table is spoiled, or one honest party is left out and the cheater stops there."""
    L, more = 28, 9
    r, seen = Lead(net, values(4, "clean", ny=L // 2, L=L, ell=2), (4,), terms(L + more, block=L, span=L + more)), {}
    r.deal((3,) if how == "out" else ()), r.spares(), r.plan(), r.open(), r.images()
    r.table(entries=[(lambda e: e[:2] + ((e[2] + 1) % 16,) if how == "spoil" and j % 4 == 3 else e)(r.entry(j)) for j in range(L)] + [None] * more)

    def spy(s, frm, m):
        if how == "out" and view_of(m.get("M", START)) in range(1, L + 1):
            M = m["M"]
            if m["what"] == "offer":
                seen[M] = {4: r.p[4].notarize(M=M)}
                s.send(4, r.good, dict(what="vote", M=M, bodies=m["bodies"], bit=1, data=seen[M][4]))
            if m["what"] == "vote" and m["bit"]:
                seen[M][frm] = m["data"]
            if m["what"] == "fin" and m["bit"] and frm == 1:
                s.send(4, r.good, m | dict(data=r.p[4].finalize(M=M, phi=r.unlock(seen[M], "check", r.dig(M))[0], sigs={})))
    ch = Chain(r, L + more, lambda frm, to, m: 1, spy).run()
    return unsigned(ch, range(L + 1, L + 7)) == 6 and not retired(ch)


def no_state(net): return unsigned(beside(net, "mixed", 4, (3,), delay=lambda frm, to, m: 1)[1], (1, 2)) == 2


def show(text, ok): print("     " + text); return ok


def returns(net):
    """The leader of view 2 is silent. Its nonce returns through a later block and signs a view that had none."""
    r = session(net, "clean", 9, (2,), block=6, span=9)
    ch = Chain(r, 9, lambda frm, to, m: int(net.rng.integers(1, DELTA + 1))).run()
    got, to = kinds(ch, range(1, 10)), {l: {v - 1: k[1] - 1 for k, v in r.p[l].moved.items()} for l in r.good}
    return show("clean nullification: views 1 to 9 end in %s, and nonces move %s" % ([sorted(map(str, k)) for k in got], to[1]), all(x == to[1] for x in to.values()) and 1 in to[1].values() and
                all(got[v] == {"signature"} for v in to[1]) and not ch.forked())


def left_out(net, variant, N, want):
    f = (N - 1) // 3
    r = session(net, variant, 4, range(N - f + 1, N + 1), range(N - 2 * f + 1, N - f + 1), N)
    ch = Chain(r, 4, lambda frm, to, m: int(net.rng.integers(1, DELTA + 1))).run()
    got, null = kinds(ch, (1, 2)), sum(all(v in x.skip for x in ch.node.values()) for v in (1, 2))
    return show("%s, N = %d, f honest parties left out, cheaters silent: views 1 and 2 end in %s, nullified %d" % (variant, N, [sorted(map(str, k)) for k in got], null), (got, null) == want)


def all_hold(net, N):
    r = session(net, "mixed", 4, range(N - (N - 1) // 3 + 1, N + 1), (), N)
    got = kinds(Chain(r, 4, lambda frm, to, m: int(net.rng.integers(1, DELTA + 1))).run(), (1, 2, 3))
    return show("mixed, N = %d, all honest parties hold, cheaters silent: views 1 to 3 end in %s" % (N, [sorted(map(str, k)) for k in got]), got == [{"signature"}] * 3)


def limits(check):
    """What cheaters can still do under all rules beside one honest party that is left out. Links take one tick."""
    for text, to, after, share, want in (("rows to all holders late in the wait: views 1 and 2 are signed", (1, 2), 2 * DELTA, True, "signature"), ("a row to one holder at the end of its wait: they have no finalization", (1,), 2 * DELTA + 2, True, None),
                                         ("rows to all holders at once, and no share: they have no finalization", (1, 2), 1, False, None)):
        ch = rows(OnRing(after), to, after, share)
        check("a limit, G: %s, and view 1 takes %d ticks (Delta is %d)" % (text, ch.node[1].when[2] - ch.node[1].when[1], DELTA), kinds(ch, (1, 2)) == [{want}] * 2)


LISTS = ([{"list"}] * 2, 0)
CHAIN_HONEST = [on(returns), on(returns), on(left_out, "mixed", 4, LISTS), on(left_out, "mixed", 7, LISTS), on(left_out, "base", 4, ([{None}] * 2, 2)), on(left_out, "base", 7, ([{None}] * 2, 2)), on(all_hold, 4), on(all_hold, 7)]
CHAIN_TABLE = (
    ("one record", "A: one record for a vote key: two signatures on two blocks of one view", [on(two_sessions, "mixed", "mixed"), on(two_sessions, "six", "shift")]),
    ("nullify count", "E: a nullification has T votes: a fork", [on(skipped, "count")] * 2), ("nullify distinct", "E: of distinct parties over both forms: a fork", [on(skipped, "distinct")] * 2),
    ("nullify signed", "E: each passes: a fork", [on(skipped, "signed")] * 2),
    ("return by ancestry", "E: a return follows the ancestry of the proposal: on final blocks a view of an honest leader is nullified", [on(lag)] * 2),
    ("passed over", "E: a record that fails is passed over: a session of all honest parties is retired", [on(false_record, False)]),
    ("first that passes", "E: the first record that passes counts: a nonce does not come back", [on(false_record, True)]),
    ("counts read all views", "E: the counts read all views of the terms: six views in a row with no finalization, and no retirement", [on(run_of, "spoil"), on(run_of, "out")]),
    ("no state votes", "G: a party with no state finalizes on a mixed notarization: views of honest leaders have no finalization", [on(no_state)] * 2),
    ("mixed count", "G: a mixed notarization has T signers: a fork", [on(rival, "count")] * 2), ("mixed distinct", "G: distinct over both forms: a fork", [on(rival, "distinct")] * 2),
    ("mixed signed", "G: each passes: a fork", [on(rival, "signed")] * 2), ("mixed one M", "G: on the one M: a fork", [on(rival, "copy")] * 2),
    ("wait once", "G: the wait starts once: views of honest leaders have no finalization", [on(again)] * 2),
    ("vote after mixed", "G: V1 after a mixed notarization: a session of all honest parties is retired", [on(early, "offer")]),
    ("lock first", "G: votes go to the lock first: the same", [on(early, "vote")]),
    ("leader timer", "G: the first timer grows: a view of an honest leader has no finalization", [on(silent, False), on(silent, True)]),
    ("advance timer", "G: the second timer grows: the same", [on(silent, True)] * 2),
    ("forward", "G: a second, locked notarization is forwarded: a row that reaches one holder leaves views with no finalization, though its share goes to all", [on(omits)] * 2),
    ("count reads lists", "G: the first count reads lists: the session is not retired, and views stay late", [on(lasts)]))
CHAIN_IDLE = ()
