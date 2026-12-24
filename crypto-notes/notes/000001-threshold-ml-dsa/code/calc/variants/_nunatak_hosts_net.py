"""The network and the operators for nunatak_hosts_inputs.py. The network sees each message, and may hold, repeat or redirect it."""
from _nunatak_hosts_owner import *

CAP = 4


class Ring:
    def __init__(c, n, hosts):
        c.n, c.h, c.list, c.table = n, hosts, tuple(h.ik for h in hosts), tuple((h.ik, h.lk) for h in hosts)
        n.hosts = getattr(n, "hosts", {}) | {h.ik: h for h in hosts}
        c.bad = [i for i, h in enumerate(hosts) if h.corrupt]
        c.good = [i for i in range(3) if i not in c.bad]

    def give(c, O, table=None, more=()): O.give(table=table or c.table, more=more) and (O.given.append(table or c.table), O.newest.update((*more, *(table or c.table))))
    def expect(c, O, who=range(3), tr=None): [c.h[i].job(list=c.list, i=i, owner=O.vk, tr=tr or O.tr) for i in who]
    def jobs(c, tenant=None): return [h.job(list=c.list, i=i, tenant=tenant) for i, h in enumerate(c.h)]

    def start(c, O):
        O.disk["list"] or O.old or c.give(O)      # after a void the operator gives a list again
        return O.start()

    def string(c, O, i, h=None):
        """The owner's message for this machine. The network tries each number."""
        hello = c.n.show((h or c.h[i]).hello(owner=O.vk))
        for number in [i, *others(i)] if hello else ():
            if m := c.n.show(O.send(number=number, **hello)):
                return m

    def hand(c, O, who=range(3)):
        num = O.hand()
        [c.h[i].take(**m) for i in who if num for m in [c.string(O, i)] if m]
        return num

    def run(c, names, last=range(3), begun=None, job=None, bend=lambda step, out, rid: None):
        """One run among the three. names holds a job for each, or an owner. Only those in last get the last delivery."""
        names = [(names.vk, names.tr)] * 3 if isinstance(names, Owner) else names
        out = {i: (begun or {}).get(i) or c.n.show(h.begin(name=names[i], job=job)) for i, h in enumerate(c.h)}
        if not all(out.values()):
            return None
        rid, bent = {i: b[0] for i, b in out.items()}, None
        for step, field, pick in (("bind", "b0", lambda m, i: m), ("open", "bd", lambda m, i: m), ("echo", "boxes", lambda m, i: m[i]), ("keep", "boxes", lambda m, i: m[i])):
            out = {i: c.n.show(getattr(h, step)(**{"rid": rid[i], field: bent[i] if bent else {j: pick(out[j], i) for j in others(i)}})) for i, h in enumerate(c.h) if step != "keep" or i in last}
            if step != "keep" and not all(out.values()):
                [h.runs.pop(rid[i], None) for i, h in enumerate(c.h)]
                return None
            bent = c.n.show(bend(step, out, rid))
            c.n.show(out)
        [h.runs.pop(rid[i], None) for i, h in enumerate(c.h)]      # timers
        return next((x for x in out.values() if x), None)

    def reports(c, sid, string, to, who): return {j: r for j in who for r in [c.n.show(c.h[j].report(sid=sid[j] if isinstance(sid, dict) else sid, string=string, to=to))] if r}

    def clear(c, sid, who=range(3), give=False):
        out = []
        for i in who:
            string = c.h[i].question(sid=sid)
            out.append(string and c.h[i].clear(sid=sid, reports=c.reports(sid, string, c.h[i].ik, others(i)), give=give))
        return all(out)

    def outsider(c, job, tenant=None, tr=None): return Reader(c.n, list=c.list, job=job, tenant=tenant, tr=tr)
    def taken(c, X, sid, who=range(3)): return X.take_key(reports=c.reports(sid, X.ask(), X.me, who))

    def receipts(c, O, num, who=range(3), tell=True):
        out = [m for i in who for m in [c.n.show(c.h[i].receipt(by=O.vk, num=num))] if m]
        [O.hear(**m) for m in out if tell]
        return out

    def orders(c, O, who=None, tell=True, hold=False):
        """One order for each link that owes a report, or for these machines."""
        keys = sorted(O.targets()) if who is None else [h.ik for h in who if h.ik in O.targets()]
        sent = [(c.n.hosts[k], m) for k in keys for m in [c.n.show(O.order(ik=k))] if m]
        return sent if hold else c.deliver(O, sent, tell)

    def deliver(c, O, sent, tell=True, **more):
        out = [(h, r) for h, m in sent for r in [c.n.show(h.order(**m, **more))] if r]
        [O.hear(**r) for _, r in out if tell]
        return [r for _, r in out]

    def ready(c, O):
        """A handing, its run and the reports among callers."""
        O.live() or c.start(O)
        c.expect(O)
        num = c.hand(O)
        sid = c.run(O)
        sid and c.clear(sid)
        return num, sid

    def mend(c, O, **o):
        O.given.append(c.table), O.newest.update(c.table)
        return O.mend(table=c.table, earlier=list(dict.fromkeys(O.given[::-1]))[::-1], newest=tuple(O.newest.items()), **o)

    def course(c, O, between=lambda: None, reach=None, before=lambda: None):
        """The honest course from any state, up to the cap. True if the owner ends."""
        for _ in range(CAP):
            O.old and c.mend(O)
            O.disk["list"] or c.give(O)
            c.orders(O, reach)
            O.live() or c.start(O)
            c.expect(O), before()
            num = O.hand()
            held = [(i, m) for i in range(3) if num for m in [c.string(O, i)] if m]
            between()
            [c.h[i].take(**m) for i, m in held]
            if sid := c.run(O):
                c.clear(sid), c.receipts(O, num)
                if end(O):
                    return True
        return False

    def sign(c, sid, msg, signers, consent=True):
        run, sid = c.n.rng.bytes(32), sid if isinstance(sid, dict) else dict.fromkeys(range(3), sid)
        [c.h[i].consent(sid=sid[i], msg=msg) for i in signers if consent]
        tags = {i: c.n.show(h.join(sid=sid[i], run=run)) for i, h in enumerate(c.h)}
        if all(tags.values()):
            [c.h[i].release(sid=sid[i], run=run, msg=msg, tags={j: tags[j][i] for j in others(i)}) for i in signers]
        return c.n.close_run(run)

    def known(c, O, num):
        """What the operator of O knows: the sid and list of a cleared share of this handing, for each holder that has one. A cheater claims what an honest holder has."""
        out = [[(sid, x["list"]) for sid, x in c.h[i].shares.items() if x["num"] == num and x["cleared"] and tuple(x["job"]) == ("import", O.vk) and tr_of(x["pk"]) == O.tr] for i in c.good]
        out = [k[0] for k in out if k]
        return out + out[:1] * (3 - len(c.good))

    def alive(c, pk):
        """All honest holders store one cleared share on this list, and two of them hold a short key under pk."""
        a, b = c.good[:2]
        for sid, x in c.h[a].shares.items():
            at = [c.h[i].shares.get(sid) for i in c.good]
            if all(y and y["cleared"] and y["list"] == c.list for y in at):
                k = add(*x["pieces"].values(), at[1]["pieces"][a])
                if img(k) == pk and c.n.short(k):
                    return True
        return False


def end(O): return bool(O.finish() or O.tested and O.finish())
def shows(O): return O.net.reads(O.key[0])
def lost(A, O): return not O.whole() and not any(d["key"] for d in O.copies) and not A.alive(O.pk)
def held(n, pk, x, *more):
    """True if pk, these stores and all that the honest hosts hold on disk and in memory fix x."""
    J = World()
    J.keyvars = [*n.var.values(), *n.keyvars]
    J.show([pk, more, [[h.shares, h.wait, h.runs, h.procs] for h in n.hosts.values() if not h.corrupt]])
    return J.reads(x)
def gone(A, O): return lost(A, O) and not held(A.n, O.pk, O.key[0], O.disk, O.copies)      # the honest parties together cannot form the key again
def ring(n, c, tag="h"): return Ring(n, [Host(n, "%s%d" % (tag, i), i in (c if isinstance(c, tuple) else (c,))) for i in range(3)])
def born(n, c, **o): A, O = ring(n, c), Owner(n, **o); A.give(O); return A, O
def moved(A, O, out, bad=False, give=True, more=()):
    B = Ring(A.n, [Host(A.n, "new%d" % i, bad) if i in out else h for i, h in enumerate(A.h)])
    give and B.give(O, more=more)
    return B
def stolen(V):
    """A thief takes the key of a link."""
    T = Host(V.net, "thief", True)
    T.lsk, T.lk, T.jobs = V.lsk, V.lk, dict(V.jobs)
    V.net.tell(V.lsk)
    return T
def relink(V): V.lsk, V.lk = V.pair("sig")
def stranger(A): Z = Owner(A.n, "stranger", True); A.give(Z); return Z
def forge(A, Z, pk):
    """A split under pk with no key: pieces 0, 0 and (0, t)."""
    A.start(Z)
    x, zero = Z.live(), (Lin(0), Lin(0))
    p = [zero, zero, (Lin(0), pk)]
    x["bytes"] = [dict(pk=pk, pieces=[p[j] for j in others(i)]) for i in range(3)]
    Z.tr = tr_of(pk)
    Z.close()
def steered(A, V, names, key=None, pk=None):
    """Two corrupt peers of V end a generation under a key of their choice, or under pk with no key."""
    def bend(step, out, rid):
        if step == "open":
            a, b = (V + 1) % 3, (V + 2) % 3
            ra, rb = A.h[a].runs[rid[a]], A.h[b].runs[rid[b]]
            rest = add(ra["pieces"][b], rb["pieces"][a])
            ra["pieces"][V] = rb["pieces"][V] = third = (key[0] - rest[0], key[1] - rest[1]) if key else (Lin(0), pk - img(rest))
            out[a][V], out[b][V] = A.h[a].box(ra, V, "open", img(third)), A.h[b].box(rb, V, "open", H(rb["K"][a], img(third)))
    return A.run(names, bend=bend)


def relayed(A, c):
    """Each honest holder runs on a list with a stranger in the place of the other, and the strangers pass the messages of the two on under their own keys."""
    n, (v, w) = A.n, A.good
    X = {v: Host(n, "x", True), w: Host(n, "y", True)}
    lists = {i: tuple(X[j].ik if j == 3 - c - i else A.list[j] for j in range(3)) for i in A.good}
    lists[c] = lists[v]
    names = {i: A.h[i].job(list=lists[i], i=i) for i in range(3)}
    def bend(step, out, rid):
        if step == "bind":
            return {i: {j: dict(out[j], rd=out[i]["rd"], sig=n.sign((A.h[j] if j == c else X[j]).isk, "bound", j, out[i]["rd"], out[j]["b1"])) if i != c else out[j] for j in others(i)} for i in range(3)}
    sid = A.run(names, bend=bend)
    for i in A.good:      # the two cheaters on its list report to it
        string, x = A.h[i].question(sid=sid), dict(A.h[c].shares[sid], list=lists[i])
        A.h[i].clear(sid=sid, reports={j: h.seal(h.body(dict(x, i=j), string, 2), A.h[i].ik) for j in others(i) for h in [A.h[j] if j == c else X[j]]})
    return sid
