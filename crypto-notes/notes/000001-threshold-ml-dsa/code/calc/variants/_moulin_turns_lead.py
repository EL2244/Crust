"""Coordinators and the world for moulin_turns_inputs.py. Lead holds the rows of Table D for an honest coordinator. A Driver sends what a play tells it to send."""
from _moulin_turns_place import *


class Driver(Party):
    """The messages of a run. It reads replies only, and signs under the link key of its place."""

    def __init__(L, w, p):
        super().__init__(w.net, "lead " + p.name, p.corrupt)
        L.w, L.p = w, p

    def invite(L, inv, who, ranked, newest=None, **more):
        """who lists (side, line). It gives the channels of those that answered."""
        out = {}
        for side, j in who:
            key, order = inv["kind"] != "batch", L.p.number()
            chan = (L.fresh(), L.w.send(L, inv[side], j, "hello", key=key, lead=L.p.i, side=side, order=order, proof=L.net.sign(L.p.sk, "hello", ranked, L.p.i, inv[side], j, key, side, order)))
            m = dict(inv=inv, side=side, lead=L.p.i, chan=chan, proof=L.net.sign(L.p.sk, "invite", chan, ranked, L.p.i, inv[side], j, side, inv), **more)
            if L.w.send(L, inv[side], j, "invite", **m, **({"newest": newest} if newest else {})):
                out[side, j] = chan
        return out

    def each(L, inv, chans, who, act, **m): return {x: r for x in who if (r := L.w.send(L, inv[x[0]], x[1], act, chan=chans[x], **m))}

    def run(L, inv, chans, S, S2=(), pk=None):
        """Task, echoes and the commit point. It gives the task and the parties that fell silent."""
        task, who = dict(inv=inv, S=tuple(S), S2=tuple(S2), pk=pk, salt=L.fresh()), [("old", j) for j in S] + [("new", j) for j in S2]
        echoes = L.each(inv, chans, who, "task", task=task)
        passed = L.each(inv, chans, who[:len(S)], "commit", echoes=echoes) if len(echoes) == len(who) else {}
        return task, [x for x in who if x not in echoes] or [x for x in who[:len(S)] if x not in passed]

    def confirm(L, task, chans): return L.each(task["inv"], chans, [("old", j) for j in task["S"]], "confirm")

    def hand(L, task, chans, confs, to=None):
        for j in to or task["S2"]:
            L.w.send(L, task["inv"]["new"], j, "store", chan=chans["new", j], confs={i: c[j] for (_, i), c in confs.items()})

    def phase(L, task, chans, pk, h, k):
        parts = L.each(task["inv"], chans, [("old", j) for j in task["S"]], "approve", height=h, k=k)
        return {j: x for (_, j), x in parts.items()}


class Lead(Driver):
    def __init__(L, w, p):
        super().__init__(w, p)
        L.failed, L.lost, L.began, L.first, L.spent, L.used = 0, 0, 0, True, set(), {}      # failed runs, and failed batches among them
        L.start()

    def start(L):
        st = L.p.st
        L.queue, L.picks, L.rest, L.batch, L.gen, L.small = defaultdict(list), {}, 0, None, None, False
        if not L.keeps("its notes on tickets are on disk"):
            L.spent, L.used = set(), {}
        L.bar = defaultdict(lambda t=0 if L.first or not L.keeps("it waits after a start") else L.p.clock() + st["pi"] * max(st["size"] // 4, 1) + 1: t)
        L.first = False

    def turn(L, kind):
        """The rank, if job and rank are open in the view and in the view that is cut lower."""
        p = L.p
        tops = [p.top, p.top - p.st["D"] // 2 * L.keeps("it starts late")]
        if tops[1] < 0 or any(p.job(kind, t)[:2] != (p.desc, True) or p.rank(kind, p.i, t)[1:] != (True, True) for t in tops):
            return None
        return max(p.rank(kind, p.i, t)[0] for t in tops[:1 + L.keeps("the size reads both views")]), tops[1]

    def pick(L, K):
        names = L.p.established(K)
        L.met = getattr(L, "met", []) + [n for n in names if n not in getattr(L, "met", [])]
        if not L.keeps("it keeps to the first sharing"):
            return [n for n in L.met if n in names][-1]
        return L.picks[K] if K in L.picks else L.picks.setdefault(K, names[0])

    def allowed(L, key, side, K):
        out = list(range(1, len(K[1]) + 1))
        for j in reversed(L.queue[key, side]):
            if len(out) > sizes(K)[1]:
                out.remove(j)
        return out

    def note(L, key, silent):
        for side, j in silent:
            L.queue[key, side] = [x for x in L.queue[key, side] if x != j] + [j]

    def open(L, job, key, inv, who, ranked, wait):
        L.began += 1
        L.bar[job] = L.p.clock() + (wait + L.keeps("an allowance for delay")) * L.keeps("it keeps the pace")
        chans = L.invite(inv, who, ranked, L.p.held)
        L.note(key, [x for x in who if x not in chans])
        return chans, [j for d, j in chans if d == "old"], [j for d, j in chans if d == "new"]

    def fail(L, key, silent=()):
        L.failed, L.lost, L.small = L.failed + 1, L.lost + (key[0] == "batch"), L.small or key[0] == "batch"
        L.note(key, silent)

    def key_job(L):
        p, t = L.p, L.turn("key")
        if not t or p.top < L.rest or p.clock() < L.bar["key"]:
            return
        K, pi = p.desc, p.st["pi"]
        if not p.tr and not L.gen:
            inv = dict(kind="keygen", old=K, new=None, name=None, salt=L.fresh())
            chans, S, _ = L.open("key", ("key", K, None), inv, [("old", j) for j in L.allowed(("key", K, None), "old", K)], K, pi)
            task, silent = L.run(inv, chans, S) if len(S) >= sizes(K)[1] else (None, ())
            if not task or silent:
                return L.fail(("key", K, None), silent)
            L.gen = (H(task), L.w.I.key(H(task)), S)
            return
        if p.tr:
            v = p.votes(p.top)
            olds = sorted((x for x in v if p.established(x)), key=v.get)
            if not olds:
                return
            old = olds[-1 if L.keeps("the highest old committee") else 0]
            name, pk, inside = L.pick(old), L.w.pk, None
        else:
            (name, pk, inside), old, L.gen = L.gen, K, None
        heights = [h for h in reversed(p.lasts(t[1])[-2:]) if h in p.lasts(p.top)[-2:] and (h, K) not in L.spent]
        heights = [h for h in heights if L.used.get((h, K), old) == old or not L.keeps("a new pick takes another ticket")]
        if not heights:
            return
        key = ("key", old, name if p.tr or not L.keeps("no sharing in the queues of a launch") else None)
        inv = dict(kind="move", old=old, new=K, name=name, ticket=(p.name, heights[0]), salt=L.fresh())
        who = [("new", j) for j in L.allowed(key, "new", K)] + [("old", j) for j in L.allowed(key, "old", old) if not inside or j in inside]
        chans, S, S2 = L.open("key", key, inv, who, K, pi)
        full = len(S) >= sizes(old)[1] and len(S2) >= sizes(K)[1]
        if full:
            L.used[heights[0], K] = old
        task, silent = L.run(inv, chans, S, S2, pk) if full else (None, ())
        if not task or silent:
            return L.fail(key, silent)
        if L.keeps("round 9 spends the ticket"):
            L.spent.add((heights[0], K))
        big = max(old, K, key=lambda x: len(x[1]))
        L.rest = p.top + (sizes(big)[0] - sizes(big)[1] + 3) * p.st["D"] * L.keeps("it rests")
        confs = L.confirm(task, chans)
        if len(confs) >= sizes(old)[1]:
            L.hand(task, chans, confs)
        else:
            L.note(key, [("old", j) for j in S if ("old", j) not in confs])
        if L.keeps("it clears the queues"):      # no invitation of this job leaves in the rest, so clearing now equals clearing at its end
            [L.queue.pop(x) for x in list(L.queue) if x[0][0] == "key"]

    def sign_job(L):
        p, st = L.p, L.p.st
        t = p.tr and (p.desc in L.picks or p.established(p.desc)) and L.turn("batch")
        if not t:
            return
        K, b, h0 = p.desc, L.batch, p.first_due(p.top, p.desc)
        name = L.pick(K)
        key = ("batch", K, name) + (() if L.keeps("a queue names no height") else (h0,))
        if b and (b["k"] == b["size"] or b["name"] != name or L.keeps("it retires a batch") and b["h"] is None and p.top >= b["ready"] + st["E"] - st["D"]):
            b = L.batch = None
        if not b:
            if p.clock() < L.bar["batch"]:
                return
            size = st["size"] if t[0] == 0 and not L.small else 4
            inv = dict(kind="batch", old=K, new=None, name=name, size=size, salt=L.fresh())
            chans, S, _ = L.open("batch", key, inv, [("old", j) for j in L.allowed(key, "old", K)], K, st["pi"] * size // 4)
            task, silent = L.run(inv, chans, S[:sizes(K)[1]]) if len(S) >= sizes(K)[1] else (None, ())
            if not task or silent:
                return L.fail(key, silent)
            b = L.batch = dict(task=task, chans=chans, name=name, size=size, k=0, ready=p.top, h=None, parts={})
        if b["h"] is None:
            dues = [h for h in range(h0, p.top + 1) if p.due(h)]
            if not dues:
                return
            b.update(h=dues[-1], parts={}, until=p.top + st["D"] // 2 * L.keeps("signers get time to see the block"))
        b["parts"].update(L.phase(b["task"], b["chans"], L.w.pk, b["h"], b["k"]))
        d = H(p.view[b["h"]])
        sig = L.w.I.sign(b["task"], L.w.pk, framed(st, b["h"], d), b["k"], b["parts"])
        if sig:
            m = dict(height=b["h"], digest=d, sig=sig, pk=L.w.pk)
            L.w.signed.append((b["h"], p.top))
            p.signature(**m)
            [L.w.send(L, x, j, "signature", **m) for x in p.askable() for j in range(1, len(x[1]) + 1) if L.keeps("it sends each signature")]
            b.update(h=None, k=b["k"] + 1)
            L.small = False
        elif p.top >= b["until"]:
            L.fail(key, [("old", j) for j in b["task"]["S"] if j not in b["parts"]])
            L.batch = None

    def tick(L):
        if L.p.desc and not L.p.gone:
            L.key_job(), L.sign_job()


class World:
    """plan names the voters of each epoch, and its last list stays. bad names the fallen places. cut(sender, place, step, message) is True if the network, or a fallen place, drops the message. lag gives the blocks by which a view lags.
    delay(coordinator) gives the steps by which the network delays an invitation to another host. twist(step, reply) gives what a fallen place sends in place of its reply."""

    def __init__(w, net, plan, bad=(), E=8, D=2, step=0, size=8, pi=2, launch=0, epochs=6, begun=True, leads=True, held_back=False):
        w.net, w.I, w.time, w.skew, w.height, w.signed, w.plan = net, Ideal(net), 0, 0, -1, [], plan
        keys = {(k, x): net.pair("sig") for k in set(plan) for x in k.rstrip("0123456789")}
        w.lists = {k: tuple((x, keys[k, x][1]) for x in sorted(k.rstrip("0123456789"))) for k in set(plan)}
        at = lambda e: w.lists[plan[min(e, len(plan) - 1)]]
        w.blocks = [dict(height=h, voters=at((h + 1) // E) if h == 0 or h % E == E - 1 else None, next=at((h + 1) // E + 1) if h == 0 or h % E == E - 1 else None) for h in range(E * epochs)]
        if held_back:      # the first list votes on, and each last block names the second as next
            [b.update(voters=at(0), next=at(1)) for b in w.blocks if b["voters"]]
        w.st = dict(chain=b"one", gen=H(w.blocks[0]), E=E, D=D, launch=launch, step=step, size=size, pi=pi)
        w.p = {x: Place(net, w.I, w.st, x[1], keys[x], lambda: w.time + w.skew) for x in sorted(keys)}
        for x in bad:
            w.p[x].corrupt = True
        w.by = {((H(w.st), w.lists[k]), j + 1): w.p[k, l[0]] for k in w.lists for j, l in enumerate(w.lists[k])}
        w.cut, w.delay, w.lag, w.hook, w.twist = lambda a, b, act, m: False, lambda a: 0, lambda p: 0, lambda: None, lambda act, out: out
        w.leads = {x: Lead(w, p) for x, p in w.p.items() if leads and not p.corrupt}
        w.pk = None
        if begun:
            w.pk = w.I.key(b"first")
            w.name = w.plant(plan[launch])
            w.enter()

    def desc(w, k): return H(w.st), w.lists[k]
    def of(w, k, xs=None): return [p for (k2, x), p in w.p.items() if k2 == k and (xs is None or x in xs)]
    def honest(w, k): return [p for p in w.of(k) if not p.corrupt]
    def driver(w, k, x): return Driver(w, w.p[k, x])
    def enter(w): [setattr(p, "tr", tr_of(w.pk)) or p.runs.clear() for p in w.p.values() if not p.tr]

    def plant(w, k, xs=None):
        """A sharing that an earlier run has stored."""
        sheet = dict(rid=w.net.rng.bytes(32), new=w.desc(k), S2=tuple(range(1, len(w.lists[k]) + 1)), pk=w.pk)
        [p.disk.setdefault(H(sheet), sheet) for p in w.of(k, xs)]
        return H(sheet)

    def send(w, L, K, j, act, **m):
        q = w.by[K, j]
        if not w.cut(L.p, q, act, m):
            w.skew = w.delay(L.p) if act == "invite" and q is not L.p else 0
            out, w.skew = getattr(q, act)(**m), 0
            return w.twist(act, out) if q.corrupt else out

    def asks(w):
        for p in w.p.values():
            for K, j, m in p.ask() if not p.corrupt else ():
                a = not w.cut(p, w.by[K, j], "answer", m) and w.by[K, j].answer(**m)
                a and p.take(**a)

    def to(w, h, ticks=1):
        """Blocks up to h. Each block brings ticks steps of the clocks, and in each step the adversary moves before the honest coordinators."""
        while w.height < min(h, len(w.blocks) - 1):
            w.height += 1
            for p in w.p.values():
                [p.see(block=w.blocks[y]) for y in range(p.top + 1, max(w.height - w.lag(p), 0) + 1)]
            w.asks()
            if w.pk is None:
                found = [q.disk[n]["pk"] for q in w.p.values() if q.desc and not q.corrupt for n in q.established(q.desc) if n in q.disk and q.desc in q.votes(q.top)]
                if found:
                    w.pk = found[0]
                    w.enter()
            for _ in range(ticks):
                w.time += 1
                w.hook()
                [L.tick() for L in w.leads.values()]
        return w

    def asleep(w, h):
        """The honest coordinators are down up to block h, and then start."""
        leads, w.leads = w.leads, {}
        w.to(h).leads = leads
        [L.start() for L in leads.values()]
        return w

    def moved(w, k): return all(p.established(w.desc(k)) for p in w.honest(k))
    def rows(w, k): return max(len(p.disk) for p in w.honest(k))
    def failed(w): return sum(L.failed for L in w.leads.values())
    def live(w, p): return [r for rs in p.runs.values() for r in rs]
