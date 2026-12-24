"""The coordinator of rime_earned_inputs.py, and the honest runs."""
from math import ceil

import numpy as np

from _rime_earned_public import ML, centre, key, size, true_file


class Run:
    """One session among the processes P. Each step sends its request to all, with the fields in to[i] changed for party i, and gives False if a reply is missing."""

    def __init__(x, n, P, k, S=None, who="lead", claim=None):
        x.n, x.P, x.k, x.r, x.file, x.S, x.got, x.flags = n, P, k, k.row, true_file(), S or tuple(p.i for p in P), {}, {}
        x.who = n.uses("account from the transport", who, claim or who)
        x.fd = n.name(k, x.file)
        for p in P:
            if x.fd not in p.files:
                p.file(gid=k.gid, body=x.file)

    def send(x, name, to, **msg):
        x.n.caller = x.who
        out = [getattr(p, name)(**{**msg, "cm": c[0], **(to or {}).get(p.i, {})}) for p, c in zip(x.P, x.cms)]
        return None if any(o is None for o in out) else out

    def commit(x, to=None):
        x.n.caller = x.who
        out = [p.commit(gid=x.k.gid, **(to or {}).get(p.i, {})) for p in x.P]
        if None in out:
            return False
        x.cms, x.sw = map(list, zip(*out))
        x.list, x.total = list(x.cms), sum(x.sw) % (16 * x.r.n)
        return True

    def open(x, to=None):
        x.first = x.send("open", to, list=x.list, total=x.total, fd=x.fd, **({} if x.r.N == x.r.T else dict(S=x.S)))
        return x.first is not None

    def steer(x, first=0, worst=False, also=None):
        """The low indices, and the index of least score for each attempt, if it passes (under a second file too)."""
        x.vw = x.P[0].states[x.cms[0][0]]["vw"]      # a public value, which the toy reads in place of a second hash
        x.low = x.k.low(x.total, x.n.owned(x.S, x.first))
        got = [np.maximum(x.k.scored(x.file, y, first), x.k.scored(also or x.file, y, first)) if also else x.k.scored(x.file, y, first) for y in x.low]
        x.named = [int(g.argmax()) if worst else 512 * first + int(g.argmin()) if g.min() <= x.r.s0 else None for g in got]
        x.second_best = [int(np.argsort(g)[1]) if np.sort(g)[1] <= x.r.s0 else None for g in got]
        return True

    def refine(x, to=None):
        x.fines = x.send("refine", to, seeds=x.first, named=x.named)
        if x.fines is None:
            return False
        ties = x.k.ties(x.vw, x.first)
        x.live, x.fine = sorted(set.intersection(*[set(f) for f in x.fines])), np.zeros((x.r.K, x.r.nb), np.int64)
        x.sets = {j: x.k.once(x.k.places, x.file, x.low[j], e, ties[j])[1] for j, e in enumerate(x.named) if e is not None}
        for j in x.live:
            x.fine[j] = sum(f[j] for f in x.fines) % x.r.nd
        return True

    def reveal(x, msg, ctx=b"", to=None):
        out = x.send("reveal", to, ctx=ctx, msg=msg, live=x.live, fine=x.fine)
        if out is None:
            return False
        x.mu, (x.second, x.tags) = x.k.mu(ctx, msg), map(list, zip(*out))
        x.last = x.P[0].states[x.cms[0][0]]["last"]
        return True

    def sign(x, to=None):
        tags = {p.i: dict(tags={a.i: t.get(p.i) for a, t in zip(x.P, x.tags) if a is not p}) for p in x.P} if x.r.N > x.r.T else {}
        flags = x.send("sign", {p.i: {**tags.get(p.i, {}), **(to or {}).get(p.i, {})} for p in x.P}, seeds=x.second)
        x.flags = {} if flags is None else {p.i: f for p, f in zip(x.P, flags)}
        x.good = [] if flags is None else sorted(set.intersection(*map(set, flags)))
        return flags is not None

    def ahead(x): return x.commit() and x.open() and x.steer() and x.refine()
    def picks(x, mu=None, u=None): return x.k.picks(x.file, mu or x.mu, x.low, x.fine, x.n.owned(x.S, x.second), x.sets, x.named, x.live, u or x.n.ranks(x.k, x.last, x.second))

    def ask(x, js, **more):
        """Asks each signer that has not yet answered this list. Gives True, None after a refusal, or the processes that wait."""
        x.n.caller = x.who
        for p, c in zip(x.P, x.cms):
            if (p.i, *js) not in x.got:
                out = p.respond(cm=c[0], js=js, **more)
                if out is None:
                    return None
                if out != "wait":
                    x.got[p.i, *js] = out
        return [p for p in x.P if (p.i, *js) not in x.got] or True

    def combine(x, js, j, pick=None):
        zs = [x.got[p.i, *js][j] for p in x.P]
        if any(z is None for z in zs):
            return None
        z = sum(zs) if x.r.N == x.r.T else centre(sum(zs), 2 ** 20)
        return x.k.combine(*(pick or x.picks()[j]), z + x.k.off(x.file, x.named[j], x.low[j])[0])


def approve(P, k, msg, ctx=b""):
    for p in P:
        p.disk["approved"].add((k.gid, ctx, msg))


def signed(n, P, k, msg, L, spare, most=10 ** 6, other=lambda: None, stock=6):
    """One signature. Sessions that were opened to end a wait lie in spare and serve later messages. Another coordinator may act after each Open."""
    approve(P, k, msg)

    def fresh():
        x = Run(n, P, k)
        x.ahead()
        other()
        L["attempts"] += k.row.K
        L["bytes"] += 128 + 48 + k.row.bits * k.row.K + size(k.row.nb * len(x.fines[0]), k.row.nd) + ceil(k.row.K / 8)
        return x

    def drop(x):
        n.caller = x.who
        for p, c in zip(P, x.cms):
            p.expire(cm=c[0])
    for _ in range(most):
        x = spare.pop(0) if spare else fresh()
        x.reveal(msg)
        x.sign()
        L["live"] += len(x.live)
        L["shown"] = L.get("shown", 0) + 1      # The second seed, the tags and the flags leave only in a session that is revealed.
        L["bytes"] += 48 + ceil(k.row.K / 8) + 32 * (k.row.T - 1) * (k.row.N > k.row.T)
        for j in x.good[:4]:
            for again in range(n.uses("one wait", 1, 10) + 1):
                if (got := x.ask([j])) in (True, None) or again == n.uses("one wait", 1, 10):
                    break
                L["waits"] += 1
                spare += [fresh() for _ in range(ceil(k.row.D / k.row.K))]
                while len(spare) > n.uses("bounded stock", stock, 10 ** 6):
                    drop(spare.pop())
            if got is not True:
                break
            L["asked"] += 1
            L["bytes"] += k.row.resp
            if sig := x.combine([j], j):
                return sig
        drop(x)


def runs(got, plan):
    """Honest runs: each party has two processes, which take turns, and one of them starts again at each third signature. A signature counts if it also fails on another message."""
    def run(number, count):
        def play(n):
            k, good = key(number), 0
            r, L = k.row, dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)
            pool, spare = [[n.start(i, [k]) for i in range(r.N)] for _ in range(2)], {}
            for m in range(count):
                side, S = m % 2, tuple(sorted(n.rng.choice(r.N, r.T, replace=False).tolist()))
                if m % 3 == 2:
                    pool[side], spare = [n.start(i, [k]) for i in range(r.N)], {a: b for a, b in spare.items() if a[0] != side}
                sig = signed(n, [pool[side][i] for i in S], k, b"message %d" % m, L, spare.setdefault((side, S), []))
                good += ML.stock_verify(r.ps, k.pk, b"", b"message %d" % m, sig) and not ML.stock_verify(r.ps, k.pk, b"", b"another", sig)
            within = not any(n.over(i, k) for i in range(r.N)) and not (n.off() or n.uncovered() or n.twice())
            got.append((r.ps.name, r.T, r.N, *r.dev, r.M, r.K, r.D, r.cap, good, count, L["attempts"] / count, L["asked"] / count, L["waits"] / count, L["bytes"] / count / 1e3))
            return good == count and within
        return play
    return [run(*x) for x in plan]
