"""Parties of rime_earned_inputs.py: processes that take messages only, and the game that counts what they truly opened and answered."""
from math import log

import numpy as np

from _inputs_kit import H, Net, Party, Refused, rising, step
from _rime_capped_parts import refine, times
from _rime_earned_public import LISTED, ML, ONE, ROWS, Z, nonces, num, values

BEFORE = dict(open="commit", refine="open", reveal="refine", sign="reveal", respond="sign")
def formed(x, shape, mod): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype.kind == "i" and bool((0 <= x).all() and (x < mod).all())


class World(Net):
    """Identity keys, the account that the transport names, the log of commitments, and the true values of honest parties, by the token of a state."""

    full = False      # the scripts of proofs/rime-earned.md and rime-earned-properties.md, and the toy of the shaped nonce, switch on the tests of the list of rows, of t and of the record at Load, and a view on the sums of live attempts alone. Further toys leave these out

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.ids, n.pre, n.log, n.tests, n.out, n.true, n.disks, n.copies, n.between, n.caller = [n.pair("sig") for _ in range(17)], {}, {}, [], [], {}, {}, 0, None, None
        n.date, n.stopped, n.source, n.room, n.denied, n.unasked = 0, False, None, None, set(), False      # a clock, a faulty source, a bound on accounts, sets that the applications refuse

    def uses(n, rule, x, other=0):
        """A value that all parties put into a name while the rule stands."""
        n.met.add(rule)
        return other if rule in n.drop else x

    def digest(n, k, w, l, sd):
        x = H("commit", w, k.gid, n.uses("owner", l), sd)
        n.pre[x] = sd
        return x

    def owned(n, S, seeds): return [(n.uses("owner", l), x) for l, x in zip(S, seeds)]
    def ranks(n, k, vw, seeds): return {j: num(H("pick", vw, n.uses("pick seeds", seeds), j)) % k.row.pick[1] for j in range(k.row.K)}
    def name(n, k, body): return H("file", k.gid, body)

    def start(n, i, keys, corrupt=False, change=(), **how):
        """A new process of party i, which recovers these dealt keys, on requests with these fields changed."""
        p = Process(n, i, n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={})), corrupt, **how)
        for k in keys:
            n.true[k.pk], p.disk["stores"][k.pk] = k, k.store[i]
            p.recover(**{**dict(desc=k.desc, pk=k.pk, certs=[n.sign(sk, k.gid) for sk, _ in n.ids[:k.row.N]]), **dict(change)})
        return p

    def choice(n, tk, j):
        """The set and the value that the log fixes: by the first Open, Refine and Reveal, and by the seeds that had preimages then."""
        g = n.log[tk]
        k, r, e = g["key"], g["key"].row, g["named"][j]
        if None in g["first"] + g["second"] or e is None or e >= r.J:
            return None
        low = k.low(g["total"], n.owned(g["S"], g["first"]))
        score, I = k.once(k.places, g["file"], low[j], e, k.ties(g["vw"], g["first"])[j])
        got = k.picks(g["file"], g["mu"], low, g["fine"], n.owned(g["S"], g["second"]), {j: I}, g["named"], [j], n.ranks(k, g["last"], g["second"]))
        return (I.tobytes(), got[j][1]) if score <= r.s0 and got else None

    def given(n, i, k): return {(x["tk"], x["j"], x["ct"]) for x in n.out if (x["i"], x["pk"]) == (i, k.pk)}
    def opened(n, i, k): return sum(g["key"].row.K for g in n.log.values() if (g["i"], g["key"].pk) == (i, k.pk))

    def over(n, i, k):
        """More responses than the row of the true key allows."""
        r, got = k.row, len(n.given(i, k))
        return got > r.Q if r.form == "counts" else r.D * got > n.opened(i, k) + n.copies * r.cap

    def off(n): return any(n.choice(x["tk"], x["j"]) != (x["I"].tobytes(), x["ct"]) for x in n.out)
    def uncovered(n): return not all(x["covered"] for x in n.out)
    def twice(n): return len({x[:2] for x in n.tests}) < len({x[:3] for x in n.tests})
    def wide(n): return any(x[4] and x[5] > 1.5 for x in n.tests)

    def split(n):
        """Two honest signers of one session set the flag of one attempt on unequal values."""
        joined = lambda a, b: a != b and n.log[a]["cm"] in n.log[b]["list"] and n.log[b]["cm"] in n.log[a]["list"]
        return any(a[1] == b[1] and a[2] != b[2] and a[4] and b[4] and joined(a[0], b[0]) for a in n.tests for b in n.tests)


class Process(Party):
    """One process of a party. The disk holds stores and approvals, and counts for the counted form. A corrupt process runs the plain code and skips the named tests, but tests with no name can still refuse it."""

    def __init__(s, net, i, disk, corrupt=False, form="earned", parent=None, machine=0):
        super().__init__(net, i, corrupt)
        s.i, s.disk, s.form, s.keys, s.files, s.states, s.stored, s.rests, s.taken = i, disk, form, {}, {}, {}, {}, {}, None
        net.date += not net.stopped
        s.date, s.machine, s.commits, s.accounts = net.date, machine, 0, []
        s.credit, s.parent = {}, dict(parent.credit) if s.lax("per process") and parent else {}

    def lax(s, rule): return not s.keeps(rule) and not s.corrupt
    def own(s, rule, mine, copy): return mine if s.keeps(rule) or copy is None else copy
    def row_test(s, desc): return dict(list_of_rows=ROWS[desc["row"]][0] == s.form) if s.net.full else {}

    def base(s, test):
        if not test:
            s.fail()
            raise Refused("base")

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.fail()
            raise

    def fail(s):
        if s.taken in s.states and not s.lax("erase at a failure"):
            s.erase(s.taken, "failed check")

    def erase(s, cm, rule):
        st = s.states.pop(cm)
        if s.lax(rule):
            s.put(s.books(st), s.has(s.books(st)) + st["key"].row.D * len(st["gone"]))

    def find(s, cm):
        """The state under cm. A request from another account is refused and leaves it."""
        s.taken = None
        s.base(cm in s.states)
        s.need(account_at_each_step=s.net.caller == s.states[cm]["account"])
        return s.states[cm]

    def at(s, cm, now):
        """The state that the step before left. A refusal in this step erases it."""
        st, s.taken = s.find(cm), cm
        if now != "respond":
            s.need(**{now + "_once": now not in st["done"]})
        s.need(order=BEFORE[now] in st["done"])
        st["done"].add(now)
        return st, st["key"], st["key"].row

    # the credit
    def books(s, st, gid=None, account=None):
        """The name of a credit: the gid and the account of the state."""
        gid, account = s.own("credit of the state", st["key"].gid, gid), s.own("kept account", st["account"], account)
        s.base(gid in s.keys)
        return None if s.lax("per key") else gid, None if s.lax("per account") else account

    def has(s, name): return s.credit.get(name, s.keys[name[0]].row.cap if s.lax("zero at start") else 0)

    def put(s, name, x):
        s.credit[name] = x
        if s.lax("never loaded"):
            s.disk["credit"][name] = x

    def gap(s, rule):
        """Another request runs between a test and its change."""
        if s.lax(rule) and s.net.between:
            other, s.net.between = s.net.between, None
            other()

    def earn(s, name, r, k=None):
        x = s.has(name)
        s.gap("one act at Open")
        x += s.own("K from the row", r.K, k)
        s.put(name, x if s.lax("cap") else min(r.cap, x))

    @step("desc", "pk", "certs", "gid?")
    def recover(s, desc, pk, certs, gid=None):
        n, s.taken = s.net, None
        s.base(pk in s.disk["stores"] and len(certs) == desc["N"])
        gid = s.own("form gid", H("gid", desc, pk), gid)
        s.need(form=desc["form"] == s.form, **s.row_test(desc), certs=all(n.valid(vk, x, gid) for (_, vk), x in zip(n.ids, certs)), recover_once=gid not in s.keys)
        sets, most = desc.get("sets"), LISTED.get(desc["row"])
        s.need(list_of_sets=(sets is None) == (most is None) and all(len(S) == desc["T"] and rising(S) and set(S) <= set(range(desc["N"])) for S in sets or ())
               and all(sum(l in S for S in sets or ()) <= (most or 0) for l in range(desc["N"])))
        s.keys[gid] = n.true[pk].under(desc, gid)
        s.credit = {**{a: x for a, x in s.credit.items() if a[0] != gid}, **s.parent, **(s.disk["credit"] if s.lax("never loaded") else {})}
        return True

    @step("gid", "body", "name?")
    def file(s, gid, body, name=None):
        s.taken = None
        s.base(gid in s.keys and body.keys() == {"centred", "v"} and body["v"].shape == (256,))
        s.files[s.own("own name", s.net.name(s.keys[gid], body), name)] = gid, body
        return True

    def admit(s, account):
        """A host that bounds its accounts forgets one that holds no state, or refuses the new one."""
        if account in s.accounts:
            return
        if s.net.room and len(s.accounts) >= s.net.room and not s.corrupt:
            idle = [a for a in s.accounts if all(x["account"] != a for x in s.states.values())]
            s.need(accounts_in_use=idle)
            old = (idle or s.accounts)[0]
            s.accounts.remove(old)
            s.credit = {a: x for a, x in s.credit.items() if a[1] != old}
        s.accounts.append(account)

    @step("gid", "bytes?")
    def commit(s, gid, bytes=None):
        n, s.taken = s.net, None
        s.base(gid in s.keys)
        s.admit(n.caller)
        k, s.commits = s.keys[gid], s.commits + 1
        drawn = n.source(s.commits) if n.source and not s.corrupt else s.fresh(48)
        mine = [x * s.keeps(rule + " in the token") for rule, x in (("count", s.commits), ("date", s.date), ("machine", s.machine))]
        r, tk = k.row, H("token", s.disk["stores"][k.pk]["own"], gid, s.i, s.own("fresh bytes", drawn, bytes), mine)
        sd = [H("seed", w, tk) for w in (1, 1 if s.lax("two seeds") else 2)]
        y, u, index, err = nonces(num(sd[0] if s.lax("draws from the token") else H("nonce", tk)), r.K, k.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)
        if s.lax("attempt in draws"):
            y, u, index, err = (np.repeat(x[:1], r.K, 0) for x in (y, u, index, err))
        cm = tuple(n.digest(k, w + 1, s.i, x) for w, x in enumerate(sd))
        st = s.states[cm[0]] = dict(key=k, account=n.caller, tk=tk, sd=sd, cm=cm, y=y, u=u, index=index, err=err, done={"commit"}, sets={}, kept=set(), picks={}, flags=set(), gone=[])
        if s.lax("rise at Open only"):
            s.earn(s.books(st), r)
        return cm, k.padded(index, n.uses("owner", s.i), sd)

    @step("cm", "list", "total", "fd", "S?", "k?", "gid?", "account?")
    def open(s, cm, list, total, fd, S=None, k=None, gid=None, account=None):
        n, (st, key, r) = s.net, s.at(cm, "open")
        name, early = s.books(st, gid, account), s.lax("rise last")
        if early:
            s.earn(name, r, k)
        if r.N == r.T:
            S = tuple(range(r.T))
        else:
            s.base(S and set(S) <= set(range(r.N)))
            s.need(size=len(S) == r.T, distinct=rising(S), member=s.i in S)
        s.base(len(list) == len(S) and formed(total, (r.K, r.n2), 16 * r.n) and fd in s.files)
        s.need(own_pair=s.i in S and list[S.index(s.i)] == st["cm"], file_of_the_key=s.files[fd][0] == key.gid)
        if r.N > r.T:
            s.prepare(key, S)
        if not early:
            s.earn(name, r, k)
        st.update(S=S, list=list, total=total, file=s.files[fd][1], vw=H("view", key.gid, n.uses("view set", S), n.uses("view list", list), n.uses("view sum", total), n.uses("view file", fd)))
        if not s.corrupt:
            n.log.setdefault(st["tk"], dict(st, i=s.i, first=[n.pre.get(x[0]) for x in list], fined={}))
        return st["sd"][0]

    def prepare(s, k, S):
        """The set is listed, or the application approves it. Then the rest is formed."""
        if k.row.number in LISTED:
            s.need(listed=S in k.desc.get("sets", ()))
        else:
            s.need(set_approval=S not in s.net.denied)
        s.net.unasked |= S in s.net.denied and not s.corrupt
        s.rest(k, S)

    @step("cm", "seeds", "named", "fd?", "ties?")
    def refine(s, cm, seeds, named, fd=None, ties=None):
        n, (st, k, r) = s.net, s.at(cm, "refine")
        s.base("vw" in st and len(seeds) == len(st["S"]) and len(named) == r.K and all(e is None or 0 <= e < 512 * 256 for e in named))
        s.need(first_seeds=all(n.digest(k, 1, l, x) == c[0] for l, x, c in zip(st["S"], seeds, st["list"])), range=all(e is None or e < r.J for e in named))
        st["file"] = s.own("kept file", st["file"], s.files.get(fd, (0, None))[1])
        low, ties = k.low(st["total"], n.owned(st["S"], seeds)), s.own("form ties", k.ties(st["vw"], seeds), ties)
        out, sets, pad, g = {}, {}, k.pads(2, n.uses("owner", s.i), st["sd"][1])[1], n.log.get(st["tk"], dict(fined={}))
        for j in (j for j, e in enumerate(named) if e is not None):
            score, I = k.once(k.places, st["file"], low[j], named[j], ties[j])
            if score <= r.s0 or not s.keeps("score"):
                keep, d = refine(num(H("refine", st["tk"], j)), st["u"][j], st["index"][j], st["err"][j], I, r.va, r.vb, r.fine, r.r, r.most2)
                sets[j] = I
                if keep or s.corrupt:
                    out[j] = (d + pad[j]) % r.nd
                    g["fined"].setdefault(j, set()).update(I.tolist())
        st.update(low=low, named=named, sets=sets, kept=set(out), vw2=H("view 2", st["vw"], n.uses("view seeds", seeds), n.uses("view offsets", named)))
        g.setdefault("named", named)
        return out

    def pair(s, k, l): return s.disk["stores"][k.pk]["pair"][l]

    @step("cm", "ctx", "msg", "live", "fine", "mu?")
    def reveal(s, cm, ctx, msg, live, fine, mu=None):
        n, (st, k, r) = s.net, s.at(cm, "reveal")
        s.base("vw" in st and (r.N == r.T or "vw2" in st) and rising(live) and set(live) <= st["sets"].keys() and formed(fine, (r.K, r.nb), r.nd))
        s.need(kept=set(live) <= st["kept"], context=len(ctx) < 256,
               approval=any(x[1:] == (ctx, msg) and (x[0] == k.gid or s.lax("approval names gid")) for x in s.disk["approved"]))
        mu = s.own("form mu", k.mu(ctx, msg), mu)
        last = st["vw"] if r.N == r.T else H("view 3", st["vw2"], n.uses("view message", mu), n.uses("view live", live), n.uses("view fine", fine[live] if n.full else fine))
        st.update(mu=mu, live=live, fine=fine, last=last)
        if "mu" not in n.log.get(st["tk"], st):
            n.log[st["tk"]].update(mu=mu, fine=fine, last=last, second=[n.pre.get(x[1]) for x in st["list"]])
        return st["sd"][1], {} if r.N == r.T else {l: H("tag", s.pair(k, l), last, n.uses("tag roles", (s.i, l))) for l in st["S"] if l != s.i}

    def rest(s, k, S):
        if (k.pk, S) not in s.rests:
            s.rests[k.pk, S] = k.rest(s.i, S)
        return s.rests[k.pk, S]

    @step("cm", "seeds", "tags?", "u?")
    def sign(s, cm, seeds, tags=None, u=None):
        n, (st, k, r) = s.net, s.at(cm, "sign")
        s.base("mu" in st and len(seeds) == len(st["S"]))
        s.need(second_seeds=all(n.digest(k, 2, l, x) == c[1] for l, x, c in zip(st["S"], seeds, st["list"])))
        if r.N > r.T:
            s.need(tags=all((tags or {}).get(l) == H("tag", s.pair(k, l), st["last"], n.uses("tag roles", (l, s.i))) for l in st["S"] if l != s.i))
        live = [j for j in st["live"] if j not in st["gone"] or s.lax("erased")]
        u = s.own("form pick", n.ranks(k, st["last"], seeds), u)
        st["picks"] = k.picks(st["file"], st["mu"], st["low"], st["fine"], n.owned(st["S"], seeds), st["sets"], st["named"], live, u) if live else {}
        st["flags"], x = set(), s.rest(k, st["S"])[0]
        for j, (w1, ct, c) in st["picks"].items():
            var = np.repeat([r.v1, r.vw, r.va], [r.n1, 256, r.n2 - 256])
            var[r.n1 + st["sets"][j]] = r.vb
            y, v = np.concatenate([st["y"][j], st["err"][j]]), (1 - r.ups) * times(c - ONE, x)
            flag = s.corrupt or log(np.random.default_rng(num(H("coin", st["tk"], j))).random()) <= -(y * v / var).sum() - (v * v / var).sum() / 2 - log(r.M)
            st["flags"] |= {j} if flag else set()
            if not s.corrupt:
                n.tests.append((st["tk"], j, ct, st["S"], flag, (x * x / k.dev ** 2).mean() / k.m0))
        return sorted(st["flags"])

    @step("cm", "js", "n?", "d?", "gid?", "account?", "S?", "ct?")
    def respond(s, cm, js, n=None, d=None, gid=None, account=None, S=None, ct=None):
        net, asked, s.taken = s.net, H(cm, js, n, d, gid, account, S, ct), None
        if asked in s.stored:
            return s.stored[asked]
        r, name = s.find(cm)["key"].row, s.books(s.states[cm], gid, account)
        price = s.own("form n", len(js), n) * s.own("D from the row", r.D, d) * (s.form == "earned")
        short, late = lambda: price > s.has(name) and s.keeps("credit"), s.lax("credit first")
        if not late and short():
            return s.wait(cm, asked)
        st, k, r = s.at(cm, "respond")
        s.base(js and rising(js) and set(js) <= st["picks"].keys())
        s.need(flag=set(js) <= st["flags"], erased=not set(js) & set(st["gone"]), four=len(st["gone"]) + len(js) <= 4)
        if late and short():
            return s.wait(cm, asked)
        if s.form == "counts":
            s.base(s.disk["res"].get(k.gid, 0) + len(js) <= r.Q or s.corrupt)
            s.disk["res"][k.gid] = s.disk["res"].get(k.gid, 0) + len(js)
        s.gap("one act at Respond")
        s.put(name, s.has(name) - (0 if s.lax("pay") else price))
        st["gone"] += js
        S, out = s.own("kept set", st["S"], S), {}
        for j in js:
            value = s.own("kept pick", st["picks"][j][1], ct)
            z = bare = st["y"][j] + times(ML.sample_in_ball(r.ps, value) - ONE, s.rest(k, S)[1][:r.n1])
            for l in (l for l in S if l != s.i and r.N > r.T):
                label = H("mask", net.uses("mask view", st["last"]), net.uses("mask attempt", j), net.uses("mask value", value))
                z = z + (1 if s.i < l else -1) * net.uses("masks", values(2 ** 20, r.n1, s.pair(k, l), label))
            out[j] = z % 2 ** 20 if r.N > r.T else z if abs(z).max() < 2 ** 18 else None
            if not s.corrupt:
                net.out.append(dict(i=s.i, pk=k.pk, tk=st["tk"], j=j, ct=value, S=S, I=st["sets"][j], bare=bare,
                                    covered=(st["tk"], j, value, S, True) in {x[:5] for x in net.tests} and net.log[st["tk"]]["fined"].get(j) == set(st["sets"][j].tolist())))
        s.stored[asked] = out
        return out

    def wait(s, cm, asked):
        if s.lax("wait is not stored"):
            s.stored[asked] = "wait"
        if s.lax("wait keeps the state"):
            del s.states[cm]
        return "wait"

    @step("cm")
    def expire(s, cm):
        s.taken = None
        s.base(cm in s.states)
        s.need(account_at_Expire=s.net.caller == s.states[cm]["account"])
        s.erase(cm, "expire")
        return True
