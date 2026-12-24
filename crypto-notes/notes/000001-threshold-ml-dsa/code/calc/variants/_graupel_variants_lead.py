"""The coordinator for graupel_variants_toy.py. It sees all messages. Plays change its replies through the arguments of its steps."""
from _graupel_variants_forms import *

KIND = dict(trial=Trial, paired=Paired, checked=Checked, spare=Spare, served=Served)


class Key:
    """A dealt key: dealer, parties and evaluators. C is the set of corrupt parties, and bad that of corrupt evaluators. same holds the evaluators of another key, which serve this one too."""

    def __init__(k, w, form, N=3, T=3, C=(2, 3), fault=None, servers=1, f=0, bad=(), tags=False, keys=None, first=None, spoil=False, same=None):
        w.C, w.fault, k.w, k.form = set(C), fault, w, form
        k.servers = same or [Server(w, n, n in bad) for n in range(servers)] if form == "served" else []
        k.dealer = Dealer(w, "dealer")
        out = k.dealer.deal(form=form, T=T, N=N, evaluators=[k.servers[n].vk for n in keys or range(len(k.servers))], f=f, tags=tags)
        k.made = out is not None
        if k.made:
            k.K, k.group, k.table = k.dealer.K, out["group"], out["table"]
            k.p = {i: KIND.get(form, Signer)(w, k.K, k.group, k.table, r) for i, r in out["records"].items()}
            for e, rec in zip(k.servers, out["servers"]):      # first: a record from a stranger comes before that of the dealer
                e.spoil = spoil and e.corrupt
                first and e.take(**rec | first), e.take(**rec)
            k.given = out["servers"]


class Run:
    def __init__(r, k, S=None, blocks=4):
        r.k, r.w, r.S = k, k.w, list(S or sorted(k.p))
        r.task = dict(kid=H("key", k.group), blocks=blocks, S=r.S)

    def ask(r, name, only=None, **msg):
        """All signers get this message. A field that is a function is called on the receiver. Gives None if one refuses."""
        def call(i):
            try:
                return getattr(r.k.p[i], name)(**{f: v(i) if callable(v) else v for f, v in msg.items()})
            except KeyError:      # the step reads a value that the party does not hold
                r.w.refused.append((i, name, "not held"))
        out = {i: r.w.show(call(i)) for i in only or dict.fromkeys(r.S)}
        return None if any(v is None for v in out.values()) else out

    def total(r, rows): return [sum(r.w.val(x) for x in col) % PRIME for col in zip(*rows)]
    def listed(r, out, pick=lambda x: x): return [pick(out[i]) for i in r.S]

    def coin(r, first="p1"):
        a = r.ask(first, task=r.task)
        r.cms = a and r.listed(a)
        b = a and r.ask("p2", cms=r.cms)
        r.ops = b and r.listed(b)
        r.toss = b and H("coin", H("task", r.task), r.S, r.cms, r.ops)
        return bool(b)

    def request(r, **more): return dict(group=r.k.group, task=r.task, cms=r.cms, coin=r.toss) | more

    def joined(r, answers):
        """Equal answers of several evaluators, with all their tags."""
        return answers[0] | dict(tags=[t for a in answers for t in a["tags"]])

    def evaluated(r, who=None, **more):
        got = [e.blocks(**r.request(**more)) for e in who or r.k.servers]
        return None if None in got else [r.joined(x) for x in zip(*got)]

    def served(r, j, c, v, who=None, **more):
        got = [e.attempt(**r.request(j=j, c=c, v=v, **more)) for e in who or r.k.servers]
        return dict(ct=const(0), digests=(b"", b""), tags=[]) if None in got else r.joined(got)

    def bodies(r, out, end=True):
        if out:
            r.bid, J = out[r.S[0]]["bid"], sorted(out[r.S[0]]["parts"])
            r.wcm = {j: r.listed(out, lambda x: x["parts"][j][0]) for j in J}
            r.wsum = {j: r.total(r.listed(out, lambda x: x["parts"][j][1]))[0] for j in J}
            r.view0 = H("view bodies", r.bid, r.S, r.wcm, r.wsum) if end else None
        return bool(out) and (not end or bool(r.ask("end", cms=r.wcm, sums=r.wsum)))

    def batch(r, **msg):
        if not r.coin():
            return False
        if r.k.form == "served" and "blocks" not in msg:
            msg["blocks"] = r.evaluated()
        return r.bodies(r.ask("p3", ops=r.ops, **{f: v(r) if callable(v) else v for f, v in msg.items()}))

    def name(r, S, n, J, end=True):
        r.S = list(S)
        return r.bodies(r.ask("rename", S=r.S, n=n, J=J), end)

    def open(r, J, msg):
        """Round 1: the openers, and the challenge of each attempt."""
        [r.k.p[i].approved.add(msg) for i in r.S]
        out = r.ask("r1", bid=r.bid, J=J, msg=msg)
        if not out:
            return False
        r.J, r.mu = J, H("mu", msg)
        view = H("opening view", r.view0, J, r.mu)
        vkey = {i: functools.reduce(xor, [out[l]["parts"][i] for l in sorted(set(r.S) - {i})]) for i in r.S}
        r.wop = {j: [xor(out[i]["masked"][j], r.w.F(vkey[i], "view mask", view, i, j)) for i in r.S] for j in J}
        r.w.show(r.wop)
        r.picks()
        return True

    def bare(r, sums, ops, *label): return [(t - sum(nums(o, len(sums), r.bid, i, label)[n] for i, o in zip(r.S, ops))) % PRIME for n, t in enumerate(sums)]

    def picks(r):
        r.wt = {j: r.bare([r.wsum[j]], r.wop[j], "w", j)[0] for j in r.J}
        r.c = {j: challenge(r.mu, r.wt[j]) for j in r.J}

    def value(r, **msg):
        """Round 2. Gives the true sums."""
        if r.k.form == "served" and "cts" not in msg:
            msg["cts"] = {j: r.served(j, r.c[j], None) for j in r.J}
        r.two = r.ask("r2", ops=r.wop, **msg)
        first = {"checked": lambda x: x[0]}.get(r.k.form, lambda x: x)
        r.v = r.two and {j: r.total(r.listed(r.two, lambda x: first(x[j])))[0] for j in r.J}
        return r.v

    def finish(r, j, z, keys):
        """True if the unmasked sum is the response on the nonce of the first honest signer."""
        got = r.total(z)[0] - sum(nums(u, 2, "mask z", r.bid, j, i)[0] for i, u in keys.items() if u)
        return None not in keys.values() and any((got - r.w.val(x + s * c)) % PRIME == 0 for x, c, s in r.w.sent if c == r.c[j])

    def last(r, vs=None, **msg):
        """Round 3 under a lock. Gives the attempts that sign."""
        vs = vs or r.v
        if r.k.form == "served" and "cts" not in msg:
            msg["cts"] = {j: r.served(j, r.c[j], vs[j]) for j in r.J}
        out = r.ask("r3", vs=vs, **msg)
        lock = lambda j: dict(zip(r.S, r.total(r.listed(out, lambda x: x[j][0]))))
        return out and [j for j in r.J if r.finish(j, r.listed(out, lambda x: x[j][1]), {i: r.w.enc.get((r.bid, j, i, y)) for i, y in lock(j).items()})]

    def parts(r, out, n): return {j: r.listed(out, lambda x: x[j][n]) for j in r.J}
    def sums(r, out): return {j: r.total(r.listed(out, lambda x: x[j][2])) for j in r.J}

    def checks(r, vs=None, three={}, four={}, five={}, more=True):
        """Rounds 3 to 5 and, with more, all further responses of the checked form. The dicts replace fields of the replies."""
        now = lambda d: {f: v(r) if callable(v) else v for f, v in d.items()}
        r.three = r.ask("r3", **dict(vs=vs or r.v, cms=r.parts(r.two, 1), sums=r.sums(r.two)) | now(three))
        four_ = r.three and r.ask("r4", **dict(ops=r.parts(r.three, 0), cms=r.parts(r.three, 1), sums=r.sums(r.three)) | now(four))
        r.four = four_ and {j: r.listed(four_, lambda x: x[j]) for j in r.J}
        out, done = four_ and r.ask("r5", **dict(ops=r.four) | now(five)), []
        while more and out and all(out.values()):
            j = next(iter(out[r.S[0]]))
            done += [j] if all(j in o for o in out.values()) and r.finish(j, r.listed(out, lambda x: x[j]), {}) else []
            out = r.ask("more", word="next")
        return done

    def sign(r, J, msg):
        if not (r.open(J, msg) and r.value()):
            return []
        return r.checks() if r.k.form == "checked" else r.last()

    def trial(r, lists=None, **msg):
        out = r.shares = r.coin("t1") and r.ask("t3", ops=r.ops, **msg)
        true = out and r.listed(out, lambda x: [r.w.val(a) for a in x])
        return out and r.ask("t4", entries=lambda i: lists(i, true) if lists else true)
