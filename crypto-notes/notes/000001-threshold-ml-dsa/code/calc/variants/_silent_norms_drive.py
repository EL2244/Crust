"""The coordinator's side of the signer in silent_norms_inputs.py: honest relays with places for lies. Corrupt parties speak last in each round."""
from _silent_norms_rounds import *


def deal(p, true, salt, record, **more):
    p.expect(true)
    p.net.ideal["wire", p.name, salt] = sent = (record["share"] + p.pad(salt)) % Q
    return p.take_deal(salt=salt, record=record | dict(share=sent), **more)


def born(net, N, T, corrupt):
    net.corrupt, net.key = set(corrupt), stock_key(net.rng)
    ps = {j: Full(net, j, j in corrupt) for j in range(1, N + 1)}
    net.ps, net.lks = ps, [p.lk for p in ps.values()]
    net.recs = records(net, net.key, net.lks, T)
    return ps, [deal(p, b"dealer", b"salt", net.recs[j]) for j, p in ps.items()][0]


class Session:
    def __init__(r, net, ps, kid, S, **more):
        r.net, r.kid, r.S, r.ps = net, kid, tuple(S), {j: ps[j] for j in sorted(set(S), key=lambda j: ps[j].corrupt)}
        r.fresh = more.pop("fresh", None) or {j: p.fresh_value() for j, p in r.ps.items()}
        names = {p.join(kid=kid[j] if isinstance(kid, dict) else kid, S=r.S, fresh=r.fresh, **more) for j, p in r.ps.items()}
        r.name, r.n, r.run, r.atts, r.masks = names.pop() if len(names) == 1 else None, 0, None, [], []
        r.good = [j for j, p in r.ps.items() if not p.corrupt]

    def each(r, f): return {j: f(j, p) for j, p in r.ps.items()}
    def but(r, d, j): return {i: x for i, x in d.items() if i != j}
    def view(r): return next(iter(r.ps.values())).ses[r.name]

    def batch(r, na=8, nm=3, stop=None, move=0, sums=None):
        if r.name is None:
            return None
        r.n += 1
        names = set(r.each(lambda j, p: p.batch_join(ses=r.name, counts=dict.fromkeys(r.S, r.n), shape=(na, nm))).values())
        if len(names) != 1 or None in names:
            return None
        b, ses = names.pop(), r.view()
        P, net = ses["P"], r.net
        if any((b, x) not in net.ideal for x in ses["lk"].values()):
            return None
        g = net.top(ses, b, "I", P.B + 3, 3)
        shown = r.each(lambda j, p: p.batch_nonce(name=b, g=g))
        more = dict(sums={k: (sum(x[k] for x in shown.values()) + sums) % 32 for k in ("Im", "Im2")}) if sums else {}
        o = (net.top(ses, b, "Im", P.b, P.a) + move) % 2 ** P.a if P.b > P.a else None
        r.each(lambda j, p: p.batch_outputs(name=b, hat=net.hat(ses, b), o=o, shown=r.but(shown, j), **more))
        r.atts += [(b, i) for i in range(na)]
        r.masks += [(b, i) for i in range(nm)]
        r.g = getattr(r, "g", {}) | {b: g}
        if stop or not all(r.each(lambda j, p: p.batch_check(name=b)).values()) or not all(r.each(lambda j, p: p.batch_pass(name=b)).values()):
            return b if stop else None
        return b

    def keytest(r, b, number=0, stop=None, named=None, early=None, seen=None, late=None):
        """stop names the step before which the run stalls. early tosses chi before the corrections, and late tosses the weights before the bindings."""
        if b is None:
            return None
        binds, name = r.each(lambda j, p: p.run_join(ses=r.name, batch=b, number=number)), H("run", b, number)
        if None in binds.values() or late and not toss(r.ps, name, "combos", lambda coin, _: late(coin, binds, name)):
            return None
        r.each(lambda j, p: p.run_bind(name=name, binds=r.but(binds, j)))
        if stop == "send":
            return name
        if early and not toss(r.ps, name, "chi", lambda coin, _: early(coin)):
            return None
        r.each(lambda j, p: p.run_send(name=name, **({} if named is None or p.corrupt else dict(named=named))))
        if not all(r.each(lambda j, p: p.run_product(name=name) or named is not None).values()) or not all(toss(r.ps, name, u) for u, done in (("chi", early), ("combos", late)) if not done):
            return None
        opens = r.each(lambda j, p: p.run_open(name=name))
        if seen is not None:
            seen.append((name, binds, opens))
        if stop == "test" or None in opens.values():
            return name if stop else None
        for f in (lambda j, p: p.run_test(name=name, opens=r.but(opens, j)), lambda j, p: p.run_answer(name=name), lambda j, p: p.run_pass(name=name)):
            if not all(x for j, x in r.each(f).items() if j in r.good):
                return None
        r.run = name
        return name

    def ready(r, **kw): return r.keytest(r.batch(**kw))

    def attempt(r, msg=b"m", ctx=b"", att=None, mask=None, hook=None, skip=(), until=6, ask=None, cont=None, gone=(), **first):
        """One attempt, up to step until, or on from where cont stopped. hook(rnd, j, shares) gives further fields of a reply."""
        array = lambda x, who: all(isinstance(x[j], np.ndarray) for j in who)
        if cont:
            out, shares = cont, cont.rounds[cont.at]
        else:
            out, ask = Box(att=att or r.atts.pop(0), mask=mask or r.masks[0], rounds={}, released=False, read=False, at=1), ask or (lambda j: {})
            r.now = shares = out.rounds[1] = {}
            for j, p in r.ps.items():
                shares[j] = p.sign(ses=r.name, att=out.att, **(dict(msg=msg, ctx=ctx, mask=out.mask, run=r.run) | ask(j)), **first)
        r.att = out.att
        for rnd in range(out.at + 1, until + 1):
            if rnd in skip:
                continue
            if not array(shares, shares):
                break
            last, shares = {j: x for j, x in shares.items() if rnd == 2 or j not in gone}, {}
            r.now, out.rounds[rnd], out.at = shares, shares, rnd
            for j, p in ((j, r.ps[j]) for j in last):
                shares[j] = p.go(ses=r.name, att=out.att, rnd=rnd, **(dict(shares=r.but(last, j)) | (hook(rnd, j, last) if hook else {})))
            if rnd == 4 and any(array(shares, [j]) for j in r.good):
                out.read = True
                r.masks = [m for m in r.masks if m != out.mask]
        out.released, out.open = out.at == 6 and array(shares, r.good), array(shares, shares)
        [p.close(ses=r.name, att=out.att) for p in r.ps.values() if until == 6]
        return out

    def state(r, att, j=None): return r.ps[j or r.good[0]].ses[r.name]["att"][att]

    def nonce(r, att):
        ses = r.view()
        return centre(sum(r.net.ideal[att[0], ses["lk"][j]]["Y"][att[1]] for j in r.S) - 2 * G * r.g[att[0]][att[1]] - ses["P"].c0)

    def refused(r, att, low=True):
        """The tests on the low part and on the response, on the true values."""
        ses, a, key = r.view(), r.state(att), r.net.key
        P, true = consts(ROWS[ses["rec"]["T"]], ses["rec"]["T"]), lambda k: sum(r.net.ideal[att[0], ses["lk"][j]][k][att[1]] for j in r.S)
        psi, psi2 = (true("xi") + 8 * times(a["chat"], key.s[:L])) % Q, (true("xi2") - 16 * times(a["chat"], key.s[L:])) % Q
        hints = may(P, psi2, a["w1"], centre(times(a["chat"], power2round(key.t)[1]))).sum()
        return bool(((psi < P.lo) | (psi >= P.hi)).any() or low and (((psi2 < P.lo2) | (psi2 >= P.hi2)).any() or hints > OMEGA))

    def false(r, out): return out.released and (r.refused(out.att) or stock(r.net.key, r.state(out.att)["mu"], r.nonce(out.att)) is None)

    def signature(r, out, ctx, msg, boss=None):
        a, key = r.state(out.att), r.net.key
        d = sum(out.rounds[4].values()) % Q
        return (boss or Coordinator(r.net, 0)).output(pk=key.pk, A=key.A, t1=power2round(key.t)[0], ctx=ctx, msg=msg, w1=a["w1"], d=d, g=r.g[out.att[0]][out.att[1]], c0=r.view()["P"].c0, last=sum(out.rounds[6].values()) % Q)

    def until(r, win, tries=24, **kw):
        """Attempts until win holds, with new batches as needed."""
        more = kw.pop("batch", {})
        for _ in range(tries):
            if (not r.atts or not r.masks) and r.batch(**more) is None or r.run is None:
                return False
            out = r.attempt(**kw)
            if win(out):
                return out
            if all(p.ses[r.name]["dead"] for j, p in r.ps.items() if j in r.good):
                return False
        return False

    def approve(r, msg=b"m", ctx=b""): [p.approve(r.kid, r.S, ctx, msg) for p in r.ps.values()]


def fixer(r, c, delta=None):
    """The cheater c moves its share on each band so that the test passes. It mends its tags if it knows the key of the verifier."""
    def move(rnd, share, tags, a):
        if rnd not in (3, 5) or any(not isinstance(x, np.ndarray) or x.shape != share.shape for x in r.now.values()):
            return share
        d = a["d2"][a["J"]] if rnd == 3 else a["d"][a["I"]]
        err = (d - sum(r.now.values()) - share - Q // 2) % Q
        for j in tags:
            tags[j] = (tags[j] + (delta or 0) * err) % Q
        return (share + err) % Q
    r.ps[c].lie["move"] = move


def honest(N, T, S, count):
    def play(net):
        ps, kid = born(net, N, T, ())
        r = Session(net, ps, kid, S)
        fine = r.ready() is not None
        for i in range(count):
            msg, ctx = b"m%d" % i, b"c" * (i % 2)
            r.approve(msg, ctx)
            out = r.until(lambda o: o.released, 80, msg=msg, ctx=ctx)
            sig = out and r.signature(out, ctx, msg)
            fine = fine and bool(sig) and sig == stock(net.key, mu_of(net.key.pk, ctx, msg), r.nonce(out.att))
        return fine and all(x[1] == "close" for x in net.refused)
    return play
