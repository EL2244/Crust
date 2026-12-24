"""The coordinator's side for carried_inputs.py: honest relays with places for lies. Corrupt parties speak last in each round."""
from _carried_rounds import *


def born(net, N, T, corrupt, form="stock"):
    ps = {j: Full(net, j, j in corrupt) for j in range(1, N + 1)}
    net.recs = records(net, [p.lk for p in ps.values()], T, form)
    for j, p in ps.items():
        p.store[net.recs[j]["kid"]] = net.recs[j]
    return ps, net.recs[1]["kid"]


class Session:
    def __init__(r, net, ps, kid, S, late=None, **more):
        r.net, r.kid, r.S, r.ps = net, kid, tuple(S), {j: ps[j] for j in sorted(set(S), key=lambda j: ps[j].corrupt)}
        fresh = {j: p.fresh_value() for j, p in r.ps.items()}
        names = {p.join(kid=kid, S=r.S, fresh=fresh, **more) for p in r.ps.values()}
        r.name, r.n, r.atts, r.true, r.free = names.pop() if len(names) == 1 else None, 0, [], {}, []
        r.good = [j for j, p in r.ps.items() if not p.corrupt]
        if r.name:
            r.each(lambda j, p: late(p, r.name) if late and p.corrupt else p.tag_share(ses=r.name))
            r.each(lambda j, p: p.take_keys(ses=r.name))

    def each(r, f): return {j: f(j, p) for j, p in r.ps.items()}
    def but(r, d, j): return {i: x for i, x in d.items() if i != j}
    def view(r, j=None): return r.ps[j or r.good[0]].ses[r.name]
    def fine(r, d): return all(d[j] is not None for j in r.good)
    def approve(r, msg=b"m", ctx=b""): [p.approve(r.kid, r.S, ctx, msg) for p in r.ps.values()]

    def batch(r, new=3, na=6, carry=(), stop=None, number=None, on=None, named=None, early=None, move=0):
        """One batch. carry lists carried nonces, on(j) gives a request for each signer, and stop names the step before which it stalls. early runs when coin 2 shows before the corrections."""
        if r.name is None:
            return None
        r.n = number = number or r.n + 1
        pool = list(carry) + [(number, i) for i in range(new)]
        ask = on or (lambda j: [pool[a % len(pool)] for a in range(na)])
        names = set(r.each(lambda j, p: p.batch_join(ses=r.name, number=number, new=new, on=ask(j))).values())
        if len(names) != 1 or None in names:
            return None
        b, net = names.pop(), r.net
        c = r.ps[r.good[0]].ctxs[b]
        P, key = c["ses"]["P"], number == 1
        send = lambda: r.each(lambda j, p: p.key_send(name=b, **({} if named is None or p.corrupt else dict(named=named))))
        if stop == "join":
            return b
        if key and not early and not (r.fine(send()) and stop != "turn" and (r.fine(r.each(lambda j, p: p.key_turn(name=b))) or named is not None)):
            return b if stop else None
        g = (net.added(c, "I", P.B + 3, 3) + move) % 8
        r.each(lambda j, p: p.batch_nonce(name=b, g=g))
        hat = net.added(c, "I2", P.B2 + 4, 4)
        roots = r.each(lambda j, p: p.batch_root(name=b, hat=hat))
        r.each(lambda j, p: p.batch_roots(name=b, roots=r.but(roots, j)))
        for i in range(new):
            r.true[number, i] = {j: p.ctxs[b]["v"]["newY"][i] for j, p in r.ps.items()}, g[i]
        for a in range(na):
            r.true["att", number, a] = {j: p.ctxs[b]["v"] for j, p in r.ps.items()}
        if stop == "coin" or not toss(r.ps, b, "tie", early and (lambda coin, _: early(coin, b))):
            return b if stop else None
        if key and early and not (r.fine(send()) and r.fine(r.each(lambda j, p: p.key_turn(name=b)))):
            return None
        r.shown = shown = r.each(lambda j, p: p.batch_show(name=b))
        if stop == "check" or not r.fine(shown) or not r.fine(r.each(lambda j, p: p.batch_check(name=b, shown=r.but(shown, j)))) or stop == "pass":
            return b if stop else None
        if not r.fine(r.each(lambda j, p: p.batch_pass(name=b))):
            return None
        r.atts += [(number, a) for a in range(na)]
        return b

    def attempt(r, att=None, msg=b"m", ctx=b"", until=5, force=(), cont=None, hook=None, **first):
        """One attempt up to step until. force names the steps whose incoming sum the coordinator moves into the window. hook(step, out) gives further fields."""
        out = cont or Box(att=att or r.atts.pop(0), at=0, parts={}, sums={}, released=False)
        steps = {1: "sign", 2: "second", 3: "third", 4: "fourth", 5: "fifth"}
        for k in range(out.at + 1, until + 1):
            more = dict(msg=msg, ctx=ctx, **first) if k == 1 else {}
            if k in (2, 3, 4):
                total = sum(out.parts[k - 1].values())
                total = total if k == 2 else total % Q
                if k in force:
                    P = r.view()["P"]
                    lo, hi = (P.lo2 + 70000, P.hi2 - 70000) if k == 3 and force[k] == "deep" else (P.lo2, P.hi2) if k == 3 else (P.lo, P.hi)
                    total = np.clip(total, lo, hi - 1)
                more["total"] = out.sums[k] = total
            got = out.parts[k] = r.each(lambda j, p: getattr(p, steps[k])(ses=r.name, att=out.att, **(more | (hook(k, j, out) if hook else {}))))
            out.at = k
            if any(got[j] is None or isinstance(got[j], str) for j in got if j in r.good or k < 5):
                [p.close(ses=r.name, att=out.att) for p in r.ps.values() if k < 3]
                return out
        out.released = out.at == 5
        return out

    def state(r, att, j=None): return r.view(j)["atts"][att]

    def nonce(r, att):
        Y, g = r.true[r.state(att)["nonce"]]
        return centre(sum(Y.values()) - sum(v["m"][att[1]] for v in r.true["att", att[0], att[1]].values()) - 2 * G * g - r.view()["P"].c0)

    def false(r, out):
        """A release that the tests refuse on the true values, or that is not a pass of FIPS 204's loop on the true nonce under the same challenge."""
        if not out.released:
            return False
        a, key, rec = r.state(out.att), r.net.key, r.view()["rec"]
        P, vs = consts(rec["form"], ROWS[rec["form"], rec["T"]], rec["T"]), r.true["att", out.att[0], out.att[1]]
        xi = sum(r.view(j)["nonces"][a["nonce"]]["xi"][0] for j in r.ps)
        psi, psi2 = (xi + 8 * times(a["chat"], key.s[:L])) % Q, (sum(v["xi2"][out.att[1]] for v in vs.values()) - 16 * times(a["chat"], key.s[L:])) % Q
        sig = stock(key, a["mu"], r.nonce(out.att))
        return bool(((psi < P.lo) | (psi >= P.hi)).any() or ((psi2 < P.lo2) | (psi2 >= P.hi2)).any() or hints(P, psi2, a["w1"], centre(times(a["chat"], power2round(key.t)[1]))) > OMEGA or sig is None or sig[:48] != a["ct"])

    def signature(r, out, ctx=b"", msg=b"m", boss=None, **more):
        a, key = r.state(out.att), r.net.key
        return (boss or Coordinator(r.net, 0)).output(pk=key.pk, A=key.A, t1=power2round(key.t)[0], ctx=ctx, msg=msg, w1=a["w1"], psi=out.sums[4], g=r.true[a["nonce"]][1], c0=r.view()["P"].c0,
                                                      u=sum(x[0] for x in out.parts[5].values()), m=sum(x[1] for x in out.parts[5].values()), **more)

    def forget(r):
        """Drops what only ended batches and attempts hold, to spare memory."""
        for k in [k for k in r.net.ideal if k[0] == "key" and isinstance(k[2], tuple)]:
            del r.net.ideal[k]
        for p in r.ps.values():
            p.ctxs.clear()
            p.ses[r.name]["atts"] = {x: a for x, a in p.ses[r.name]["atts"].items() if a["stage"] < 8}
        r.net.roots.clear()

    def frees(r): return [x for x, m in r.view()["marks"].items() if m == "free"]

    def until(r, win, tries=40, more=None, again=True, **kw):
        """Attempts until win holds, with new batches that carry all free nonces."""
        for _ in range(tries):
            r.atts = [x for x in r.atts if r.view()["marks"][r.state(x)["nonce"]] == "free"]
            if not r.atts and r.batch(**(dict(new=2, na=6, carry=r.frees()) | (more or {}))) is None:
                return False
            if again:
                r.approve(kw.get("msg", b"m"), kw.get("ctx", b""))
            out = r.attempt(**kw)
            if win(out):
                return out
            if any(r.view(j)["dead"] for j in r.good):
                return False
        return False


def honest(N, T, S, count, form="stock"):
    def play(net):
        ps, kid = born(net, N, T, (), form)
        r = Session(net, ps, kid, S)
        fine, carried = r.batch() is not None, 0
        for i in range(count):
            msg, ctx = b"m%d" % i, b"c" * (i % 2)
            r.approve(msg, ctx)
            out = r.until(lambda o: o.released, 120, again=False, msg=msg, ctx=ctx)
            sig = out and r.signature(out, ctx, msg)
            fine = fine and bool(sig) and (form != "stock" or sig == stock(net.key, mu_of(net.key.pk, ctx, msg), r.nonce(out.att)))
            carried += bool(out) and r.state(out.att)["nonce"][0] != out.att[0]
        net.carried = carried
        return fine and carried > 0 and all(x[1] == "close" for x in net.refused)
    return play
