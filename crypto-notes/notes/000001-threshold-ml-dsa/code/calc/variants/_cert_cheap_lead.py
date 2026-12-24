"""Parts of certificates_cheaper_inputs.py: the coordinator that carries all messages."""
from _cert_cheap_sign import *


class Halt(Exception):
    """A batch ends: by silence, or with a certificate (kind, fields)."""


class Lead(Helper):
    node = Node

    def __init__(s, net, B, H_=None, S=None, lie=None, lies=None, extra=None):
        Helper.__init__(s, net, net.rec[LEAD])
        f = net.file
        s.task = dict(file=H(f), H=tuple(H_ or range(1, (f["NH"] or f["N"]) + 1)), S=tuple(S), B=B, nonce=s.fresh(), **(extra or {}))
        s.lie, s.nodes, s.pub, s.ctr = lie or {}, {h: s.node(net, net.rec[h]) for h in s.task["H"]}, {}, 0
        for h, x in (lies or {}).items():
            s.nodes[h].lie = x

    def all(s, what, /, who=None, **msg):
        out = {h: getattr(s.nodes[h], what)(**msg) for h in who or s.p.H}
        s.pub[what] = out
        if any(x is None for x in out.values()):
            raise Halt("silence", what)
        return out

    def slots(s, name, pts, where):
        s.pub["points", name] = pts
        return s.cheat(name, {x: move(s.p.H, at(where[x]), np.stack([pts[h][x] for h in s.p.H])) for x in where})

    def dealings(s):
        s.p = p = Shape(s.file, s.task, s.task.get("form"))
        s.nonce, s.seed, s.kappa = s.fresh(), s.fresh(), s.fresh()
        s.firsts = s.all("start", task=s.task) | {LEAD: dict(nonce=s.nonce, seed=H(LEAD, s.nonce, s.seed), kappa=H(LEAD, s.nonce, s.kappa))}
        s.id, s.dealt = H(s.task, s.firsts), s.all("deal", firsts=s.firsts)
        s.cd, leaves = s.checker()
        s.lists = s.cheat("lists", {j: s.dealt[j]["list"] for j in p.S} | {LEAD: dict(root=H(leaves))})
        mine = lambda u, h: dict(c={x: y[1][u] for x, y in s.cd.items()}, leaves=leaves, salt=flow(32, s.kappa, "salt", h))
        s.pub["take"] = out = {h: s.nodes[h].take(lists=s.lists, deals={j: s.dealt[j]["to"][h] for j in p.S} | {LEAD: mine(u, h)}) for u, h in enumerate(p.H)}
        if any(x is None for x in out.values()):
            raise Halt("silence", "take")
        return out

    def checker(s): return deal_checker(s.p, s.kappa, LEAD, s.lie.get("skew", lambda d: d))

    def prepare(s):
        """The names of shows and the view that it reads from a helper hold only forms and values that it has sent."""
        pts = s.all("shows", lists=s.all("layouts", lists=s.dealings()))
        p, cl = s.p, claims(s.net, s.p)
        s.early("gamma")
        s.g, echo = s.replied("gamma", "shown", lambda: s.slots("g", pts, s.nodes[p.H[0]].names))
        s.gamma = s.all("coin", name="gamma", echo=echo)[p.H[0]]
        pts = s.all("fold", echo=echo)
        echo = s.all("keep", replies=s.slots("r", pts, {c: cl[c][0] for c in pts[p.H[0]]}))
        s.fold_coin = s.all("coin", name="rho", echo=echo)[p.H[0]]
        pts = s.all("cross", echo=echo)
        s.early("zeta")
        s.c, echo = s.replied("zeta", "crossed", lambda: s.slots("c", pts, {c: cl[c][0] for c in pts[p.H[0]]}))
        s.zeta = s.all("coin", name="zeta", echo=echo)[p.H[0]]
        s.last = s.cheat("last", s.all("masked", echo=echo))
        s.locks = s.all("lock", lists=s.last)
        s.view = s.nodes[p.H[0]].view
        s.dg = H(s.view)
        s.signed({h: (s.locks[h], "lock", s.dg) for h in p.H}, None)
        s.locks[LEAD] = s.sign("lock", s.dg)
        return s

    def early(s, name):
        if s.lie.get("early") == name:
            s.seen = [s.nodes[h].coin(name=name, echo={}) for h in s.p.H if h not in s.net.bad][0]

    def replied(s, coin, what, form):
        """Gives the replies and their echo. With two views one honest helper takes replies first and is asked for the coin, and the others take replies that are formed after it."""
        echo = {}
        if s.lie.get("views") == coin:
            h, s.seen = next(h for h in s.p.H if h not in s.net.bad and h not in s.p.S), None
            echo = s.all(what, who=[h], replies=form())
            s.seen = s.nodes[h].coin(name=coin, echo=echo)
        replies = form()
        return replies, echo | s.all(what, who=[h for h in s.p.H if h not in echo], replies=replies)

    def loads(s):
        p = s.p
        s.ds = s.all("delta", locks=s.locks)
        s.dks = {j: s.ds[j]["dk"] for j in p.S}
        s.signed({j: (s.ds[j]["sig"], "delta", s.dg, s.dks[j]) for j in p.S})
        s.dsum = s.cheat("dsum", sum(p.lam[j] * s.dks[j] for j in p.S) % Q)
        got = s.all("piece", dks=s.dks, dsum=s.dsum)
        s.rows_, chi = {j: got[j] for j in p.S}, H(s.dg, s.net.coin(s.id, "load"))
        s.signed({j: (r["sig"], "row", s.dg, r["chi"], r["row"], r["row2"]) for j, r in s.rows_.items()})
        try:
            test_rows(s, p, s.rows_)
        except Refused:
            raise Halt("silence", "rows")
        for j, r in s.rows_.items():
            if s.keeps("own coin at the coordinator") and r["chi"] != chi:
                raise Halt("other_coin", dict(j=j, r=r, view=s.view))
            first, second = misses(p, chi, r, s.dks[j])
            if s.keeps("slots of the first row") and first or s.keeps("slots of the second row") and second:
                raise Halt("slots", dict(j=j, r=r, view=s.view, dk=s.dks[j], dsig=s.ds[j]["sig"]))
        s.load = dict(dg=s.dg, dks=s.dks, dsum=s.dsum, chi=chi, rows={j: (r["row"], r["row2"]) for j, r in s.rows_.items()})
        s.dg2 = H(s.load)
        out = s.all("rows", rows=s.rows_, sig=s.sign("loaded", s.dg2))
        for h, x in out.items():
            if "complaint" in x:
                raise Halt(*(("silence", h) if s.keeps("a complaint is judged") and Judge(s.net).complaint(**x["complaint"]) is None else ("complaint", x["complaint"])))
            if "cert" in x:
                raise Halt(*(("silence", h) if s.keeps("a certificate is judged") and not s.holds(x["cert"]) else (x["cert"]["kind"], x["cert"])))
            if s.keeps("signatures on the load") and not s.valid(h, x["sig"], "loaded", s.dg2):
                raise Halt("silence", h)
        s.all("go", sigs={h: out[h]["sig"] for h in p.H})
        s.msgs, s.sums = {}, {}
        return s

    def signed(s, msgs, rule="signed shares and rows"):
        for j, m in msgs.items():
            if (s.keeps(rule) if rule else not s.corrupt) and not s.valid(j, *m):
                raise Halt("silence", j)

    def holds(s, cert): return cert.get("kind") in ("sum", "loaded") and getattr(Judge(s.net), cert["kind"])(**cert) == LEAD

    def evidence(s, j, binding, att, rnd, a, m=None, **more):
        return dict(kind="message", kappa=s.kappa, view=s.view, load=s.load, j=j, binding=binding, att=att, rnd=rnd, a=a, m=m or s.msgs[att, rnd][j], lock=s.locks.get(j, bytes(32)), **more)

    def own_challenge(s, att, rnd, binding, out):
        """The challenge comes from the binding and its own sum of row 1. A message under another one is silence."""
        first = s.p.S[0]
        if not s.keeps("challenge at the coordinator"):
            return out[first]["body"]["c"]
        c = np.zeros(NI, np.int64) if rnd == 1 else challenge(binding[0], s.sums[att, 1][first][1]["M"])
        for j, m in out.items():
            if H(m["body"]["c"]) != H(c):
                raise Halt("silence", j)
        return c

    def summed(s, att, rnd, binding, out, place):
        p, (g, pi, sl, x, u) = s.p, where(s.p, place)
        sums, c = {i: {} for i in p.S}, s.own_challenge(att, rnd, binding, out)
        for j, m in out.items():
            if not s.corrupt:
                try:
                    read_round(s, s.view, s.dg2, j, binding, att, rnd, m["body"], m["sig"], s.locks[j])
                except Refused:
                    raise Halt("silence", j)
            for a, (M, t) in m["body"]["rows"].items():
                if not s.corrupt and not passes(s.net, p, s.cd, s.g, LEAD, j, a, att, m["body"]["c"], M, t, p.lam[j] * s.dks[j] % Q):
                    raise Halt("message", s.evidence(j, binding, att, rnd, a))
        for a in ROUND[rnd]:
            e = s.g["hand", x, a][u]
            D = e[:, :ROWS[a] // NI].T.reshape(-1) if a in (2, 3) else e.reshape(-1)[:ROWS[a]]
            M = (D + sum(m["body"]["rows"][a][0] for m in out.values())) % Q
            for i in p.S:
                Mi, t = s.cheat(("sum", a), (M, sum(m["body"]["rows"][a][1][i] for m in out.values()) % Q, i, att))[:2]
                sums[i][a] = dict(M=Mi, tag=t, sig=s.sign("sum", s.dg2, i, binding, att, a, c, Mi, t, None))
        return sums

    def attempt(s, att, M, ctr=None, upto=4, **more):
        """Gives the signature, or None at a rejection."""
        binding, sums = (M, s.ctr if ctr is None else ctr), {i: {} for i in s.p.S}
        for j in s.p.S:
            s.nodes[j].approved.add(M)
        for rnd in range(1, upto + 1):
            out = {j: s.nodes[j].round(att=att, rnd=rnd, binding=binding, sums=sums[j], sig=s.sign("start", s.dg2, att, binding), **(more if rnd == 1 else {})) for j in s.p.S}
            s.msgs[att, rnd] = out
            for j, x in out.items():
                if x is None or "cert" in x:
                    raise Halt(*(("silence", j) if x is None or s.keeps("a certificate is judged") and not s.holds(x["cert"]) else (x["cert"]["kind"], x["cert"])))
            for j, x in out.items():
                if "rejected" in x:
                    if s.keeps("public test at the coordinator") and (rnd != 3 or public_test(sums[j][2]["M"], sums[j][3]["M"])):
                        raise Halt("silence", j)
                    return None
            if rnd < 4:
                sums = s.sums[att, rnd] = s.summed(att, rnd, binding, out, more.get("place", att))
        return out[s.p.S[0]]


def named(net, run, judge=Judge):
    """Runs a batch until it halts, and gives the name that the judge finds in its certificate."""
    try:
        run()
    except Halt as e:
        return None if e.args[0] == "silence" else getattr(judge(net), e.args[0])(**e.args[1])
