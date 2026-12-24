"""Parts of certificates_inputs.py: plays for dropped rules of the task and of the signing, for pair keys and replays at the judge, and for three single rules."""
from functools import partial as P

from _cert_tools import *


def ask(r, e, id=None): return r.nodes[e].ask(th=r.th, ask=resign(r, dict(step="ask", frm=C, to="all", id=id or r.b.id, dg=None, body=None, root=None)))
def put(d, k, v): return {**d, k: v}
def body(m, v): return dict(m, body=v)


def keycert(r, j, a, kappa=None):
    """The corrupt coordinator's certificate on the true message of signer j."""
    b = r.b
    return head(r, "key", kappa=kappa or b.kappa, msg=r.seen["row%d" % a][j][a], t=b.t, t2=b.t2, root=None, cor={y: b.shown["cor", C, j, y] for y in (a, "U")}, delta=b.set["deltas"][j], att=r.att)


def frames_signer(g, r, kappa=None):
    r.whole(tries=1)
    return "row1" in r.seen and r.seen["row1"][1] and g.framed(r, keycert(r, 1, 1, kappa))


def pair_key(net, how):
    """A recorded batch, then a second one in which party 1 is led to open its pair key with party 2."""
    g = Group(net, 3, 2, bad=[3, C])
    other = Group(net, 3, 2, bad=[3, C])
    g.more = [other]
    g.restart()
    old = g.run([1, 2])
    old.ready("delta")
    if how == "file":
        r = Run(net, g.nodes[C], g.nodes, g.nodes[C].make(other.name, [1, 2, 3], [1, 2], 4), use={1: g.name, 2: other.name, 3: other.name})
    else:
        r = g.run([1, 2])
    x = r.upto("deal")
    m = x[2]["lists"]["key mask" if how == "step" else "run keys"]
    out = g.nodes[1].peer(th=r.th, theirs=body(m, put(m["body"], 1, H("false"))) if how == "unsigned" else m)
    if not out or how == "sender":
        return bool(out) and out["pair"] == g.recs[1]["pair"][1, 2]
    return g.found({1: share(old, 1, points(old, keys_of(old, g) | {(1, 2): run_key(net, (1, 2), out["pair"], old.b.id)}, 1))})


def two_epochs(net):
    """Two keys on the same pair keys. Helper 2 is started on the second key, and complains on a true row of the first."""
    g = Group(net, 3, 2, bad=[3, C])
    other = Group(net, 3, 2, bad=[3, C], pair={y: v for x in g.recs.values() for y, v in x["pair"].items()})
    g.more = [other]
    g.restart()
    r = Run(net, g.nodes[C], g.nodes, g.nodes[C].make(g.name, [1, 2, 3], [1, 3], 4), use={1: g.name, 2: other.name, 3: g.name})
    r.ready()
    if not r.end or r.end[0] != "cert":
        return False
    return other.found({1: from_slot(slots(r.p, {2: r.end[2]["cert"]["msg"]["body"]["F"], 3: other.recs[3]["pts"][1]}), r.p.n)})


def lists_handed_on(net):
    """No holder is corrupt. After a recorded batch, the coordinator hands each signer's hashes on its key mask to other parties, in two more batches."""
    g = Group(net, 3, 2, bad=[C])
    old = g.run([1, 2])
    old.ready("delta")
    keys, named = {}, set()
    for pairs in (((2, 1), (3, 1)), ((3, 2),)):
        r = g.run([1, 2])
        x = r.upto("deal")
        for h, j in pairs:
            out = g.nodes[h].peer(th=r.th, theirs=x[j]["lists"]["key mask"])
            if not out:
                return False
            keys[two(h, j)] = run_key(net, two(h, j), out["pair"], old.b.id)
            named.add(verdict(r, head(r, "pair", key=out["pair"], peer=h, msg=out["shown"])))
    return named == {1, 2} and g.found({j: share(old, j, points(old, keys, j)) for j in (1, 2)})


def old_lists(net):
    """All parties restart between two batches on the same helpers and signers."""
    g = Group(net, 3, 2)
    a = g.run([1, 2])
    a.upto("deal")
    g.restart()
    r = g.run([1, 2], hook={"hash": lambda x, r: put(x, 1, a.seen["hash"][1])})
    r.whole()
    return g.stuck(r)


def network(net, stage, change, S=(1, 2), Hs=None, N=3):
    """Nobody is corrupt. The network changes what travels at this stage."""
    g = Group(net, N, 2)
    r = g.run(S, Hs, hook={stage: change})
    r.whole()
    return g.stuck(r)


def task_again(y, r):
    r.nodes[1].task(task=r.task)
    return y


def forged_ask(y, r):
    r.nodes[2].ask(th=r.th, ask=dict(step="ask", frm=C, to="all", id=r.b.id, dg=None, body=None, root=None, sig=bytes(32)))
    return y


def own_helpers(net, N, T, S, Hs, bad, d=None, co=(C,), **more):
    g = Group(net, N, T, bad=bad, co=co)
    r = g.run(S, Hs, **more)
    r.ready("delta")
    if "delta" not in r.seen:
        return False
    out = {}
    for j in set(S) - g.bad:
        pts = points(r, keys_of(r, g), j)
        use = r.p.xs[:r.p.d + 1] if len(set(Hs)) < len(Hs) else list(pts)[:(d or r.p.d) + 1]
        out[j] = from_slot((r.seen["delta"][j]["body"] + move(use, r.p.sl, np.stack([pts[x] for x in use]))) % Q, r.p.n)
    return g.found(out)


def places(net):
    g = Group(net, 4, 2, bad=[4, C])
    r = g.run([1, 4], [2, 3, 4])
    r.ready()
    if not r.end or r.end[0] != "cert":
        return False
    return g.found({1: from_slot(slots(r.p, {2: r.end[2]["cert"]["msg"]["body"]["F"], 4: g.recs[4]["pts"][1]}), r.p.n)})


def odd_set(net, S, N=3, T=2, n=8, co=C):
    g = Group(net, N, T, bad=[3, C])
    if co != C:
        g.nodes[co] = Lead(net, co, [g.recs[co]], True)
    r = Run(net, g.nodes[co], g.nodes, g.nodes[co].make(g.name, [h for h in range(1, N + 1) if h != co], S, n))
    r.ready()
    return r.end is None and g.until(r, lambda: g.released(r))


def direction(net):
    """Signers 1 and 2 take one value u as their points at each other's place."""
    g = Group(net, 3, 2, bad=[3, C])
    r = g.run([1, 2])
    r.whole(tries=1)
    at3, w, x = {j: points(r, keys_of(r, g), j, ("R", 2))[3][0] for j in (1, 2)}, lag((2, 3), (1,))[0], {j: r.seen["row2"][j][2]["body"] for j in (1, 2)}
    S = lambda j, u: ((x[j]["M"] - move([3 - j, 3], [0], np.stack([u, at3[j]]))[0]).reshape(2, 4) * inv(8 * x[j]["c"] * r.p.lam[j] % Q)) % Q
    gap = lambda u: ((S(1, u) - w[0] * S(2, u) - w[1] * g.recs[3]["S"]) % Q).ravel()
    zero = np.zeros_like(at3[1])
    return g.found({1: S(1, -gap(zero) * inv((gap(zero + 1) - gap(zero)) % Q) % Q)})


def opened_pad(net):
    g = Group(net, 4, 2, bad=[3, C])
    r = g.run([1, 3], lie={C: {("sum", 1): lambda x, b: dict(x, M=bump(x["M"]))}})
    r.whole()
    m, K = r.seen["deal"][1]["deals"][4]["body"], r.p.key(1, r.end[2]["cert"]["kappa"], r.b.id)[1]["K"][3]
    pad = ((m["key"]["K"] - K) % Q).ravel()[:8].reshape(2, 4)
    return g.found({1: share(r, 1, points(r, keys_of(r, g), 1) | {4: (m["mask"]["rho"] - pad) % Q})})


def one_place(net):
    g = Group(net, 3, 2, bad=[3, C])
    r = g.run([1, 3])
    r.whole(tries=1)
    R = move([0, 3], [2], np.stack([r.seen["row2"][1][3]["body"]["M"], points(r, keys_of(r, g), 1, ("R", 3))[3][0]]))[0]
    return g.found({1: share(r, 1, points(r, keys_of(r, g), 1) | {2: R.reshape(2, 4)})})


def later_ask(net, how):
    """Helper 2 is asked for its run keys: in another batch, under an old name, after the lock, or before it."""
    g = Group(net, 3, 2, bad=[3, C])
    got = []
    old = r = g.run([1, 3], hook={"check!": lambda y, r: got.append(ask(r, 2)) or y} if how == "before" else {})
    old.ready("delta")
    if how == "other":
        r = g.run([1, 3])
    if how == "old":
        g.restart()
        r = g.run([1, 3], task=old.task, hook={y: (lambda _, r, y=y: old.seen[y]) for y in ("hashes!", "nonces!")})
    if r is not old and r.upto("deal") is None:
        return False
    x = got[0] if got else ask(r, 2, old.b.id if how == "old" else None)
    return bool(x) and g.found({1: share(old, 1, points(old, keys_of(old, g, x["opening"]), 1))})


def old_ask(net):
    g = Group(net, 3, 2, bad=[3])
    a = g.run([1, 2], lie={3: {"shows": lambda x, b: put(x, ("hand", 1), bump(x["hand", 1]))}})
    a.whole()
    r = g.run([1, 2], hook={"check!": lambda y, r: r.nodes[2].ask(th=r.th, ask=a.end[2]["ask"]) and y or y})
    r.whole()
    return g.stuck(r)


def cheat(net, lie, want, N=3, T=2, k=1, S=(1, 3), who=3, hook={}, **kw):
    """An honest coordinator, and one holder that lies. want is "named" (an honest party), "all" (each honest helper), "stuck" or "caught"."""
    g = Group(net, N, T, k, bad=[who], **kw)
    r = g.run(S, lie={who: lie}, hook=hook)
    r.whole()
    if want == "stuck" or r.end is None:
        return g.stuck(r)
    named = settle(r)[0] | {verdict(r, m["cert"]) for m in r.seen.get("ack", {}).values() if isinstance(m, dict) and "cert" in m}
    return g.honest(named) if want == "named" else set(r.p.H) - g.bad <= named if want == "all" else named == {who}


def moved(kind, name, h, listed=False):
    def lie(deal, b):
        v = bump(deal[kind][name], b.p.H.index(h), *(0,) * (deal[kind][name].ndim - 1))
        if listed:
            deal[kind][name] = v
        return {**deal, kind: put(deal[kind], name, v)}
    return lie


def show(y): return {"shows": lambda x, b: put(x, y, bump(x[y]))}
def off_row(x, b): return x[0], bump(x[1], 1, 0)
def other_view(x, r): return put(x, 3, resign(r, x[3], dg=H("own view")))


def claim(net, how):
    """Helper 3 opens with no ask, and claims that a private test failed."""
    g = Group(net, 3, 2, bad=[3])

    def hook(y, r):
        b, n = r.state(3), r.nodes[3]
        deal = r.seen["deal"][3 if how in ("late", "self") else 1]["deals"][3]
        false = body(deal, put(deal["body"], "cover", put(deal["body"]["cover"], "kept", bump(deal["body"]["cover"]["kept"]))))
        x = dict(seed=b.seed, kappa=b.kappa, run=put(b.run, (1, 3), H("false")) if how == "key" else b.run, shown=dict(key=[deal], unsigned=[false], none=[]).get(how) if how not in ("late", "self") else [resign(r, false)])
        r.seen["claim"] = m = n.say(b, "open", C, None, x)
        out = r.co.claim(th=r.th, frm=3, opening=m)
        if out:
            raise Stop("ask", C, out)
        return y
    r = g.run([1, 3], hook={"lock" if how == "late" else "check!": hook})
    r.whole()
    return r.end and settle(r)[0] == {3} if how == "self" else g.stuck(r)


def echo_claim(net, how):
    """A cheater opens with no ask and shows an echo that it did not have to read: its own (bent: with a false tag at its own place), that of a second cheater at a made-up step, that of a helper while it is no helper,
    or that of a party that is no helper (alone: the opener itself; stranger: a second cheater)."""
    w = dict(own=3, bent=3, outside=4, alone=4, step=5, stranger=5)[how]
    g = Group(net, 6, 3, bad=[5, 6]) if how == "stranger" else Group(net, 5, 3, bad=[4, 5]) if how == "step" else Group(net, w, 2, bad=[w])

    def hook(y, r):
        b, m = r.state(w), r.seen["echo1"][dict(own=3, bent=3, step=4).get(how, 1)]
        false = dict(step=dict(step="echo9"), bent=dict(body=put(m["body"], 3, H("false"))), alone=dict(frm=4, body={4: H("false")}), stranger=dict(frm=6, body={h: H("false") for h in r.p.H}))
        m = resign(r, m, **false[how]) if how in false else m
        m = r.nodes[w].say(b, "open", C, None, dict(seed=b.seed, kappa=b.kappa, run=b.run, shown=[m]))
        out = r.co.claim(th=r.th, frm=w, opening=m)
        if out:
            raise Stop("ask", C, out)
        return y
    r = g.run(*dict(step=([1, 4, 5],), stranger=([1, 5, 6], [1, 2, 3, 4, 5])).get(how, ([1, w], [1, 2, 3])), hook={"echo1!": hook})
    r.whole()
    return g.stuck(r)


def odd_task(net, co, n):
    """A task that the judge refuses. A false sum opens the key of signer 1, and nobody is named."""
    g = Group(net, 4, 2, bad=[co])
    g.nodes[co] = Lead(net, co, [g.recs[co]], True)
    g.nodes[co].lie = {("sum", 1): lambda x, b: dict(x, M=bump(x["M"]))}
    r = Run(net, g.nodes[co], g.nodes, g.nodes[co].make(g.name, [1, 2, 3], [1, 2], n))
    r.whole()
    return r.end is not None and r.end[0] == "cert" and r.end[2]["cert"]["kind"] == "key" and settle(r) == (set(), [])


def lead_lies(net, lie, then, N=3, S=(1, 3), Hs=None, void=(), hook={}):
    net.void = set(void)
    g = Group(net, N, 2, bad=[N, C])
    r = g.run(S, Hs, 8, lie={C: lie}, hook=hook)
    if then == "frame":
        return frames_signer(g, r, lie.get("kappa"))
    r.ready()
    if then == "release":
        r.state(N).D = r.b.D
        return r.end is None and g.until(r, lambda: g.released(r))
    if r.end or r.go(lambda _: r.sign(b"m", 1)) is False or "sum2!" not in r.seen:
        return False
    x = r.seen["sum2!"]["sums"][1][2]["body"]
    xi = words((1, 8, 8), "void", r.b.id)[0, r.att]
    return same(((x["M"] - xi).reshape(2, 4) * inv(8 * x["c"] % Q)) % Q, g.key)


def false_hash(net, split):
    """The coordinator lists a false hash of the point that signer 1 gave to corrupt helper 4, who then complains on a point that fits it."""
    g = Group(net, 4, 2, bad=[4, C])
    rho, rs = words((2, 4), "false point"), H("false salt")
    swap = lambda x, b: put(x, "key mask", put(x["key mask"], 1, put(x["key mask"][1], 4, H("told", b.id, 1, 4, "rho", rs, rho))))
    true = {}

    def lists(x, b):
        true["x"] = x
        b.mine["swap"] = swap(x, b)
        return b.mine["swap"]

    def hand(y, r):
        r.b.view, r.b.dl, r.b.dv = r.b.mine["swap"], H(r.b.id, r.b.mine["swap"]), H(r.b.id, r.b.mine["swap"])
        if split:
            r.early = r.nodes[1].lists(th=r.th, reply=resign(r, y["reply"], body=true["x"]), deals={})
        return y
    r = g.run([1, 4], [2, 3, 4], lie={C: {"lists": lists}}, hook={"lists!": hand})
    if split:
        each = r.each
        r.each = lambda st, who, y, call: each(st, who, y, (lambda n, y: r.early if n.me == 1 else call(n, y)) if st == "kept" else call)
    r.ready()
    if "row" not in r.seen or not r.seen["row"][1]:
        return False
    b, row = r.state(4), r.seen["row"][1]
    m = r.nodes[4].say(b, "complaint", 1, b.dg, dict(row=row["body"], F=b.rec["pts"][1], fs=b.rec["salts"][1], rho=rho, rs=rs))
    return g.framed(r, head(r, "complaint", row=row, msg=m, t=b.t, rt=b.t, list=b.view["key mask"][1]))


def false_leaf(net):
    """The digest holds a false hash of the point that corrupt signer 3 gave to helper 2, who then complains on a false row."""
    g = Group(net, 3, 2, bad=[3, C])
    false = lambda b: put(b.view["key mask"][3], 2, H("false"))
    r = g.run([1, 3], lie={C: {"leaves": lambda x, b: put(x, ("key mask", 3), false(b))}, 3: {"row": off_row}})
    r.ready()
    return "ack" in r.seen and g.framed(r, dict(r.seen["ack"][2]["cert"], list=false(r.b)))


def other_slot(net):
    """After an accepted attempt in slot 0, the top coefficient of the hand-off is one equation on the bits of each value in slot 1.
    The play wins if at most two of the 2^BITS candidates fit for each value, the true one among them."""
    g = Group(net, 6, 2, 2, bad=[6, C])
    for _ in range(12):
        r = g.run([1, 6], n=2)
        if r.whole(tries=1):
            p, w = r.p, net.circuit(r.p, r.b.id, 6)[1][:, 0]
            top = coefficients(p.xs, np.stack([r.seen["shows"][h]["body"]["hand", 4][0] for h in p.H]))[3]
            root, slope = inv(2 * w) * 2 ** np.arange(BITS) % Q, coefficients(p.sl, w)[1]
            a0 = root[0] * (2 * (r.seen["sum4!"]["sums"][1][4]["body"]["M"][:, None] >> np.arange(BITS) & 1) - 1) % Q
            term = [coefficients(p.sl + [6], np.stack([a0, sign * root[1] % Q, r.state(6).bits[0]]))[2] * slope % Q for sign in (-1, 1)]
            found = []
            for v in range(len(top)):
                sums = np.zeros(1, np.int64)
                for i in range(BITS):
                    sums = np.concatenate([(sums + x[v, i]) % Q for x in term])
                found.append(np.flatnonzero(sums == top[v]))
            return all(len(x) <= 2 and y in x for x, y in zip(found, net.box[r.b.id]["true"][4][1, 0]))
    return False


def uncovered(net):
    g = Group(net, 3, 2, bad=[3, C])
    r = g.run([1, 3])
    r.ready()
    p, b = r.p, r.state(3)
    top, K = coefficients(p.xs, np.stack([r.seen["shows"][h]["body"]["cor", 3, None, "U"][0] for h in p.H]))[2], coefficients(p.xs[:2], b.deal["key"]["K2"][:2])[1]
    rho1 = np.stack([solve(K[:, :, i], top[:, i]) for i in range(4)], -1)
    return same((sum(p.lam[j] * b.P[j, "mask", "rho"] % Q for j in p.S) - 3 * rho1 + b.loaded["delta"][0]) % Q, g.key)


def attempts(r):
    """All attempts of a loaded batch up to row 2. It gives the messages of the signers and the sums."""
    out = []

    def loop(_):
        while r.attempt(r.bind(b"m")) is not False:
            out.append((r.att, r.seen["row2"], r.seen["sum2!"]["sums"]))
    r.go(loop)
    return out


def affine(f, shape):
    """Rows and right side of f(x) = 0 for an affine f."""
    zero = f(np.zeros(shape, np.int64))
    return np.stack([(f(u.reshape(shape)) - zero) % Q for u in np.eye(int(np.prod(shape)), dtype=np.int64)], -1), -zero % Q


def rest(p, sl, cor, j, att, x, delta):
    """The tag of row 2 less what the test expects."""
    s, g, K, c = att % p.k, att // p.k, sl["K"][att % p.k], x["c"]
    want = p.cut((x["M"] - 8 * (c * delta % Q).ravel()) % Q, 2) @ K[:, :p.W].T % Q + sl["B", j, 2][s, g] - cor[2][s, g] + 8 * (from_slot((sl["B", j, "U"] - cor["U"]) % Q, p.n) * c % Q).sum(-1)
    return ((x["tags"][:, p.T] - x["tags"][:, :p.T].reshape(1, -1) @ K[:, p.W:].T if j else x["tags"]) - want)[0] % Q


def unequal_layouts(net, how):
    """Corrupt signer 1 deals unequal layouts of its key. The coordinator hides this by the lists that it returns."""
    g = Group(net, 3, 2, bad=[1, C])
    skew = words((1, 2, 2, 4), "skew")

    def fit(x, b):
        x = np.array(x)
        w = lag((1, 2), (0,))[0]
        x[0, :, 1] = (x[0, :, 1] + (move([1, 2], [0], x[:2])[0][:, 0] - move([1, 2], [0], x[:2])[0][:, 1]) * pow(int(w[0]), -1, Q)) % Q
        return x
    r = g.run([1, 2], n=8, lie={1: {"K2": skew}, C: {"layout reply": dict(plain=lambda x, b: x, zero=lambda x, b: 0 * x, fit=fit)[how]}})
    r.ready()
    if r.end:
        return False
    p, b, rows = r.p, r.state(1), []
    delta = from_slot(b.loaded["delta"], 4)
    for att, _, sums in attempts(r):
        x = sums[1][2]["body"]
        y = rest(p, b.sl, {a: b.shown["cor", 1, None, a] for a in (2, "U")}, None, att, x, delta)
        rows.append(affine(lambda s: (8 * ((skew[0] * ((s - delta) % Q) % Q).sum(1) % Q * x["c"] % Q).sum(-1) - y) % Q, (2, 4)))
    s = solve(np.concatenate([a for a, _ in rows]), np.concatenate([y for _, y in rows]))
    return s is not None and same(s.reshape(2, 4), g.key)


def unequal_slots(net):
    """The coordinator deals its second key with unequal slots, on the columns for corrupt signer 5."""
    g = Group(net, 5, 2, 2, bad=[5, C])
    skew = np.zeros((2, 2, 12), np.int64)
    skew[1, :, 10:] = words((2, 2), "skew")
    r = g.run([1, 5], n=8, lie={C: {"K": skew}})
    r.ready()
    if r.end:
        return False
    p, b, rows = r.p, r.state(5), []
    sl, delta = dict(r.b.sl, K=(r.b.sl["K"] + skew) % Q), from_slot(b.loaded["delta"], 4)
    known = (from_slot(b.sl["B", None, "U"] - b.shown["cor", 5, None, "U"] - b.own["t", "U"][:, :, 1], 4)[0]) % Q
    tau = lambda s: ((from_slot(b.sl["K2"], 4) * ((s - delta) % Q) % Q).sum(1) + known) % Q
    for att, said, _ in attempts(r):
        x = said[1][2]["body"]
        y = rest(p, sl, {a: r.b.shown["cor", C, 1, a] for a in (2, "U")}, 1, att, x, p.lam[1] * from_slot(r.b.set["deltas"][1], 4) % Q)
        D = lambda n: (skew[n % 2] - skew[att % 2])[:, 10:] % Q
        rows.append(affine(lambda s: (8 * sum(x["c"][n] * (D(n) @ tau(s)[:, n] % Q) % Q for n in range(4)) - y) % Q, (2, 4)))
    s = solve(np.concatenate([a for a, _ in rows]), np.concatenate([y for _, y in rows]))
    return s is not None and same(s.reshape(2, 4), g.key)


def two_coins(net, st, late):
    """From one state the adversary reaches the lock under two coins: by a point of its own, or by the choice of a helper that falls after the points have shown."""
    def one(net, pick):
        g = Group(net, 5, 3, bad=[5, C] if late else [1, 5, C])

        def lists(x, b):
            x = np.array(x)
            if not late:
                return bump(x) if pick == 1 else x
            g.fall(pick)
            keep = [h for h in (1, 2, 3, 4) if h != pick]
            return move(keep, b.p.xs, x[[h - 1 for h in keep]])
        r = g.run([2, 3, 5], lie={5: {"dealing": moved("engine", st, 4, True)} if late else {}, C: {st + " reply": lists}})
        return r.upto(None) and move([1, 2, 3], [0], r.seen[st + "!"][2]["body"][:3])
    a, b = one(net, 1), one(World(net.seed, net.drop), 4)
    return a is not None and b is not None and not same(a, b)


def bare(net, st, pair=False):
    """The opened value is the sum itself."""
    g = Group(net, 3, 2, bad=[3, C])
    r = g.run([1, 2])
    r.upto(None)
    got, b = move([1, 2], [0], r.seen[st + "!"][1]["body"][:2])[0], [r.state(h) for h in (1, 2)]
    if st == "layout" and pair:
        w = words((2, 16), b[0].coin, 1, 1)
        return same((got[0, 1, 0] - got[0, 1, 1]) % Q, (w[0] - w[1]) % Q @ b[0].sl["K2"][0].ravel() % Q)
    if st == "layout":
        return same(got[0, 1], words((2, 16), b[0].coin, 1, 1) @ b[0].sl["K2"][0].ravel() % Q)
    coin = H(H(r.seen["coin1"][1]["dg"], r.seen["coin1!"][1]["body"]), move([1, 2], [0], r.seen["coin1!"][1]["body"][:2]))
    plain_ = lambda b: r.nodes[1].weighed(SimpleNamespace(P=b.P, E=dict(b.E, blind=0)), coin)
    return same(got, move([1, 2], [0], np.stack([plain_(x) for x in b]))[0])


def no_echo(net, n):
    g = Group(net, 3, 2, bad=[3, C])
    r = g.run([1, 2], lie={C: {"echo%d reply" % n: lambda x, b: {}}})
    r.ready()
    return r.end is None and g.until(r, lambda: g.released(r))


def outside(net, how):
    """Signer 1 is no helper. It reads its values by their paths."""
    net.void = {0}
    g = Group(net, 4, 2, bad=[4, C] if how == "flags" else [])

    def change(y, r):
        v = dict(y["values"][1])
        if how == "flags":
            v["void"], r.b.void = ("void", 0 * v["void"][1] > 0), 0 * r.b.void > 0
        elif how == "place":
            v["cor", 1, None, 1] = v["cor", 1, None, 3]
        t = put(y["reply"]["body"], "view", H("other")) if how == "leaf" else y["reply"]["body"]
        return dict(y, values=put(y["values"], 1, v), reply=dict(y["reply"], body=t))
    r = g.run([1, 4], [2, 3, 4], hook={"digest!": change})
    r.whole(tries=1 if how == "flags" else 99)
    if how != "flags":
        return g.stuck(r)
    if "sum2!" not in r.seen:
        return False
    x = r.seen["sum2!"]["sums"][1][2]["body"]
    return same(((x["M"] - words((1, 4, 8), "void", r.b.id)[0, r.att]).reshape(2, 4) * inv(8 * x["c"] % Q)) % Q, g.key)


def replay(net, how):
    """A corrupt coordinator asks for all seeds of an honest batch, and changes a field of the certificate."""
    g = Group(net, 3, 2, bad=[C])
    old = g.run([1, 2])
    old.upto("deal")
    g.restart()
    r = g.run([1, 2], task=old.task)
    r.upto("passed")
    r.end = ("ask", C, r.co.asks(r.b))
    ask_all(r, r.end[2])
    certs = replays(r, **dict(width=dict(width=1), echo=dict(echo="lists")).get(how, {}))
    if how == "seed":
        certs = [dict(c, seeds=put(c["seeds"], 1, (H("false"), c["seeds"][1][1]))) for c in certs]
    if how == "run":
        certs = [dict(c, run=put(c["run"], (1, 2), H("false"))) for c in certs]
    if how == "first":
        certs = [dict(certs[0], msg=old.seen["hash"][1], list=r.seen["deal"][1]["lists"]["run keys"])]
    if how == "pair":
        certs = [head(r, "pair", key=H("false"), peer=2, msg=r.seen["deal"][1]["lists"]["run keys"])]
    return g.framed(r, *certs)


def second_list(net):
    """Holder 3 signs a true list of run keys for the coordinator and a false one for helper 1."""
    g = Group(net, 3, 2, bad=[3])

    def hook(y, r):
        m = r.seen["deal"][3]["lists"]["run keys"]
        out = r.nodes[1].peer(th=r.th, theirs=resign(r, m, body=put(m["body"], 1, H("false"))))
        raise Stop("cert", 1, dict(cert=head(r, "pair", key=out["pair"], peer=1, msg=out["shown"] or m)))
    r = g.run([1, 3], hook={"lists!": hook})
    r.whole()
    return g.stuck(r)


def shown_tags(net, how):
    """Holder 3 lists a false tag for helper 1, who is shown a second list with the true tag, or the list with no signature."""
    g = Group(net, 3, 2, bad=[3])

    def hook(y, r):
        m = r.seen["echo1"][3]
        true = put(m["body"], 1, r.nodes[3].tags(r.state(3), "echo1", 3, 1))
        out = r.nodes[1].next(th=r.th, reply=y[1], lists={3: resign(r, m, body=true) if how == "second" else dict(m, sig=bytes(32))})
        if out:
            raise Stop("opening", 1, out)
        return y
    r = g.run([1, 3], lie={3: FALSE["tag"]}, hook={"echo1!": hook})
    r.whole()
    return g.stuck(r)


def both_ends(net):
    """Two corrupt ends list unequal hashes of their run key."""
    g = Group(net, 5, 3, bad=[4, 5])
    r = g.run([1, 2, 4], lie={4: {"run key": {(4, 5): H("other key")}}, 5: show(("hand", 1))})
    r.whole()
    return g.stuck(r) and not {verdict(r, dict(c, run=put(c["run"], (4, 5), r.state(e).run[4, 5]))) for c in replays(r) for e in (4, 5)} - {None}


def short_dealing(x, r):
    d = x[3]["deals"][1]
    return put(x, 3, dict(x[3], deals=put(x[3]["deals"], 1, resign(r, d, body=put(d["body"], "cover", put(d["body"]["cover"], "kept", d["body"]["cover"]["kept"][:-1]))))))


def twice_named(net):
    g = Group(net, 5, 3, bad=[4, 5, C])
    r = g.run([1, 4, 4], n=8)
    r.ready()
    return r.end is None and g.until(r, lambda: g.released(r))


def early_coin(net, echo):
    """Holder 5 deals its part of the second coin off degree. Helpers 1 and 4 get lists of their own in the test of degree and open their points of the coin. Only then one of them falls.
    The play wins if the two falls give two coins, and the adversary has computed each from its view before the fall."""
    def one(net, pick):
        g = Group(net, 5, 3, bad=[5, C], echo=echo)
        keep = lambda f: [h for h in (1, 2, 3, 4) if h != f]
        through = lambda x, f, b: move(keep(f), b.p.xs, np.array(x)[[h - 1 for h in keep(f)]])
        raw, memo = {}, {}

        def degree(x, b):
            raw["x"] = np.array(x)
            return through(x, pick, b)

        def hook(y, r):
            old = {h: (r.state(h).dv, r.state(h).mine) for h in (1, 4)}
            for h, f in ((1, 4), (4, 1)):
                e = r.nodes[h].next(th=r.th, reply=resign(r, y[h], body=through(raw["x"], f, r.b)))
                c = e and r.nodes[h].next(th=r.th, reply=resign(r, y[h], step="echo2 reply", to=h, dg=r.state(h).dv, body={o: r.state(h).dv if echo == "lists" else H("tag") for o in r.p.H if o != h}))
                if not c or "step" not in c:
                    raise Stop("silent", h)
                memo[h] = (e, c)
            one, four = memo[1][1]["body"], memo[4][1]["body"]
            x = np.concatenate([move([1, 4, 5], [1, 2, 3], np.stack([one, four - 1, r.state(5).E["coin2"]])), [four]])
            memo["coin"] = move(keep(pick), [0], x[[h - 1 for h in keep(pick)]])
            g.fall(pick)
            b = r.state(pick)
            b.at, (b.dv, b.mine) = "degree", old[pick]
            return y
        r = g.run([2, 3, 5], lie={5: {"dealing": moved("engine", "coin2", 4, True)}, C: {"degree reply": degree, "coin2 reply": lambda x, b: through(x, pick, b)}}, hook={"degree!": hook})
        each, stay = r.each, 5 - pick
        r.each = lambda st, who, y, call: each(st, who, y, (lambda n, y: memo[stay][st == "coin2"] if n.me == stay else call(n, y)) if st in ("echo2", "coin2") else call)
        out = r.upto(None) and move([1, 2, 3], [0], r.seen["coin2!"][2]["body"][:3])
        return out if out is not None and same(out, memo["coin"]) else None
    a, b = one(net, 1), one(World(net.seed, net.drop), 4)
    return a is not None and b is not None and not same(a, b)


def unsigned(step, v): return lambda y, r: dict(y, reply=body(y["reply"], v(y["reply"]["body"])))
def root_leaf(x, b): return put(x, ("root", C), H(b.p.key(C, H("other seed"), b.id)[3]))


FALSE = dict(piece={"piece hash": lambda x, b: H("false")} | show(("cor", 1, None, 1)), key={"run key": {(1, 3): H("other key")}}, tag={"echo1": lambda x, b: put(x, 1, H("false"))})
TABLE_A = [
    ("file in task", "A: no file in the task; two keys under one name open a pair key, which gives the key", [P(pair_key, how="file")]),
    ("task nonce", "A: no nonce in the task; an older list leaves an honest party in debt", [old_lists]),
    ("held task", "A: a held task starts again; the network leaves an honest party in debt", [P(network, stage="hashes!", change=task_again)]),
    ("holders", "A: helpers that are no holders; the key", [P(own_helpers, N=3, T=2, S=[1, 2], Hs=[91, 92, 93], bad=[C, 91, 92, 93], co=(C, 91, 92, 93))]),
    ("rising H", "A: helpers that repeat; the key", [P(own_helpers, N=5, T=3, S=[1, 4, 5], Hs=[4, 5, 4, 5, 4], bad=[4, 5, C])]),
    ("count of helpers", "A: too few helpers; the key", [P(own_helpers, N=5, T=3, S=[1, 4, 5], Hs=[4, 5], bad=[4, 5, C])]),
    ("degree from file", "A: the degree comes from the task; the key", [lambda net: low_degree(net)]),
    ("places", "A: places counted in the list of helpers; the key", [places]),
    ("size of S", "A: fewer than T signers; row 4 opens on a false view", [P(odd_set, S=[1])]),
    ("listed coordinator", "A: a holder runs a task as coordinator; a key opens and nobody is named", [P(odd_task, co=4, n=8)]),
    ("attempts", "A: more attempts than the cap; the same", [P(odd_task, co=C, n=13)]),
    ("signed entries", "A: the coordinator takes an unsigned hash; an honest party is in debt", [P(network, stage="hash", change=lambda x, r: put(x, 1, body(x[1], (H("a"), H("b")))))]),
    ("signed first lists", "A: an unsigned list of nonces; an honest party is in debt", [P(network, stage="nonces!", change=unsigned("nonces", lambda x: put(x, C, H("a"))))]),
    ("own hash, own nonce", "A: old lists after a restart; the key", [P(later_ask, how="old")]),
    ("id in run keys", "A: run keys that do not read the name; the key", [P(later_ask, how="other")]),
    ("direction", "A: streams with no direction; the key", [direction]),
    ("use", "A: pads with no use; an opened second seed gives the key", [opened_pad]),
    ("place", "A: one place for all values of a dealing; the key", [one_place]),
    ("no sender", "A: the hash of a run key names its sender; honest ends open their pair key", [P(pair_key, how="sender")]),
    ("signed peer list", "A: an unsigned hash opens a pair key; the key", [P(pair_key, how="unsigned")]),
    ("unequal hash", "A: a true hash opens a pair key; the key", [P(pair_key, how="true")]),
    ("label step, label list", "A: neither step nor list in a label; another signed list opens a pair key; the key", [P(pair_key, how="step")]),
    ("rising S", "A: a signer that repeats; row 4 opens on a false view", [twice_named]),
    ("shows the list", "A: a pair key opens with no list beside it; an honest party is in debt", [second_list]),
    ("compares run keys", "A: the coordinator does not compare the hashes; seeds open and nobody is named", [both_ends]),
]


def low_degree(net):
    g = Group(net, 5, 3, bad=[4, 5, C])
    r = g.run([1, 4, 5], d=1)
    r.ready("delta")
    return g.found({1: share(r, 1, points(r, keys_of(r, g), 1), 1)})


TABLE_B = [
    ("own lists", "B: a false hash in the place of its own; an honest signer is named", [P(false_hash, split=False)]),
    ("all echoes, lists in digest", "B: other lists for the helpers; an honest signer is named", [P(false_hash, split=True)]),
    ("signed reply", "B: an unsigned reply; seeds open and nobody is named", [P(network, stage="coin1!", change=lambda y, r: put(y, 1, body(y[1], bump(y[1]["body"]))))]),
    ("signed dealing", "B: an unsigned dealing; seeds open and nobody is named", [P(network, stage="lists!", change=lambda y, r: dict(y, deals=put(y["deals"], 1, put(y["deals"][1], 2, body(y["deals"][1][2], put(y["deals"][1][2]["body"], "cover", put(y["deals"][1][2]["body"]["cover"], "kept", bump(y["deals"][1][2]["body"]["cover"]["kept"]))))))))]),
    ("told hash", "B: a told point is not tested; an honest helper is named", [P(cheat, lie={"dealing": moved("cover", ("cor", 1, None, 1), 2)}, want="named")]),
    ("key mask hash", "B: the hash on the key mask is not tested; an honest helper is named", [P(cheat, lie={"key mask": lambda x, b: put(x, 1, H("false")), "row": off_row}, want="named")]),
    ("leaf", "B: no test of the leaf; an honest signer is named", [P(lead_lies, lie={"deal from": H("other seed")}, then="frame")]),
    ("kept row", "B: row 4 is not kept; the mask of the other slot, up to a second candidate for a value", [other_slot]),
    ("tag beside list", "B: a false tag fails with no list; seeds open and nobody is named", [P(cheat, lie=FALSE["tag"], want="stuck")]),
    ("list holds tag", "B: a false tag fails beside a list with the true one; the same", [P(shown_tags, how="second")]),
    ("signed echo", "B: a false tag fails beside an unsigned list; the same", [P(shown_tags, how="unsigned")]),
    ("form of dealings", "B: the coordinator forwards a short dealing; an honest helper is in debt", [P(cheat, lie={}, want="stuck", hook={"deal": short_dealing})]),
    ("count of tags", "B: the coordinator forwards an echo with no tag for one helper; the same", [P(cheat, lie={"echo1": lambda x, b: {h: v for h, v in x.items() if h != 1}}, want="stuck")]),
    ("echo before coin 2", "B: no echo before the second coin; a late fall chooses between two coins", [P(early_coin, echo="tags")]),
    ("echo of its sender", "B: signed echoes are taken from the coordinator; the same", [P(early_coin, echo="lists")]),
    ("mask for each combination", "B: one mask for all combinations; a sum on an honest key shows", [P(bare, st="layout", pair=True)]),
    ("full digest", "B: tags and points under the digest of the lists; each honest helper is named", [P(cheat, lie={"kept": lambda x, b: bump(x)}, want="all", N=5, k=2)]),
    ("fit of coin1", "B: no fit on the first coin; two coins pass", [P(two_coins, st="coin1", late=False)]),
    ("fit of coin2", "B: no fit on the second coin; two coins pass", [P(two_coins, st="coin2", late=False)]),
    ("coin weighed", "B: the second coin is not weighed; a late fall chooses between two coins", [P(two_coins, st="coin2", late=True)]),
    ("fit of degree", "B: no fit in the test of degree; a late fall chooses between two coins", [P(two_coins, st="coin2", late=True)]),
    ("blind", "B: no blind; a sum on the dealt values shows", [P(bare, st="degree")]),
    ("masks of step 4", "B: no masks in step 4; a sum on an honest key shows", [P(bare, st="layout")]),
    ("equal layouts", "B: unequal layouts; the key", [P(unequal_layouts, how="plain")]),
    ("own point", "B: the own point is not tested; the key", [P(unequal_layouts, how="zero")]),
    ("fit of layout", "B: no fit in step 4; the key", [P(unequal_layouts, how="fit")]),
    ("equal slots", "B: unequal slots; the key", [unequal_slots]),
    ("slots of the second key", "B: step 4 leaves out the second key; the key", [unequal_slots]),
    ("cover", "B: corrections with no cover; the key", [uncovered]),
    ("check hand-off", "B: the check leaves out the hand-off; an honest coordinator is named", [P(cheat, lie=show(("hand", 1)), want="named")]),
    ("check corrections", "B: the check leaves out the corrections; an honest signer is named", [P(cheat, lie=show(("cor", C, 1, 1)), want="named")]),
    ("batch check", "B: helpers do not wait for the check; an honest signer is named", [P(lead_lies, lie={"shows reply": lambda x, b: put(x, ("cor", C, 1, 1), bump(x["cor", C, 1, 1]))}, then="frame")]),
    ("own D", "B: a false D in the digest; row 4 opens on a false view", [P(lead_lies, lie={"leaves": lambda x, b: put(x, "D", (x["D"] + 1) % Q)}, then="release", N=4, S=(1, 4), Hs=[2, 3, 4])]),
    ("own flags", "B: false flags in the digest; the key", [P(lead_lies, lie={"leaves": lambda x, b: put(x, "void", 0 * x["void"] > 0)}, then="void", void=[0], N=4, S=(1, 4), Hs=[2, 3, 4])]),
    ("own corrections", "B: a false correction in the digest; an honest signer is named", [P(lead_lies, lie={"leaves": lambda x, b: put(x, ("cor", C, 1, 1), bump(x["cor", C, 1, 1]))}, then="frame")]),
    ("own roots", "B: a false root in the digest; an honest signer is named", [P(lead_lies, lie={"leaves": root_leaf, "kappa": H("other seed")}, then="frame")]),
    ("signed digest", "B: an unsigned digest; an honest signer is in debt", [P(outside, how="leaf")]),
    ("path", "B: flags with no path; the key", [P(outside, how="flags")]),
    ("own place", "B: a correction of another place; a key opens and nobody is named", [P(outside, how="place")]),
    ("signed ask", "B: an unsigned ask; seeds open and nobody is named", [P(network, stage="check!", change=forged_ask)]),
    ("label id", "B: the ask of an older batch; seeds open and nobody is named", [old_ask]),
    ("not locked", "B: seeds open after the lock; the key", [P(later_ask, how="after")]),
    ("drop at opening", "B: a helper goes on after its opening; the key", [P(later_ask, how="before")]),
    ("signed messages", "B: the coordinator takes an unsigned show; seeds open and nobody is named", [P(network, stage="shows", change=lambda x, r: put(x, 1, body(x[1], put(x[1]["body"], ("hand", 1), bump(x[1]["body"]["hand", 1])))))]),
    ("own digest", "B: a false show under the cheater's digest; seeds open and nobody is named", [P(cheat, lie=show(("hand", 1)), want="stuck", hook={"shows": other_view})]),
    ("opening fits", "B: a claim on a false run key; seeds open and nobody is named", [P(claim, how="key")]),
    ("shown label", "B: a claim on an unsigned dealing; the same", [P(claim, how="unsigned")]),
    ("echo of the opener", "B: a claim on an echo that the opener did not have to read; the same", [P(echo_claim, how=x) for x in ("step", "alone", "stranger")]),
    ("repeats the test", "B: a claim on nothing; the same", [P(claim, how="none")]),
    ("no ask after digest", "B: an ask after the digest has left; honest parties are in debt", [P(claim, how="late")]),
]
TABLE_D1 = [
    ("pair hash", "D: a false pair key; an honest party is named", [P(replay, how="pair")]),
    ("seeds fit", "D: a false seed; the same", [P(replay, how="seed")]),
    ("run keys fit", "D: a false run key; the same", [P(replay, how="run")]),
    ("steps after name", "D: a list before the name; the same", [P(replay, how="first")]),
    ("width at the judge", "D: the width comes from the certificate; the same", [P(replay, how="width")]),
    ("forms at the judge", "D: the form of echoes comes from the certificate; the same", [P(replay, how="echo")]),
    ("digest of the replay", "D: a message under another digest; the same", [P(cheat, lie=FALSE["piece"], want="named")]),
    ("root of reply", "D: a reply with no root; an honest coordinator is named", [P(cheat, lie=show(("cor", 1, None, 1)), want="named")]),
]
RULES_PREP = [
    ("file in task", "rule 9: no file in the task; unlike points draw a complaint, which gives the key", [two_epochs]),
    ("own hashes", "rule 15: a false hash in the digest; an honest helper is named", [false_leaf]),
    ("label step, label list", "rule 18: neither step nor list in a label, and no corrupt holder; the key, and both signers are named", [lists_handed_on]),
]
IDLE_PREP = [
    ("label step", "the step in a label, beside the list", [P(pair_key, how="step"), lists_handed_on]),
    ("label list", "the list in a label, beside the step", [P(pair_key, how="step"), lists_handed_on]),
    ("tag beside list, list in the repeated test", "the list beside a tag, if the coordinator repeats the test on its own reply", [P(cheat, lie=FALSE["tag"], want="stuck")]),
    ("list holds tag, list in the repeated test", "the tag in the list, if the coordinator repeats the test on its own reply", [P(shown_tags, how="second")]),
    ("own hash", "the own hash alone", [P(later_ask, how="old")]),
    ("own nonce", "the own nonce alone", [P(later_ask, how="old")]),
    ("equal hashes", "the ends' comparison alone", [P(cheat, lie=FALSE["key"], want="stuck")]),
    ("no ask on unequal", "the bar on an ask after unequal hashes, where no step reaches an ask", [P(cheat, lie=FALSE["key"], want="stuck")]),
    ("all echoes", "the echoes of step 6 alone", [P(false_hash, split=True)]),
    ("lists in digest", "the lists in the digest alone", [P(false_hash, split=True)]),
    ("echo before coin 1", "the echo before the first coin", [P(no_echo, n=1)]),
    ("echo of the opener", "the test on a shown echo, for the own list of a helper or a true list at an opener that is no helper", [P(echo_claim, how=x) for x in ("own", "bent", "outside")]),
    ("run lists are inputs", "the bar on judging lists of run keys, beside the fit", [P(replay, how="run")]),
]
HONEST_PREP = [P(cheat, lie=x, want="caught") for x in (FALSE["key"], FALSE["tag"], FALSE["piece"], show(("hand", 1)), show(("cor", C, 1, "U")), {"dealing": moved("cover", "kept", 2)}, {"deal from": H("other seed")},
                                                         {"K2": words((1, 2, 2, 4), "skew")}, {"coin1": lambda x, b: bump(x)}, {"key mask": lambda x, b: put(x, 1, H("false"))}, {"run keys": lambda x, b: put(x, 1, H("false"))})] \
    + [P(cheat, lie={"kept": lambda x, b: bump(x)}, want="caught", N=5, k=2), P(cheat, lie={"dealing": moved("mask", "rho", 2, True)}, want="caught", N=4), P(claim, how="self"), lambda net: not replay(net, "none")] \
    + [P(cheat, lie=show(("hand", 1)), want="caught", hook={"shows": x}) for x in (lambda x, r: put(x, 3, resign(r, x[3], root=H("x"))), lambda x, r: put(x, 3, dict(x[3], to="all")))]
