"""Parts of certificates_inputs.py: groups, what the adversary computes from its view, and the outcomes of plays."""
from _cert_judge import *

C = 90


class Group:
    """One key with its parties. bad lists the corrupt holders, and C in it makes the coordinator corrupt."""

    def __init__(g, net, N, T, k=1, bad=(), **kw):
        g.net, g.recs, g.bad = net, net.keygen(N, T, k, **kw), set(bad)
        g.file, g.name, g.N, g.T, g.k, g.more = g.recs[1]["file"], g.recs[1]["name"], N, T, k, []
        g.key = net.keys[g.file["pub"]["pk"]]
        g.restart()

    def restart(g): g.nodes = {p: (Lead if p == C else Holder)(g.net, p, [r] + [x.recs[p] for x in g.more], p in g.bad) for p, r in g.recs.items()}

    def run(g, S, Hs=None, n=None, hook={}, use={}, lie={}, task=None, **more):
        for p in g.bad:
            g.nodes[p].lie = lie.get(p, {})
        task = g.nodes[C].own(task) if task else g.nodes[C].make(g.name, Hs or range(1, g.N + 1), S, n or 4 * g.k, **more)
        return Run(g.net, g.nodes[C], g.nodes, task, hook, use or {p: g.name for p in g.nodes})

    def fall(g, p):
        g.bad.add(p)
        g.nodes[p].corrupt = True

    def found(g, shares):
        """True if these shares of honest holders, computed from the view, give the key beside the shares of the corrupt holders."""
        if any(v is None for v in shares.values()):
            return False
        have = {j: g.recs[j]["S"] for j in g.bad if j <= g.N} | shares
        xs = list(have)[-g.T:]
        return len(xs) == g.T and same(move(xs, [0], np.stack([have[j] for j in xs]))[0], g.key)

    def honest(g, names): return any(x is not None and x not in g.bad for x in names)
    def framed(g, r, *certs): return g.honest([verdict(r, c) for c in certs])

    def stuck(g, r):
        """An honest coordinator's batch has stopped, nobody is named and no corrupt party owes a message."""
        if r.end is None:
            return False
        named, owe = settle(r)
        return not named and not set(owe) & g.bad

    def released(g, r):
        """An honest signer sent row 4 on values that are false or fail the public test."""
        box, p = g.net.box[r.b.id], r.p
        for j in set(p.S) - g.bad:
            for att, A in r.state(j).att.items():
                if A["wait"] in ((4,), None) and 3 in A["X"] and any(same(m["step"], ("row", 4)) and m["frm"] == j and r.att == att for m in messages(r.seen.get("row4"))):
                    X = {a: v[att % p.k, att // p.k] for a, v in box["true"].items()}
                    w1 = p.ring.w1(box["D"][att % p.k, att // p.k], X[1])
                    if not same((A["w1"], A["X"][2], A["X"][3]), (w1, (X[2] + 8 * (A["c"] * g.key % Q).ravel()) % Q, X[3])) or not p.ring.test(g.file["pub"], w1, A["c"], A["X"][2], A["X"][3]):
                        return True
        return False

    def until(g, r, win, M=b"m"):
        """Attempts on one message until win() holds or the batch ends."""
        def loop(_):
            x = r.bind(M)
            while not win() and r.attempt(x) is not False:
                x = r.bind(M) if r.state(r.p.S[0]).att[r.att]["wait"] is None and 4 in r.state(r.p.S[0]).att[r.att]["X"] else x
        r.go(loop)
        return win()


def resign(r, m, by=None, **change):
    """The message m with other fields, under the key of a corrupt party."""
    m = dict(m, **change)
    n = r.nodes[by or m["frm"]]
    assert n.corrupt
    return dict(m, sig=r.net.sign(n.recs[r.task["file"]]["sk"], label(r.net, m), m["root"], m["body"]))


def keys_of(r, g, *openings):
    """The run keys of this batch that corrupt parties hold or that these openings show."""
    out = {y: v for e in r.p.all if e in g.bad for y, v in r.state(e).run.items()}
    return out | {y: v for m in openings for y, v in m["body"]["run"].items()}


def points(r, keys, j, name="rho", kind="mask"):
    """The points of a dealing of j that these run keys open, by place."""
    spy, ghost = Node(r.net, "spy", [], True), SimpleNamespace(p=r.p, id=r.state(j).id, run=keys, view=r.b.view, seed=None)
    return {r.p.x[h]: spy.unpad(ghost, j, h, r.seen["deal"][j]["deals"][h]["body"])[0][kind][name] for h in r.p.H if h != j and two(j, h) in keys}


def slots(p, pts, d=None):
    xs = list(pts)[:(p.d if d is None else d) + 1]
    return move(xs, p.sl, np.stack([pts[x] for x in xs]))


def share(r, j, pts, d=None):
    """S_j from its masked share and the points of its mask, or None if they are too few."""
    if len(pts) <= (r.p.d if d is None else d) or not isinstance(r.seen.get("delta", {}).get(j), dict):
        return None
    return from_slot((r.seen["delta"][j]["body"] + slots(r.p, pts, d)) % Q, r.p.n)


def bump(v, *at):
    v = np.array(v)
    v[at or (0,) * v.ndim] = (v[at or (0,) * v.ndim] + 1) % Q
    return v
