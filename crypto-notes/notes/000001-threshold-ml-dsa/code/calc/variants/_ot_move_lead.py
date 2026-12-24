"""The relay and the judge of ot_move_inputs.py."""
from _ot_keygen_plays import kernel, solved, unit
from _ot_move_parties import *

STEPS = ("trees", "batch", "deal", "commit", "tag", "first", "show", "point", "check", "ask", "reply", "columns", "last", "echo", "second", "image", "weigh", "final", "store")
DEALERS, NEW = {"batch", "deal", "ask", "reply", "columns", "last"}, {"trees", "tag", "second", "image", "weigh", "final", "store"}


def people(n, names, corrupt): return {i: Holder(n, i, i in corrupt) for i in names}


def born(n, ps, names, T, key=None, like=None):
    """An ideal first sharing, with stored MACs. like gives the public fields of another key, for records that cheaters make up."""
    rng = n.rng
    s = rng.integers(-4, 5, PL) % Q if key is None else key
    rho = like["rho"] if like else rng.bytes(32)
    t = image(expand_a(rho), s)
    coef = [s] + [rng.integers(0, Q, PL) for _ in range(T - 1)]
    x = {i: elements(np.concatenate([value(coef, k + 1), np.zeros(7, np.int64), rng.integers(0, Q, 9)])) for k, i in enumerate(names)}
    delta, keys, kid = {i: rng.integers(0, Q, 9) for i in names}, {(h, i): rng.integers(0, Q, (314, 9)) for h in names for i in names if h != i}, like["kid"] if like else rng.bytes(64)
    for k, i in enumerate(names):
        ps[i].records.append(dict(pk=pk_encode(rho, power2round(t)[0]), rho=rho, t=t, share=value(coef, k + 1), x=x[i], delta=delta[i], kid=kid, parties=tuple(names), T=T, profile="stock", point=k + 1,
                                  keys={j: keys[i, j] for j in names if j != i}, macs={h: (keys[h, i] + mul(x[i], delta[h][None, :])) % Q for h in names if h != i}))
    return dict(s=s, rho=rho, t=t, kid=kid, parties=tuple(names), T=T, pk=ps[names[0]].records[-1]["pk"])


def twin(n, key):
    """A vector with the image 0, so the key plus it is another vector with the image t. It is not short."""
    e1 = n.rng.integers(0, Q, (L, 256))
    return np.concatenate([e1.ravel(), -apply(expand_a(key["rho"]), e1).ravel()]) % Q


class Run:
    """A coordinator that relays public messages. at[step] runs before the cheaters take a step, view[step](to, fields) changes what one party gets, and skip holds (step, party) pairs."""

    def __init__(r, n, ps, new, T, dealers, key=None, ask=None, lie=None, told=None, values=None, rid=None):
        r.n, r.ps, r.new, r.T, r.dealers, r.old = n, ps, tuple(new), T, tuple(dealers), key
        r.names = r.new + tuple(p for p in dict.fromkeys(dealers) if p not in r.new)
        r.good = sorted((i for i in r.names if not ps[i].corrupt), key=lambda i: i not in r.dealers)
        r.bad = sorted((i for i in r.names if ps[i].corrupt), key=lambda i: i not in r.dealers)
        for i in r.bad:
            ps[i].lie = dict(lie or {})
        r.at, r.view, r.skip, r.out = {}, {}, set(), {}
        word = lambda i: dict(parties=r.new, T=T, profile="stock", dealers=r.dealers, **(dict(old=key["kid"], before=key["parties"], pk=key["pk"]) if key else {})) | (told or {}).get(i, {})
        r.values = {} if rid else {**{i: ps[i].start(**word(i)) for i in r.names if i not in (values or {})}, **(values or {})}
        rids = {} if rid else {i: ps[i].join(values=r.values, **(ask or {})) for i in r.names if i not in (values or {})}
        r.rid = rid or next((rids[i] for i in r.good + r.bad if i in rids), None)

    def merged(r, step, part=None): return {j: x for o in r.out.get(step, {}).values() if o for j, x in (o[part] if part else o).items()}

    def fields(r, step, to):
        rest = lambda name: {i: x for i, x in r.out.get(name, {}).items() if i != to and x is not None}
        b = r.n.batch.get(r.rid, {})
        if step == "deal":
            return {} if r.old else dict(g=b.get("g"), kept=b.get("kept"))
        if step == "tag":
            return dict(rho=r.old["rho"], t=r.old["t"]) if r.old else dict(g=b["g"][b["kept"]] % Q if "g" in b else None)
        if step == "echo":
            return {} if r.old else dict(digest=next((x for i, x in r.out["echo"].items() if i in r.dealers and x), b""))
        return {"first": lambda: dict(coms=rest("commit"), roots=r.merged("batch")), "show": lambda: dict(opened=rest("first")), "point": lambda: dict(F=r.merged("show", "F")), "ask": lambda: dict(y=r.merged("show", "y")),
                "check": lambda: dict(theta={i: x for i, x in rest("point").items() if x is not True}), "image": lambda: {} if r.old else dict(opened=rest("second")), "weigh": lambda: dict(images=rest("image"))}.get(step, dict)()

    def go(r, last="store", first="trees"):
        for step in STEPS[STEPS.index(first):STEPS.index(last) + 1] if r.rid else ():
            r.out[step] = {}
            if step in ("ask", "reply") and not r.old:
                continue
            for i in r.good + ["rush"] + r.bad:      # cheaters move last, and at[step] runs just before they do
                if i == "rush":
                    try:
                        r.at.get(step, lambda: 0)()
                    except (KeyError, TypeError):      # a value that the move needs has not shown
                        return r
                elif (step, i) not in r.skip and (step not in DEALERS or i in r.dealers) and (step not in NEW or i in r.new) and i not in r.out[step]:
                    f = r.fields(step, i)
                    try:
                        f = r.view.get(step, lambda to, f: f)(i, f)
                    except (KeyError, TypeError):
                        pass
                    r.out[step][i] = getattr(r.ps[i], step)(rid=r.rid, **f)
        return r

    def mem(r, i): return r.ps[i].runs[r.rid]      # the memory of a cheater

    def coin(r, without=()):
        who = [i for i in r.mem(r.bad[0])["tossers"] if i not in without]
        return tossed(r.rid, 0, [r.out["first"][i][0] if i in r.good else r.mem(i)["piece"][0][0] for i in who])

    def mirror(r, label):
        """Each cheater sends each honest party the echo that this party has sent to a cheater."""
        for h in r.good:
            for x in [r.n.chan[r.rid, h, c, label] for c in r.bad if (r.rid, h, c, label) in r.n.chan][:1]:
                r.n.chan.update({(r.rid, c, h, label): x for c in r.bad})

    # The judge alone reads honest records, the batch and the old key.
    def kept(r): return [x for i in r.good for x in r.ps[i].records if x.get("origin") == r.rid]
    def key(r): return r.old["s"] if r.old else (r.n.batch[r.rid]["v"][r.n.batch[r.rid]["kept"]] - 4) % Q

    def false_key(r):
        """A stored t that is not the image of the key, or T stored shares that give another vector. A cheater counts with the vector that it entered into all trees toward an honest party."""
        entered = {c: r.n.calls[r.rid, c, h][0][:, :PL] for c in r.bad for h in r.good if (r.rid, c, h) in r.n.calls}
        xs = [(x["point"], x["share"]) for x in r.kept()] + [(r.new.index(c) + 1, x[0]) for c, x in entered.items() if (x == x[0]).all()]
        return bool(r.kept()) and (any((x["t"] != image(expand_a(x["rho"]), r.key())).any() for x in r.kept()) or len(xs) >= r.T and (at_zero([p for p, _ in xs[:r.T]], [y for _, y in xs[:r.T]]) != r.key()).any())

    def two_names(r): return len({x["pk"] for x in r.kept()}) == 1 and len({x["kid"] for x in r.kept()}) > 1

    def forged(r, s):
        keys = [r.old] if r.old else r.kept()[:1] + r.kept()[-1:]
        return s is not None and any((image(expand_a(x["rho"]), s % Q) == x["t"]).all() and verifies(x["pk"], sign(r.n.rng, x["rho"], x["t"], s % Q, b"m"), b"m") for x in keys)


def sums(w, y, secret): return bool(np.any(w % Q)) and bool((w % Q @ secret % Q == y % Q).all())
def share_of(p, key): return p.record(key["kid"])["share"]
def twice(p, pk): return [x["pk"] for x in p.records].count(pk) == 2


def reduced(m):
    """Row echelon form modulo q, with the columns of the pivots."""
    m, piv = m % Q, []
    for c in range(m.shape[1] - 1):
        rows = len(piv) + np.nonzero(m[len(piv):, c])[0]
        if len(rows):
            k = len(piv)
            m[[k, rows[0]]] = m[[rows[0], k]]
            m[k] = m[k] * inv(m[k, c]) % Q
            m = (m - np.where(np.arange(len(m)) == k, 0, m[:, c])[:, None] * m[k]) % Q
            piv.append(c)
    return m, piv


def lost(ps, key):
    """No sharing of this key is held by T honest parties."""
    kids = [x["kid"] for p in ps.values() if not p.corrupt for x in p.records if x["pk"] == key["pk"]]
    return all(kids.count(k) < key["T"] for k in kids)


def make(n, N, T, corrupt=(), **more):
    ps = more.pop("ps", None) or people(n, range(1, N + 1), corrupt)
    return Run(n, ps, range(1, N + 1), T, more.pop("dealers", None) or range(1, T + 1), **more)


def move(n, old, new, T, dealers, corrupt=(), **more):
    ps = more.pop("ps", None) or people(n, sorted(set(old) | set(new) | set(dealers)), corrupt)
    return Run(n, ps, new, T, dealers, more.pop("key", None) or born(n, ps, old, T), **more)


def sound(r, signers):
    rec = {i: r.ps[i].records[-1] for i in r.new}
    s = centre(at_zero([rec[i]["point"] for i in signers], [rec[i]["share"] for i in signers]))
    macs = all((rec[i]["macs"][h] == (rec[h]["keys"][i] + mul(rec[i]["x"], rec[h]["delta"][None, :])) % Q).all() for i in rec for h in rec if i != h)
    one = rec[r.new[0]]
    return s if len(r.kept()) == len(r.new) and len({x["kid"] for x in rec.values()}) == 1 and macs and not r.false_key() and all(verifies(one["pk"], sign(r.n.rng, one["rho"], one["t"], s % Q, m), m) for m in (b"a", b"b")) else None


def honest(N, T, dealers, lists, below=9):
    """Key generation, then moves. Each move names a new list and its dealers, and the old records go on the reports."""
    def play(n):
        n.below = below
        ps = people(n, sorted({i for new, _ in lists for i in new} | set(range(1, N + 1))), ())
        r = make(n, N, T, ps=ps, dealers=dealers).go()
        s = sound(r, r.new[-T:])
        if s is None or len(counts := np.bincount(s + 4, minlength=9)) != 9 or ((counts - PL / 9) ** 2 / (PL / 9)).sum() >= 35:
            return False
        for new, by in lists:
            key = dict(r.kept()[0], s=s % Q)
            r = Run(n, ps, new, T, by, key).go()
            if (x := sound(r, r.new[:T])) is None or (x != s).any() or r.kept()[0]["pk"] != key["pk"]:
                return False
            for i in key["parties"]:
                if i not in r.names:
                    ps[i].agree(key["kid"], new)
                if not ps[i].erase(kid=key["kid"], parties=new, new=r.kept()[0]["kid"]):
                    return False
        return not n.refused and not any(p.runs for p in ps.values())
    return play
