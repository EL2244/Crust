"""Parts of certificates_inputs.py: what holders and the coordinator share, and a holder up to the lock."""
from types import SimpleNamespace

from _cert_world import *


LISTS = ("run keys", "told", "piece hash", "root", "key mask")


def label(net, m):
    """Identifier, step, place (list or row, sender, receiver) and digest. Each list is a step of its own, so its name stands twice."""
    f, st = net.has, m["step"]
    kind = st[1] if isinstance(st, tuple) else st if f("label list") and st in LISTS else None
    return m["id"] if f("label id") else None, st if f("label step") else None, kind, m["frm"], m["to"] if f("label receiver") else None, m["dg"]


def signed(net, file, m): return m["frm"] in file["vk"] and net.valid(file["vk"][m["frm"]], m["sig"], label(net, m), m["root"], m["body"])
def tree(leaves): return {y: H("leaf", y, v) for y, v in leaves.items()}
def seed_hash(use, p, nonce, x): return H(use, p, nonce, x)
def run_key(net, pair, key, id): return H("run", pair, key, id if net.has("id in run keys") else None)
def run_hash(net, id, pair, frm, key): return H("run hash", id, pair, None if net.has("no sender") else frm, key)
def name(th, hashes, nonces): return H("id", th, hashes, nonces)
def task_hash(net, t): return H("task", {y: v for y, v in t.items() if (y != "file" or net.has("file in task")) and (y != "nonce" or net.has("task nonce"))})


def task_tests(f, t):
    d, hold = f["T"] + f["k"] - 2, set(range(1, f["N"] + 1))
    return dict(holders=set(t["H"]) | set(t["S"]) <= hold, rising_H=rising(t["H"]), rising_S=rising(t["S"]), size_of_S=len(t["S"]) == f["T"], count_of_helpers=2 * d + 1 <= len(t["H"]) <= 128,
                listed_coordinator=t["co"] in f["co"], attempts=0 < t["n"] <= CAP and t["n"] % f["k"] == 0)


class Node(Party):
    """One process. recs holds its stored records by the digest of the file. A restart is a new object."""

    def __init__(s, net, me, recs, corrupt=False, given=None):
        Party.__init__(s, net, me, corrupt)
        s.me, s.recs, s.runs, s.opened, s.lie, s.given, s.log, s.approved, s.last = me, {r["name"]: r for r in recs}, {}, set(), {}, given, {}, set(), None
        net.nodes[me] = s

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def turn(s, th, *stages):
        s.form(th in s.runs)
        b = s.runs[th]
        if b.at not in stages:
            raise Refused("order")
        return b

    def say(s, b, step, to, dg, body, root=None, id=0):
        m = dict(step=step, frm=s.me, to=to, id=b.id if id == 0 else id, dg=dg, body=s.lie.get(step, lambda x, b: x)(body, b), root=root)
        s.log[step, s.me, to] = (dg, m["body"], root)
        return dict(m, sig=None if s.given else s.net.sign(b.rec["sk"], label(s.net, m), root, m["body"]))

    def read(s, b, m, rule, step, frm, to, dg, id=0):
        """The body of m, if its sender signed it under the label that this party forms. The message is kept under this label."""
        s.form(isinstance(m, dict) and m.keys() == {"step", "frm", "to", "id", "dg", "body", "root", "sig"})
        s.heard = frm
        own = dict(step=step, frm=frm, to=to, id=b.id if id == 0 else id, dg=dg if s.keeps("own digest") or s.corrupt else m["dg"])
        s.need(**{rule: s.given or signed(s.net, b.p.file, m | own)})
        m.update(own)
        vars(b).setdefault("read", []).append(m)
        return m["body"]

    def stream(s, b, e, h, use, kind, i, shape=None):
        f = s.net.has
        key = b.run[two(e, h)] if e != h else H("self", b.seed)
        y = (key, b.id, (e, h) if f("direction") else two(e, h), use, kind if f("use") else None, i if f("place") else None)
        return H(*y) if shape is None else words(shape, *y)

    def begin(s, rec, task):
        b = SimpleNamespace(rec=rec, p=Plan(s.net, rec["file"], task, *(s.given or {}).get("forms", ())), th=task_hash(s.net, task), id=None, at="hashes", att={}, spent=set(), bound=None, locked=False)
        if s.given:
            b.nonce, b.seed, b.kappa = (s.given[y] for y in ("nonce", "seed", "kappa"))
        else:
            b.nonce, b.seed = s.fresh(), s.fresh()
            b.kappa = b.seed if not s.net.has("two seeds") else s.fresh() if s.net.has("fresh key seed") or not s.last else s.last
            s.last = b.kappa
        b.hello = s.given["hello"] if s.given else (seed_hash("seed", s.me, b.nonce, b.seed), seed_hash("kappa", s.me, b.nonce, b.kappa) if s.me in b.p.V else None)
        s.runs[b.th] = b
        return b

    def named(s, b, nonces):
        """The name, the run keys, all dealings and all lists."""
        p, me = b.p, s.me
        b.id = b.dl = b.dv = name(b.th, b.hashes, nonces)
        b.nonces = nonces
        peers = [o for o in p.all if o != me and (me in p.H or o in p.H)]
        b.run = {two(me, o): s.given["run"][two(me, o)] if s.given else run_key(s.net, two(me, o), b.rec["pair"][two(me, o)], b.id) for o in peers}
        b.run.update(s.lie.get("run key", {}))
        deal, b.lists = {}, {"run keys": {o: run_hash(s.net, b.id, two(me, o), me, b.run[two(me, o)]) for o in peers}}
        rand = lambda kind, plan: {y: move([p.x[h] for h in p.streams(me)], p.xs, np.stack([s.stream(b, me, h, "point", kind, i, sh) for h in p.streams(me)])) for i, (y, sh) in enumerate(plan.items())}
        if me in p.S:
            deal["mask"] = rand("mask", p.masks())
            b.own = {y: move(p.xs[:p.d + 1], p.sl, v[:p.d + 1]) for y, v in deal["mask"].items()}
            b.rho = deal["mask"]["rho"]
        if me in p.H:
            s.net.box.setdefault(b.id, dict(seeds={}))["seeds"][me] = H("circuit", b.seed)
            deal["engine"] = rand("engine", p.engine())
            free = len(p.H) - p.k
            deal["cover"] = {y: move(p.sl + p.xs[:free], p.xs, np.concatenate([np.zeros((p.k,) + sh, np.int64), words((free,) + sh, b.seed, b.id, "cover", y)])) for y, sh in p.covers().items()}
            b.piece = H("piece", b.seed, b.id, me)
            b.lists["piece hash"] = H("piece hash", b.id, me, b.piece)
        if me in p.V:
            b.sl, deal["key"], salts, leaves = p.key(me, s.lie.get("deal from", b.kappa), b.id, s.lie | {"salt": b.run})
            leaves = p.key(me, b.kappa, b.id, s.lie | {"salt": b.run})[3]
            b.lists["root"] = H(leaves)
        b.deal = s.lie.get("dealing", lambda x, b: x)(deal, b)
        told = {h: {kind: {y: v[i] for y, v in d.items()} for kind, d in deal.items()} for i, h in enumerate(p.H)}
        b.lists["told"] = {h: {kind: s.told(b, me, h, kind, v) for kind, v in told[h].items() if kind != "key"} for h in p.H}
        if me in p.S:
            b.lists["key mask"] = {h: s.told(b, me, h, "rho", told[h]["mask"]["rho"]) for h in p.H}
        out = {}
        for i, h in enumerate(p.H):
            body = {kind: {y: (v[i] + s.stream(b, me, h, "pad", kind, u, v[i].shape)) % Q for u, (y, v) in enumerate(d.items())} for kind, d in b.deal.items() if kind in ("key", "cover") or h not in p.streams(me)}
            if me in p.V:
                body["path"] = (bytes(x ^ y for x, y in zip(salts[h], s.stream(b, me, h, "pad", "salt", 0))), leaves)
            out[h] = s.say(b, "deal", h, b.dl, body)
        said = {y: s.say(b, y, "all", b.dl, v) for y, v in b.lists.items()}
        b.lists = {y: m["body"] for y, m in said.items()}
        return dict(lists=said, deals=out)

    def told(s, b, e, h, kind, v): return H("told", b.id, e, h, kind, s.stream(b, e, h, "salt", kind, 0), v)
    def kinds(s, p, e): return ["run keys", "told"] + ["piece hash"] * (e in p.H) + ["root"] * (e in p.V) + ["key mask"] * (e in p.S)
    def dealt(s, p, e): return {**({"mask": p.masks()} if e in p.S else {}), **({"engine": p.engine(), "cover": p.covers()} if e in p.H else {}), **({"key": p.keys(e)} if e in p.V else {})}

    def whole(s, p, e, h, body):
        """The form of a dealing."""
        plan = s.dealt(p, e)
        return body.keys() == {x for x in plan if x in ("key", "cover") or h not in p.streams(e)} | ({"path"} if e in p.V else set()) and (e not in p.V or len(body["path"][0]) == 32 and len(body["path"][1]) == len(p.H)) \
            and all(body[kind].keys() == d.keys() and all(shaped(body[kind][y], sh) for y, sh in d.items()) for kind, d in plan.items() if kind in body)

    def listed(s, p, x):
        """The form of the lists."""
        return len(x) == 5 and all(list(x[y]) == [e for e in p.all if y in s.kinds(p, e)] for y in x) and all(set(v) == {o for o in p.all if o != e and (e in p.H or o in p.H)} for e, v in x["run keys"].items()) \
            and all(set(v) == set(p.H) for v in x["key mask"].values()) and all(set(v) == set(p.H) and all(set(u) == set(s.dealt(p, e)) - {"key"} for u in v.values()) for e, v in x["told"].items())

    def unpad(s, b, e, h, body):
        """The points that dealer e gives helper h, and the names of the private tests that fail."""
        p, got, bad = b.p, {}, []
        s.form(s.whole(p, e, h, body))
        for kind, d in s.dealt(p, e).items():
            got[kind] = {y: (body[kind][y] - s.stream(b, e, h, "pad", kind, u, sh)) % Q if kind in body else s.stream(b, e, h, "point", kind, u, sh) for u, (y, sh) in enumerate(d.items())}
            if kind != "key" and s.told(b, e, h, kind, got[kind]) != b.view["told"][e][h][kind]:
                bad.append("told hash")
        if e in p.S and s.told(b, e, h, "rho", got["mask"]["rho"]) != b.view["key mask"][e][h]:
            bad.append("key mask hash")
        if e in p.V:
            salt, leaves = body["path"]
            salt = bytes(x ^ y for x, y in zip(salt, s.stream(b, e, h, "pad", "salt", 0)))
            if H(leaves) != b.view["root"][e] or H("leaf", b.id, e, h, salt, got["key"]) != leaves[p.H.index(h)]:
                bad.append("leaf")
        return got, [x for x in bad if s.keeps(x)]

    def opening(s, b, shown=()):
        """Seed, run keys and the second seed open, and the batch ends in the same act."""
        s.opened.add(b.id)
        if s.keeps("drop at opening"):
            b.at = "dropped"
        return dict(opening=s.say(b, "open", b.p.co, None, dict(seed=b.seed, kappa=b.kappa if s.me in b.p.V else None, run=b.run, shown=list(shown))))

    def weighed(s, b, coin):
        """The point of the blinded test of degree."""
        P = [v for y, v in sorted(b.P.items(), key=repr) if y[1] in ("mask", "key")] + [b.E["coin2"]] * s.net.has("coin weighed")
        x = np.concatenate([v.ravel() for v in P])
        return ((words((2, len(x)), "weights", coin) * x % Q).sum(1) + b.E["blind"] * s.net.has("blind")) % Q

    def layouts(s, p, P, coin):
        """The masked combinations of step 4, on the points P of one helper."""
        out, m = {}, int(s.net.has("masks of step 4"))
        for v in p.V:
            each = slice(None) if s.net.has("mask for each combination") else [0] * p.r
            K, K2, mu = P[v, "key", "K"], P[v, "key", "K2"], P[v, "key", "mu"][:, each] * m
            top = K.shape[1] if s.net.has("slots of the second key") else p.W
            chi, rest = words((p.r, K2.size), coin, v, 1), words((p.r, p.r * (top - p.g2 * p.n)), coin, v, 2)
            first = by_slot(K[:, :p.g2 * p.n].reshape(p.r, p.g2, p.n), p.k).reshape(p.k, -1)
            out[v] = np.concatenate([(first @ chi.T + mu[:p.k]) % Q, [(chi @ K2.ravel() + P[v, "key", "mu2"][each] * m) % Q], [(rest @ K[:, p.g2 * p.n:top].ravel() + mu[p.k]) % Q]])
        return np.stack([out[v] for v in p.V])

    def points(s, b, step, lists, shape, mine=None):
        """The tests of an opened list. None means that a test fails."""
        p = b.p
        s.form(shaped(lists, (len(p.H),) + shape))
        if mine is not None and s.keeps("own point") and not same(lists[p.H.index(s.me)], mine) or s.keeps("fit of " + step) and not fits(p.xs, lists, p.d):
            return None
        sl = move(p.xs[:p.d + 1], p.sl, lists[:p.d + 1])
        if step == "layout":
            flat = np.delete(sl, p.k, 2)
            if s.keeps("equal slots") and not (flat == flat[0]).all() or s.keeps("equal layouts") and not all((sl[i][:, i] == sl[i][:, p.k]).all() for i in range(p.k)):
                return None
        return sl

    def leaves(s, b): return {"id": b.id, "lists": b.dl, "view": b.dv, "echoes": b.echoes, "D": b.D, "void": b.void, **{(y, e): v for y in ("root", "key mask", "piece hash") for e, v in b.view[y].items()}, **b.shown}
    def cur(s, b): return b.dv if s.net.has("full digest") else b.dl
    def tags(s, b, step, e, h): return H("tag", s.stream(b, e, h, "tag", step, step), b.dv)
    def echo(s, b, step): return s.say(b, step, "all", s.cur(b), {h: s.tags(b, step, s.me, h) for h in b.p.H if h != s.me} if b.p.echo == "tags" else b.dv)


class Helper(Node):
    """The steps of a holder up to the lock."""

    @step("task", "use?")
    def task(s, task, use=None):
        s.form(task.keys() - {"d"} == {"file", "H", "S", "n", "co", "nonce"})
        pick = task["file"] if s.net.has("file in task") else use
        s.form(pick in s.recs and s.me in task["H"] + task["S"])
        s.need(**task_tests(s.recs[pick]["file"], task), held_task=task_hash(s.net, task) not in s.runs)
        b = s.begin(s.recs[pick], task)
        return s.say(b, "hash", b.p.co, None, b.hello, id=b.th)

    @step("th", "reply")
    def hashes(s, th, reply):
        b = s.turn(th, "hashes")
        x = s.read(b, reply, "signed first lists", "hashes", b.p.co, "all", None, th)
        s.form(list(x) == b.p.all)
        s.need(own_hash=x[s.me] == b.hello)
        b.hashes, b.at = x, "nonces"
        return s.say(b, "nonce", b.p.co, None, b.nonce, id=th)

    @step("th", "reply")
    def nonces(s, th, reply):
        b = s.turn(th, "nonces")
        x = s.read(b, reply, "signed first lists", "nonces", b.p.co, "all", None, th)
        s.form(list(x) == b.p.all)
        s.need(own_nonce=x[s.me] == b.nonce)
        b.at = "lists"
        return s.named(b, x)

    @step("th", "theirs")
    def peer(s, th, theirs):
        b = s.turn(th, "lists")
        o = theirs["frm"]
        s.form(two(s.me, o) in b.run)
        x = s.read(b, theirs, "signed peer list", "run keys", o, "all", b.dl)
        s.form(isinstance(x, dict) and s.me in x)
        s.need(unequal_hash=x[s.me] != b.lists["run keys"][o])
        b.at = "dropped"
        return dict(pair=b.rec["pair"][two(s.me, o)], shown=theirs if s.keeps("shows the list") else None)

    @step("th", "reply", "deals")
    def lists(s, th, reply, deals):
        b = s.turn(th, "lists")
        p, x = b.p, s.read(b, reply, "signed reply", "lists", b.p.co, "all", b.dl)
        s.form(s.listed(p, x))
        s.need(own_lists=all(same(x[y][s.me], v) for y, v in b.lists.items()), equal_hashes=all(x["run keys"][o][s.me] == v for o, v in b.lists["run keys"].items()))
        s.form(list(deals) == (p.all if s.me in p.H else []))
        bodies = {e: s.read(b, m, "signed dealing", "deal", e, s.me, b.dl) for e, m in deals.items()}
        b.view, got = x, {}
        for e, body in bodies.items():
            got[e], bad = s.unpad(b, e, s.me, body)
            if bad:
                return s.opening(b, [deals[e]])
        b.dl, b.dv = H(b.dl, x), H(b.dv, x)
        if s.me not in p.H:
            b.at = "lock"
            return s.say(b, "passed", p.co, b.dl, True)
        b.P = {(e, kind, y): v for e in got for kind in got[e] for y, v in got[e][kind].items()}
        b.E, b.Z = ({y: sum(b.P[e, kind, y] for e in p.H) % Q for y in plan} for kind, plan in (("engine", p.engine()), ("cover", p.covers())))
        b.X, w, b.D, b.void = s.net.circuit(p, b.id, s.me)
        b.bits = b.X[4]
        b.raw = ((b.bits * move(p.sl, [p.x[s.me]], w)[0] % Q).sum(-1) + HALF) % Q
        b.at = "kept"
        return s.say(b, "kept", p.co, s.cur(b), (b.raw - b.E["kept"] - b.Z["kept"]) % Q * (p.k > 1 and s.net.has("kept row")))

    @step("th", "reply", "lists?")
    def next(s, th, reply, lists=None):
        """The replies from the kept shows to the check, in order."""
        b = s.turn(th, "kept", "echo1", "coin1", "degree", "echo2", "coin2", "layout", "shows", "check")
        p, st = b.p, b.at
        x = s.read(b, reply, "signed reply", st + " reply", p.co, s.me if st[:4] == "echo" else "all", s.cur(b))
        if st[:4] == "echo":
            s.form(isinstance(x, dict))
            for e in [e for e in p.H if e != s.me and s.keeps("echo before coin " + st[4])]:
                if p.echo == "lists" and s.keeps("echo of its sender"):
                    s.form(lists and e in lists)
                    if s.read(b, lists[e], "echo of its sender", st, e, "all", s.cur(b)) != b.dv:
                        return s.opening(b, [lists[e]])
                elif x.get(e) != (s.tags(b, st, e, s.me) if p.echo == "tags" else b.dv):
                    if s.keeps("tag beside list"):
                        s.form(lists and e in lists)
                        y = s.read(b, lists[e], "signed echo", st, e, "all", s.cur(b))
                        s.need(list_holds_tag=s.me in y and y[s.me] == x.get(e))
                    return s.opening(b, [reply] + ([lists[e]] if lists and e in lists else []))
            b.at, b.mine = "coin" + st[4], b.E["coin" + st[4]]
            return s.say(b, b.at, p.co, s.cur(b), b.mine)
        if st in ("coin1", "degree", "coin2", "layout"):
            sl = s.points(b, st, x, b.mine.shape, b.mine)
            if sl is None:
                return s.opening(b, [reply])
        s.form(st != "kept" or shaped(x, (p.k,) + b.raw.shape))
        s.form(st != "shows" or x.keys() == p.shows().keys() and all(shaped(x[y], (p.k,) + sh) for y, sh in p.shows().items()))
        if st == "check" and s.keeps("batch check") and not s.net.check(p, b.id):
            return s.opening(b)
        b.dv = H(b.dv, x)
        if st == "kept":
            b.X[4] = (b.E["kept"] + move(p.sl, [p.x[s.me]], x)[0]) % Q if p.k > 1 and s.net.has("kept row") else b.raw
        if st in ("kept", "degree"):
            b.at = "echo1" if st == "kept" else "echo2"
            return s.echo(b, b.at)
        if st in ("coin1", "coin2"):
            b.coin = H(b.dv, sl)
            b.at, b.mine = ("degree", s.weighed(b, b.coin)) if st == "coin1" else ("layout", s.layouts(p, b.P, b.coin))
            return s.say(b, b.at, p.co, s.cur(b), b.mine)
        if st == "layout":
            b.at, b.F = "shows", {**{y: v for y, v in b.P.items() if y[1] in ("mask", "key")}, **{("X", a): v for a, v in b.X.items()}}
            return s.say(b, "shows", p.co, s.cur(b), {y: (v - b.Z[y] * s.net.has("cover")) % Q if y in b.Z else v for y, v in relations(p, b.F).items()})
        if st == "shows":
            b.at, b.shown = "check", x
            s.net.reg[b.id, s.me] = (b.F | {"raw": b.raw}, x)
            return s.say(b, "check", p.co, s.cur(b), None)
        b.at = "lock"
        return s.say(b, "passed", p.co, b.dl, True)

    @step("th", "reply", "echoes", "values")
    def lock(s, th, reply, echoes, values):
        """reply holds the leaves of the digest, and values what a signer outside H reads, each with the place at which the sender found it."""
        b = s.turn(th, "lock")
        p = b.p
        s.form(isinstance(reply, dict) and isinstance(reply.get("body"), dict) and set(echoes) <= set(p.all))
        t = s.read(b, reply, "signed digest", "lock", p.co, "all", H(reply["body"]))
        s.need(all_echoes=list(echoes) == p.all[:-1])
        b.echoes = {e: (s.read(b, m, "all echoes", "passed", e, p.co, b.dl), m["sig"]) for e, m in echoes.items()}
        if s.me in p.H:
            own = tree(s.leaves(b))
            others = lambda *kinds: {y for y in own if y[0] in kinds and y[1] != s.me}
            s.need(own_D=t.get("D") == own["D"], own_flags=t.get("void") == own["void"], own_corrections=all(t.get(y) == own[y] for y in b.shown),
                   own_roots=all(t.get(y) == own[y] for y in others("root")), own_hashes=all(t.get(y) == own[y] for y in others("key mask", "piece hash")))
            s.form(s.corrupt or all(t.get(y) == own[y] for y in own.keys() - b.shown.keys() - {"D", "void"} - others("root", "key mask", "piece hash")))
        else:
            own = tree({"id": b.id, "lists": b.dl, "echoes": b.echoes, **{(y, e): v for y in ("root", "key mask", "piece hash") for e, v in b.view[y].items()}})
            s.need(lists_in_digest=all(t.get(y) == own[y] for y in own))
        if s.me not in p.H:
            want = ["D", "void"] + [y for y in p.cors if y[1] == s.me]
            s.form(list(values) == want)
            for y, (place, v) in values.items():
                place = y if s.keeps("own place") else place
                s.need(path=t.get(place) == H("leaf", place, v))
            b.D, b.void, b.shown = values["D"][1], values["void"][1], {y: values[y][1] for y in want[2:]}
        b.t, b.dg, b.at, b.locked = t, H(t), "go", True
        return s.say(b, "lock", "all", b.dg, t)

    @step("th", "ask")
    def ask(s, th, ask):
        s.form(th in s.runs and s.runs[th].id and s.runs[th].at != "dropped")
        b = s.runs[th]
        s.read(b, ask, "signed ask", "ask", b.p.co, "all", None)
        s.need(not_locked=not b.locked)
        return s.opening(b)
