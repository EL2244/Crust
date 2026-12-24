"""A place of a run in certificates_keys_inputs.py, from the task to the lock."""
import functools

from _cert_keys_parts import *


def must(x):
    """A test of the base or of form that no play drops."""
    if not x:
        raise Refused("base")


def stage(*fields):
    """A step of a place. A refusal that opens no seed leaves the place where it was."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            was, view = s.at, {x: dict(y) if isinstance(y, dict) else y for x in ("id", "dl", "gd", "lists", "got", "ss", "vals") if (y := s.__dict__.get(x)) is not None}
            try:
                return f(s, **m)
            except Refused:
                if s.at != "gone":
                    s.at = was
                    s.__dict__.update(view if s.keeps("refusal restores") else {})
                raise
        return step(*fields)(run)
    return mark


def fid(net, F): return H("file", F)
def first(net, F): return F["first"] or fid(net, F)
def child(net, F, name): return F | dict(first=first(net, F), epoch=F["epoch"] + 1, old=name, id=None)      # what a note reads of a file that a run from F would give
def deg(c): return c["f"] + c["k"] - 1
def places(t): return [("new", i + 1) for i in range(len(t["com"]["keys"]))] + [("old", j) for j in sorted({*t["S"], *t["H"]})] + [("lead", c) for c in range(len(t["leads"]))]
def key_of(t, old, p): return t["com"]["keys"][p[1] - 1] if p[0] == "new" else t["leads"][p[1]] if p[0] == "lead" else old["com"]["keys"][p[1] - 1]
def groups(t): return {"base": [("new", i) for i in t["base"]], "new": places(t)[:len(t["com"]["keys"])]} if t["kind"] == "make" else {"H": [("old", h) for h in t["H"]], "new": places(t)[:len(t["com"]["keys"])]}
def text(net, rid, m): return rid, m["step"], m["by"] if net.has("role") else None, m["to"], m["dig"], m["body"]
def signed(net, vk, rid, m, **label): return all(m[k] == v for k, v in label.items()) and (net.quiet or net.valid(vk, m["sig"], *text(net, rid, m)))
def picked(xs, size, N): return len(set(xs)) == len(xs) and all(1 <= x <= N for x in xs) and (len(xs) == size if isinstance(size, int) else size[0] <= len(xs) <= size[1])
def spot(net, t, g, p): return p[1] if g != "base" or net.has("points") else sorted(t["base"]).index(p[1]) + 1
def signers(net, c, name, sigs): return [i for i, x in sigs if 1 <= i <= len(c["keys"]) and net.valid(c["keys"][i - 1], x, "file", name)]
def marks(net, lists, p): return lists["keys"][p]["pieces"] if net.has("pieces with keys") else lists["pairs"][p]["pieces", 0]
def reply_step(net, name): return "list of " + name if net.has("reply step") else name
def pair(a, b): return tuple(sorted((a, b)))
def toward(t, p): return [q for q in places(t) if q[0] == "new" and (q < p if p[0] == "new" else p[0] == "lead" or p[1] in t["S"])]
def weigh(chi, v): return np.array([total([v[b] * int(w) for b, w in enumerate(row)]) for row in chi], object)


class Start(Party):
    """State and steps of one place in one run. The machine holds the signing key, the store and the approvals."""

    def __init__(s, box, place):
        super().__init__(box.net, (box.name, place), box.corrupt)
        s.box, s.me, s.at, s.lie, s.lists, s.got, s.vals, s.dg = box, place, "join", {}, {}, {}, {}, None

    def has(s, rule): return s.net.has(rule)

    def out(s, name, body, dig, to=None):
        body = s.lie[name](s, body) if name in s.lie else body
        m = dict(step=name, by=s.me, to=to, dig=dig, body=body)
        return s.net.show(m | dict(sig=s.net.sign(s.box.sk, *text(s.net, s.id, m))))

    def turn(s, now, then):
        must(s.at == now or s.corrupt)
        s.at = then

    def hear(s, m, name, dig, to=None):
        must(s.corrupt or signed(s.net, s.t["leads"][s.t["lead"]], s.id, m, step=name, by=("lead", s.t["lead"]), to=to, dig=dig))
        return m["body"]

    def listing(s, m, name, mine, who=None):
        """A list for all: one entry for each place that the step names, and the own one."""
        body = s.hear(m, reply_step(s.net, name), s.dl)
        must(s.corrupt or sorted(body) == sorted(who or s.all) and (s.me not in body or repr(body[s.me]) == repr(mine)))
        s.lists[name], s.dl = body, H(s.dl, name, body)
        s.gd = {g: H(d, name, body) for g, d in s.gd.items()}
        return body

    def test(s, **tests):
        """A test of its own before the lock. A failure opens the seed and drops the run."""
        try:
            s.need(**tests)
        except Refused:
            s.opening()
            raise

    def opening(s):
        s.bared = s.net.show(dict(seed=s.seed, kappa=s.kappa, runkeys=s.runkeys))
        s.net.show(getattr(s, "share", None))      # the seeds give its points in the engine
        if s.keeps("drop at ask"):
            s.at = "gone"
        return s.bared

    @stage("task", "old")
    def join(s, task, old):
        t, ok, c = task, s.box.approval(s.me, H("task", task)), task["com"]
        s.turn("join", "hashes")
        N, f, k = len(c["keys"]), c["f"], c["k"]
        s.need(approval=all(t[x] == ok[x] for x in ("kind", "com", "leads", "old")))
        s.need(task_hash=ok["hash"] == H("task", t))
        if s.me[0] == "old":
            s.need(serve_file=t["old"] in s.box.store)
            mine = s.box.store.get(t["old"]) or list(s.box.store.values())[-1]
            old = mine["file"] if t["old"] in s.box.store else old
            if not s.keeps("refused task"):
                s.mine = mine
        elif t["old"]:
            s.need(old_bytes=fid(s.net, old) == t["old"])
        elif s.keeps("make without old"):
            old = None
        s.need(keys_distinct=len(set(c["keys"])) == N and len(set(t["leads"])) == len(t["leads"]), sizes=1 <= k <= f + 1 and 2 * deg(c) + 1 <= N <= 128, dealers=picked(t["dealers"], f + 1, N))
        must(0 <= t["lead"] < len(t["leads"]) and s.me in places(t) and (s.corrupt or s.net.quiet or key_of(t, old, s.me) == s.box.vk))
        if t["kind"] == "make":
            s.need(base=picked(t["base"], 2 * f + 1, N), openers=picked(t["openers"], f + 1, N))
        else:
            o, named = old["com"], [s.box.judge(dict(file=old), x) for x in t["certs"]]
            s.need(certs_verify=all(x and x[0] == "old" and 1 <= x[1] <= len(o["keys"]) for x in named), certs_outside=not {x[1] for x in named if x} & set(t["H"]), certs_distinct=len(set(named)) == len(named))
            s.need(signers=picked(t["S"], o["f"] + 1, len(o["keys"])), watchers=picked(t["H"], (2 * o["f"] + o["k"] - len(named), 128), len(o["keys"])))
            must(s.me[0] != "old" or s.corrupt or s.net.quiet or all(("new", j) in mine["keys"] for j in {*t["S"], *t["H"]} - {s.me[1]}))
            s.need(join_note=s.me[0] == "old" or not s.box.dead(child(s.net, old, t["old"])))
            s.L = o["k"] * blocks(NV, o["k"])
        s.t, s.old, s.all, s.grp, s.id, s.dl, s.gd, s.runkeys = t, old, places(t), groups(t), H("task", t), b"", {}, {}
        if s.me[0] == "old":
            s.mine = mine
        s.box.spend(ok)
        s.seed, s.kappa, s.nonce = s.preset if hasattr(s, "preset") else (s.fresh(), s.fresh(), s.fresh())
        s.entry = H("seed", s.me, s.nonce, s.seed), H("kappa", s.kappa)
        return s.out("hashes", s.entry, s.dl)

    @stage("reply")
    def hashes(s, reply):
        s.turn("hashes", "nonces")
        s.listing(reply, "hashes", s.entry)
        return s.out("nonces", s.nonce, s.dl)

    def piece(s, use): return s.net.F(s.seed, "piece", s.id, use if s.has("piece use") or use == "rho" else "tie")
    def mark(s, p, use, x): return H("piece", s.id, p if s.has("piece names author") else None, use, x)

    @stage("reply")
    def nonces(s, reply):
        s.turn("nonces", "keys")
        s.listing(reply, "nonces", s.nonce)
        s.id = H("id", s.t, s.lists["hashes"], s.lists["nonces"])
        s.dl, s.gd, s.entry = s.id, {g: s.id for g, who in s.grp.items() if s.me in who}, {}
        if s.me[0] == "new":
            s.dk, s.entry["ek"] = s.net.kem_pair(s.seed, s.id)
        uses = ("rho",) if s.t["kind"] == "make" and s.me[0] == "new" else ("tie", "load") if "H" in s.gd else ()
        s.marks = {u: s.mark(s.me, u, s.piece(u)) for u in uses}
        s.entry["pieces"] = s.marks if s.has("pieces with keys") else {}
        if s.me[0] == "old":
            s.runkeys = getattr(s, "runkeys_set", None) or {p: s.net.F(s.mine["keys"][("new", p[1])], "run", s.id) for p in s.all if p[0] == "old" and p != s.me}
            s.entry["run"] = getattr(s, "runlist_set", None) or {p: H("run", s.id, pair(p, s.me), x) for p, x in s.runkeys.items()}
        return s.out("keys", s.entry, s.dl)

    @stage("reply")
    def keys(s, reply):
        s.turn("keys", "cts")
        body = s.listing(reply, "keys", s.entry)
        must(s.corrupt or all(body[p]["run"][s.me] == x for p, x in s.entry.get("run", {}).items()))
        made = {q: s.net.seal(body[q]["ek"], s.net.F(s.seed, "coins", s.id, pair(q, s.me) if s.has("coins pair") else None)) for q in toward(s.t, s.me)}
        s.ss, s.entry = {q: x[1] for q, x in made.items()} | s.runkeys | {s.me: s.net.F(s.seed, "self", s.id)}, {q: x[0] for q, x in made.items()}
        return s.out("cts", s.entry, s.dl)

    @stage("other")
    def unequal(s, other):
        """As the base: a lasting pair key opens on an unequal hash that the other end signed."""
        q = other["by"]
        must(s.at == "keys" and q in s.entry.get("run", {}) and signed(s.net, key_of(s.t, s.old, q), s.id, other, step="keys", to=None, dig=s.dl) and other["body"]["run"][s.me] != s.entry["run"][q])
        s.at = "gone"
        return s.net.show(s.mine["keys"]["new", q[1]])

    def stream(s, use, a, b, count):
        ends = (a, b) if s.has("stream direction") else pair(a, b)
        return s.net.stream(s.net.F(s.ss[b if a == s.me else a], "stream", s.id, use, ends), count)

    def salt(s, use, a, b): return s.net.F(s.ss[b if a == s.me else a], "salt", s.id, use, a, b)
    def pairkey(s, q): return s.net.F(s.ss[q], "pair key", s.id, pair(q, s.me) if s.has("key names pair") else None)

    def tell(s, name, told):
        """A dealing: values under streams, and a salted hash for each receiver."""
        told = s.lie[name + " values"](s, told) if name + " values" in s.lie else told
        s.entry = {q: H("told", s.id, name, s.me, q, s.salt(name, s.me, q), v) for q, v in told.items()}
        m = s.out(name, dict(hashes=s.entry, told={q: {x: y + s.stream((name, x), s.me, q, len(y)) for x, y in v.items()} for q, v in told.items()}), s.dl)
        return m | dict(parts={q: s.net.sign(s.box.sk, "part", s.id, name, s.me, q, s.dl, v) for q, v in m["body"]["told"].items()})      # leaves of the one signature

    def told(s, name, reply, told, parts):
        s.need(told_signed=lambda: s.net.quiet or all(p in s.all and s.net.valid(key_of(s.t, s.old, p), parts.get(p), "part", s.id, name, p, s.me, s.dl, v) for p, v in told.items()))
        body, out = s.listing(reply, name, s.entry), {}
        must(sorted(told) == sorted(p for p in body if s.me in body[p]))
        for p, v in told.items():
            out[p] = {x: y - s.stream((name, x), p, s.me, len(y)) for x, y in v.items()}
            s.test(told_hash=body[p][s.me] == H("told", s.id, name, p, s.me, s.salt(name, p, s.me), out[p]))
        return out

    def classes(s, g):
        """The degrees that a group tests, with the dealt values of each."""
        c = s.t["com"]
        if g != "new" or s.t["kind"] == "make":
            return {"base": {"low": (c["f"], c["f"], ("R",))}, "new": {}}[g] if g != "H" else {"low": (deg(s.old["com"]),) * 2 + (("rho", "mu"),)}
        high = deg(c) + c["k"] - 1
        return {"low": (deg(c), deg(c), ("rho",))} | ({"high": (high, high if s.has("blind degree") else deg(c), ("masks",))} if s.has("mask degree") else {})

    @stage("reply", "ct?")
    def cts(s, reply, ct=None):
        s.turn("cts", "deal")
        body = s.listing(reply, "cts", s.entry)
        for p in body:
            if s.me in body[p]:
                s.ss[p] = s.net.decaps(s.dk, body[p][s.me] if s.keeps("ct list") or not ct or p not in ct else ct[p])
        t, n, c, key, told = s.t, s.net, s.t["com"], s.net.F(s.seed, "deal", s.id), {}
        r = s.net.r

        def deal(name, g, fixed, d, count):
            pts = n.poly(key, name, fixed, d, count, [spot(n, t, g, q) for q in s.grp[g]])
            for q in s.grp[g]:
                told.setdefault(q, {})[name[0] if len(name) == 2 else name] = pts[spot(n, t, g, q)]
            return pts
        if s.me[0] == "new" and s.me[1] in t["dealers"]:
            deal(("row", 0), "new", {}, deg(c), blocks(NV, c["k"]))
        if s.me[0] == "old" and s.me[1] in t["S"]:
            o, k = s.old["com"], c["k"]
            wide = k * blocks(s.L, k)
            s.rho, mu = n.stream(key, max(wide, s.L), "rho"), n.stream(key, r * o["k"], "mu")
            s.rho_pts = deal(("rho", "old"), "H", lane(s.rho[:s.L], o["k"]), deg(o), s.L // o["k"])
            deal(("mu", 0), "H", lane(mu, o["k"]), deg(o), r)
            deal(("rho", "new"), "new", lane(s.rho[:wide], k), deg(c), wide // k)
            rest = [n.stream(key, len(mu), "part", i) if s.has("mask law") else mu * 0 for i in range(1, k)]
            deal(("masks", 0), "new", dict(zip(slots(k), [mu - total(rest + [mu * 0])] + rest)), deg(c) + k - 1, len(mu))
        for g in s.gd:
            for x, (_, d, _) in s.classes(g).items():
                deal(("blind", g, x), g, {}, d, r)
        return s.tell("deal", told)

    @stage("reply", "told", "parts")
    def deal(s, reply, told, parts):
        s.turn("deal", "rows")
        s.got, out = s.told("deal", reply, told, parts), {}
        sent = lambda x: {p for p, v in s.got.items() if x in v}
        D = {("new", i) for i in s.t["dealers"] if s.me[0] == "new"}
        s.test(each_dealer=D <= sent("row"), dealers_only=sent("row") <= D)
        rest = {("blind", g, x): set(s.grp[g]) for g in s.gd for x in s.classes(g)}
        rest |= {x: {("old", j) for j in s.t["S"]} for x in (("rho", "mu") if "H" in s.gd else ("rho", "masks") if s.me[0] == "new" and s.t["kind"] == "move" else ())}
        must(s.corrupt or {x for v in s.got.values() for x in v} <= {"row", *rest} and all(sent(x) == who for x, who in rest.items()))
        if s.me[0] == "new":
            s.col = {p[1]: v["row"] for p, v in s.got.items() if "row" in v}
            s.col = {i: at(s.col, i) for _, i in s.grp["new"]}
            out = {q: dict(point=s.col[q[1]]) for q in s.grp["new"] if q[1] not in s.t["dealers"] and q != s.me}
            if s.me[1] in s.t["dealers"]:
                s.row = s.net.poly(s.net.F(s.seed, "deal", s.id), ("row", 0), {}, deg(s.t["com"]), len(s.col[1]), list(s.col))
        if s.me in s.checkers():
            s.masks(out)
        return s.tell("rows", out)

    def checkers(s): return s.grp["new"] + [("lead", s.t["lead"])] if s.t["kind"] == "make" else []

    def masks(s, out):
        """With the points of rows, a checker gives its key to the engine under its digest, and an opener deals its mask. A replay gives the engine nothing."""
        t, n, key = s.t, s.net, s.net.F(s.seed, "deal", s.id)
        e = n.engine(s.id, t["com"]["f"]) if not n.quiet else dict(keys={}, under={}, tags={})
        e["keys"][s.me], e["under"][s.me] = s.kappa, (s, s.dl)
        if s.me[0] == "new" and s.me[1] in t["openers"]:
            s.R, s.tau = n.stream(key, NT, "R"), {v: n.stream(key, n.r, "tau", v) for v in s.checkers()}
            e["tags"][s.me] = dict(R=s.R, tau=s.tau)
            pts = n.poly(key, ("R", 0), {0: s.R}, t["com"]["f"], NT, [spot(n, t, "base", q) for q in s.grp["base"]])
            out.update({q: out.get(q, {}) | dict(R=pts[spot(n, t, "base", q)]) for q in s.grp["base"]})

    def cell(s, a, b, v): return H("cell", s.id, a, b, s.salt("cell", a, b), v)

    @stage("reply", "told", "parts")
    def rows(s, reply, told, parts):
        s.turn("rows", "pairs")
        e = s.net.runs[s.id] if "base" in s.gd and not s.net.quiet else None
        must(s.corrupt or not e or all(v in e["under"] and (e["under"][v][0].corrupt or e["under"][v][1] == s.dl) for v in s.checkers()))      # a key from each checker, under the own digest
        got = s.told("rows", reply, told, parts)
        (points, R), O = ({p: v[x] for p, v in got.items() if x in v} for x in ("point", "R")), {("new", i) for i in s.t["openers"] if "base" in s.gd}
        must(s.corrupt or {x for v in got.values() for x in v} <= {"point", "R"} and sorted(points) == [q for q in s.grp["new"] if q != s.me and s.me[0] == "new" and s.me[1] not in s.t["dealers"]])
        s.test(each_opener=O <= set(R), openers_only=set(R) <= O)
        s.got = s.got | {p: s.got.get(p, {}) | dict(R=v) for p, v in R.items()}
        for j in O if e else ():      # the engine multiplies the points that were dealt, and a missing one counts as zero
            e["dealt"].setdefault(j, {})[spot(s.net, s.t, "base", s.me)] = s, R.get(j, const([0] * NT))
        if points:
            s.row = {p[1]: v for p, v in points.items()} | {s.me[1]: s.col[s.me[1]]}
            s.test(row_fit=fits(s.row, deg(s.t["com"])))
        peers = [q for q in s.all if q != s.me and "old" not in (q[0], s.me[0]) and "new" in (q[0], s.me[0])]
        s.entry = {q: (H("pair key", s.id, pair(q, s.me), s.pairkey(q)),) + ((s.cell(s.me, q, s.row[q[1]]), s.cell(q, s.me, s.col[q[1]])) if q[0] == s.me[0] else ()) for q in peers}
        s.entry |= {} if s.has("pieces with keys") else {("pieces", 0): s.marks}
        return s.out("pairs", s.entry, s.dl)

    @stage("reply")
    def pairs(s, reply):
        s.turn("pairs", "dealt")
        body = s.listing(reply, "pairs", s.entry)
        s.test(pairs_equal=all(body[q][s.me] == x[:1] + x[:0:-1] for q, x in s.entry.items() if q[0] != "pieces"))
        return {g: s.out("dealt", None, d, g) for g, d in s.gd.items() if s.classes(g)}
