"""Parts of silent_norms_inputs.py that its three models share: ideal links, ideal commitments to vectors, sessions that end, and coins by commit and open."""
from _inputs_kit import *


class World(Net):
    """Links deliver only what was sent, in its session, direction and place. A root is a handle on a vector, and the holder of a root learns only whether a claim on the vector is true."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.links, n.roots, n.ideal = {}, {}, {}

    def commit(n, name, vector):
        root = n.rng.bytes(32)
        n.roots[root] = (name, wire(vector))
        return root

    def proves(n, root, name, claim): return root in n.roots and n.roots[root][0] == name and bool(claim(n.roots[root][1]))


class Member(Party):
    """A party with a key of links. A session is a dict in memory, and a failed check ends it."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.lk = net.rng.bytes(16)

    def form(s, rule):
        """For rules on how both sides form a value. A corrupt party forms it as its honest partner does."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def check(s, ses, **tests):
        try:
            s.need(**tests)
        except Refused:
            ses["dead"] = s.keeps("failure ends")
            raise

    def held(s, table, key):
        if key not in table:
            raise Refused("not held")
        return table[key]

    def fits(s, shape, *values):
        """The length of a value is formed."""
        if any(np.shape(x) != shape or np.asarray(x).dtype.kind not in "iu" for x in values):
            raise Refused("form")

    def send(s, ses, to, label, msg): s.net.links[ses["name"], s.lk, ses["lk"][to], repr(plain(label))] = wire(msg)
    def heard(s, ses, frm, label): return wire(s.held(s.net.links, (ses["name"], ses["lk"][frm], s.lk, repr(plain(label)))))

    # A coin. ctx is the dict of a batch or run, with its session "ses", its name, the party's own place "me" and the other places "rest".
    def ctx(s, name):
        c = s.held(s.ctxs, name)
        if c["ses"]["dead"] or c.get("dropped") and s.keeps("drop is final"):
            raise Refused("ended")
        return c

    def seal(s, c, use, who, salt, piece): return H("coin", c["name"], use, who if s.form("sender named") else 0, salt, piece)

    @step("name", "use")
    def coin_commit(s, name, use):
        c = s.ctx(name)
        if use in c["coins"]:
            raise Refused("twice")
        k = c["coins"][use] = dict(piece=s.fresh(), salt=s.fresh())
        return s.seal(c, use, c["me"], k["salt"], k["piece"])

    @step("name", "use", "coms")
    def coin_show(s, name, use, coms):
        c = s.ctx(name)
        k = s.held(c["coins"], use)
        s.need(all_commitments=set(coms) >= set(c["rest"]), commitments_once="shown" not in k)
        s.waits(c, use)
        k.setdefault("coms", {}).update(coms)
        k["shown"] = True
        return k["piece"], k["salt"]

    @step("name", "use", "opens", "coms?", "coin?")
    def coin_toss(s, name, use, opens, coms=None, coin=None):
        c = s.ctx(name)
        k = s.held(c["coins"], use)
        if "value" in k or "shown" not in k or not set(opens) >= set(c["rest"]):
            raise Refused("order")
        if not s.keeps("all commitments"):
            k["coms"] = {**(coms or {}), **k["coms"]}
        s.check(c["ses"], coin_opens=lambda: all(k["coms"].get(j) == s.seal(c, use, j, opens[j][1], opens[j][0]) for j in c["rest"]))
        k["value"] = tossed(c["name"], use, [k["piece"]] + [opens[j][0] for j in c["rest"]]) if coin is None or s.form("coin formed") else coin
        return True

    def coin(s, c, use): return s.held(s.held(c["coins"], use), "value")


def whole(*fields):
    """A step of a batch or a run. A step that refuses counts as not run, so what it has marked as done is taken back."""
    def mark(f):
        @functools.wraps(f)
        def run(s, name, **msg):
            c = s.ctxs.get(name, {})
            done = set(c.get("done", ()))
            try:
                return f(s, name=name, **msg)
            except Refused:
                if s.keeps("refusal undone"):
                    c["done"] = done
                raise
            except Exception:      # a form that no test covers: the step may have written or sent, so nothing goes on
                c.get("ses", {})["dead"] = True
                raise
        return step(*fields)(run)
    return mark


def tossed(name, use, pieces): return H("tossed", name, use, sum(int.from_bytes(p, "little") for p in pieces) % 2 ** 256)
def stream(coin, *label): return np.random.default_rng(list(flow(16, coin, label)))


def toss(ps, name, use, between=None, coin=None):
    """An honest relay of one coin among the parties ps, a dict by place. between runs once all pieces show, before anyone forms the coin."""
    coms = {j: p.coin_commit(name=name, use=use) for j, p in ps.items()}
    opens = {j: p.coin_show(name=name, use=use, coms={i: x for i, x in coms.items() if i != j}) for j, p in ps.items()}
    if None in opens.values():
        return False
    if between:
        between(tossed(name, use, [x[0] for x in opens.values()]), opens)
    more = {} if coin is None else dict(coin=coin)
    return all([p.coin_toss(name=name, use=use, opens={i: x for i, x in opens.items() if i != j}, **more) for j, p in ps.items()])


def grind(ps, cheat, name, use, wanted, how):
    """A cheater sees the other pieces and searches for a piece of its own. It commits late, opens another piece than it committed to, or commits again."""
    coms = {j: p.coin_commit(name=name, use=use) for j, p in ps.items()}
    opens = {j: p.coin_show(name=name, use=use, coms={i: x for i, x in coms.items() if i != j and not (how == "late" and i == cheat)}) for j, p in ps.items()}
    if None in opens.values():
        return False
    p, rest = ps[cheat], [x[0] for j, x in opens.items() if j != cheat]
    k = p.ctxs[name]["coins"][use]
    k["piece"] = next(x for x in (i.to_bytes(32, "little") for i in range(10 ** 6)) if wanted(tossed(name, use, rest + [x])))
    opens[cheat] = k["piece"], k["salt"]
    if how != "other":
        coms[cheat] = p.seal(p.ctxs[name], use, cheat, k["salt"], k["piece"])
    if how == "again" and None in [q.coin_show(name=name, use=use, coms={i: x for i, x in coms.items() if i != j}) for j, q in ps.items()]:
        return False
    return all([q.coin_toss(name=name, use=use, opens={i: x for i, x in opens.items() if i != j}, coms={cheat: coms[cheat]}) for j, q in ps.items()])
