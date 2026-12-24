"""Hosts of Pingo and of Glaze for second_hosts_inputs.py (Table 9a of proofs/second-committees.md).

Dealings, key generations, pools and tags are ideal. A response is c times the share, plus a nonce and pads under pair keys, and a sum is a signature if it fits the key.
The network picks the order of the parts of a drop, and it can hold a write back where a test and its write are not one act.
A host of Glaze files the digests of the reservation in the order of arrival, and a ciphertext opens under a listed key of its holder. So a second deal under a dealt key comes from the true dealer after its fall, unless a row names another dealer.
An approval counts for the list that it names, whichever dealer it names.
"""
from functools import partial as P

from _inputs_kit import *

SET = (0, 1, 2)


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.words, n.links, n.boxes = [], {}, {}      # words holds (list, message) for each approval that an application gave
        n.second, n.timed, n.noted = "D", False, False      # the dealer of the second deal; whether it waits for the second time of D; whether an approval by public key needs a note


make = World
point = lambda *a: int.from_bytes(H(*a), "big") % (PRIME - 1) + 1


def answer(n, i, share, pairs, nonce, msg, pool):
    """The commitment and the response of one signer."""
    y, c = n.stream(nonce, 1, "nonce")[0], point(msg, pool)
    pads = sum((n.stream(k, 1, "pad", pool, msg)[0] * (1 if i < j else -1) for j, k in pairs.items()), Lin())
    return dict(kind="response", i=i, y=y, z=n.show(y + share * c + pads))


def signed(n, key, cheats, parts, msg, pool):
    """The coordinator adds the parts of the corrupt signers. True if the sum is a signature under the key."""
    parts = [p[0] if isinstance(p, list) else p for p in parts]
    if None in parts:
        return False
    parts += [answer(n, i, e["share"], e["pairs"], H("known", i), msg, pool) for i, e in cheats.items()]
    return sum((p["z"] - p["y"] for p in parts), Lin()) == key * point(msg, pool)


def sharing(n, key):
    s = [n.stream(n.rng.bytes(32), 1, "share")[0] for _ in SET[1:]]
    s, k = [key - s[0] - s[1]] + s, {(i, j): n.rng.bytes(32) for i in SET for j in SET if i < j}
    return [dict(share=s[i], pairs={j: k[min(i, j), max(i, j)] for j in SET if j != i}, own=n.rng.bytes(32)) for i in SET]


# Glaze.
class Host(Party):
    PARTS = ("name", "entries", "approvals", 0, 1)

    def __init__(s, net, name):
        super().__init__(net, name)
        s.disk, s.held, s.later = dict(names=[], entries={}, approvals=[], open={}, count={}, digests=[]), None, []
        s.restart()

    def restart(s):
        s.procs, s.mem, s.later = [dict(loaded={}, pools={}, coins={}) for _ in range(2)], dict(open={}), []
        if s.keeps("start goes on"):
            for g in list(s.marks()):
                [s.sweep(g=g, part=p) for p in s.PARTS]

    def marks(s): return (s.disk if s.keeps("mark on disk") else s.mem)["open"]
    def under(s, g): return [x for x in s.disk["names"] if x[0] == g]

    def act(s, rule, write):
        """The write follows its test at once, unless the rule is dropped and the network holds it back."""
        s.later.append((rule, write)) if not s.keeps(rule) and s.held == rule else write()

    def resume(s):
        while s.later:
            s.later.pop(0)[1]()

    def file(s, name, number, entry, dealt):
        g = name[0]
        rivals = [(x, number) in s.disk["entries"] for x in s.under(g) if x != name]
        s.need(**(dict(one_deal=not any(rivals), any_party=all(rivals)) if dealt else dict(generated_too=not rivals)), drop_bars_take=g not in s.marks())

        def write():
            if s.keeps("take clears"):
                d, left = s.disk, lambda x, i: x[0] == g and (x not in s.disk["names"] or (x, i) not in s.disk["entries"])
                d["approvals"] = [a for a in d["approvals"] if not left(a[3], a[1])]
                for p in s.procs:
                    p.update(loaded={k: v for k, v in p["loaded"].items() if not left(*k)}, pools={k: v for k, v in p["pools"].items() if not left(v["name"], v["number"])},
                             coins={k: v for k, v in p["coins"].items() if not left(v["maker"], k[1])})
            name in s.disk["names"] or s.disk["names"].append(name)
            s.disk["entries"][name, number] = entry
        s.act("take act", write)
        return True

    @step("dealer", "digest")
    def reserve(s, dealer, digest):
        (dealer, digest) in s.disk["digests"] or s.disk["digests"].append((dealer, digest))
        return True

    def lapse(s, dealer):
        """The second time of this dealer has come. A digest stays while an entry stands under it."""
        held = {(k[0][1], H("reserve", k[0][1], e["pk"])) for k, e in s.disk["entries"].items()}
        s.disk["digests"] = [x for x in s.disk["digests"] if x[0] != dealer or x in held]

    @step("dealer", "tag", "pk", "holders", "number", "box", "g?")
    def take(s, dealer, tag, pk, holders, number, box, g=None):
        to, entry, digest, string = s.net.boxes[box]      # a ciphertext that its holder alone opens
        fits = [d for d, x in s.disk["digests"] if x == H("reserve", d, pk)]
        if tag != H(s.net.links[dealer, s.name], pk, holders, number, box) or to != s.name or dealer not in fits:
            raise Refused("base")
        name = (g if g and not s.keeps("g formed") else H("g", pk), dealer, holders)
        s.need(oldest_digest=fits[0] == dealer, entry_digest=digest == H("reserve", dealer, pk), entry_string=string == (holders, number), own_number=holders[number] == s.name, no_replace=(name, number) not in s.disk["entries"])
        return s.file(name, number, dict(entry, pk=pk), True)

    @step("kid", "pk", "number", "entry")
    def generated(s, kid, pk, number, entry):
        """The end of an ideal key generation. Its public key is fresh, since the host has a coin in the toss, and the network sees it before this step."""
        return s.file((H("g", pk), kid, ()), number, dict(entry, pk=pk), False)

    @step("proc", "name", "number")
    def load(s, proc, name, number):
        if name[0] in s.marks() and s.keeps("drop bars load"):
            if s.keeps("load goes on"):
                [s.sweep(g=name[0], part=p) for p in list(s.marks()[name[0]])]
            raise Refused("drop bars load")
        e = s.disk["entries"].get((name, number))
        if not e:
            raise Refused("base")
        s.need(load_name=name in s.disk["names"])
        if not name[2] and s.keeps("generated load"):      # the Load of a generated key drops each other key that the host holds under g, and passes beside nothing that a lost one has left
            if any(a[0] == name[0] and a[3] not in s.disk["names"] for a in s.disk["approvals"]):
                raise Refused("generated load")
            d, other = s.disk, [x for x in s.under(name[0]) if x != name].__contains__
            d.update(names=[x for x in d["names"] if not other(x)], entries={k: v for k, v in d["entries"].items() if not other(k[0])}, approvals=[a for a in d["approvals"] if not other(a[3])])
            for p in s.procs:
                p.update(loaded={k: v for k, v in p["loaded"].items() if not other(k[0])}, pools={k: v for k, v in p["pools"].items() if not other(v["name"])},
                         coins={k: v for k, v in p["coins"].items() if not other(v["maker"])})
        s.act("load act", lambda: s.procs[proc]["loaded"].update({(name, number): e}))
        return True

    @step("g", "dealer", "holders", "number", "msg")
    def approve(s, g, dealer, holders, number, msg):
        fit = [x for x in s.under(g) if (x[1] == dealer or not s.keeps("approval dealer")) and (x[2] == holders or not s.keeps("approval list"))]
        if not fit:
            raise Refused("approval dealer" if all(x[1] != dealer for x in s.under(g)) else "approval list")
        s.need(approval_entry=any((x, number) in s.disk["entries"] for x in fit), drop_bars_approval=g not in s.marks())
        s.act("approve act", lambda: s.disk["approvals"].extend((g, number, msg, x) for x in fit))
        return True

    @step("proc", "name", "number", "pool", "source")
    def engine(s, proc, name, number, pool, source):
        """A session of the engine gives coins. The network picks the bytes of the source, and the count keeps them apart."""
        e = s.procs[proc]["loaded"].get((name, number))
        if not e:
            raise Refused("base")
        g = H("g", e["pk"])
        s.disk["count"][g, number] = k = s.disk["count"].get((g, number), 0) + 1
        s.procs[proc]["coins"][g, number, pool] = dict(nonce=s.net.F(e["own"], g, number, k, source), maker=name, read=e["own"])
        return True

    @step("proc", "name", "number", "pool")
    def pool(s, proc, name, number, pool):
        p = s.procs[proc]
        e = p["loaded"].get((name, number))
        coins = e and p["coins"].pop((H("g", e["pk"]), number, pool), None)
        if not coins:
            raise Refused("base")
        s.need(one_entry=coins["read"] == e["own"])
        p["pools"][pool] = dict(e, number=number, name=name, **coins)
        return coins["read"] != e["own"]

    @step("proc", "pool", "msg")
    def reveal(s, proc, pool, msg):
        q = s.procs[proc]["pools"].pop(pool, None)
        if not q or not any(a[0] == H("g", q["pk"]) and a[2] == msg and (a[1] == q["number"] or not s.keeps("approval number")) and (a[3] == q["name"] or not s.keeps("reveal name"))
                         for a in s.disk["approvals"]):
            raise Refused("base")
        return answer(s.net, q["number"], q["share"], q["pairs"], q["nonce"], msg, pool)

    @step("name")
    def drop(s, name):
        s.need(drop_name=name in s.disk["names"])
        s.marks()[name[0]] = list(s.PARTS)
        if s.keeps("drop ends loads"):
            s.later = [x for x in s.later if x[0] != "load act"]
        return True

    @step("g", "part")
    def sweep(s, g, part):
        left = s.marks().get(g)
        if left is None or part not in left:
            raise Refused("base")
        d = s.disk
        if part == "name":
            d["names"] = [x for x in d["names"] if x[0] != g]
            if not s.keeps("count stays"):
                d["count"] = {k: v for k, v in d["count"].items() if k[0] != g}
        if part == "entries" and s.keeps("drop entries"):
            d["entries"] = {k: v for k, v in d["entries"].items() if k[0][0] != g}
        if part == "approvals" and s.keeps("drop approvals"):
            d["approvals"] = [a for a in d["approvals"] if a[0] != g]
        if part in (0, 1) and (part == 0 or s.keeps("each process")):
            p = s.procs[part]
            for what, of in (("loaded", lambda k, v: k[0][0]), ("pools", lambda k, v: v["name"][0]), ("coins", lambda k, v: k[0])):
                if s.keeps("drop " + what):
                    p[what] = {k: v for k, v in p[what].items() if of(k, v) != g}
        left.remove(part)
        left or s.marks().pop(g)
        return True


class Deal:
    """With no pk, the protected key, which is dealt or, with no dealer, generated. Else the dealer copies the public key and knows all that it hands out."""

    def __init__(d, n, dealer, holders, pk=None):
        d.n, d.dealer, d.holders, d.pk, d.key = n, dealer, tuple(holders), pk or n.rng.bytes(32), None
        if pk:
            d.entries = [dict(share=Lin(7 + i), pairs={j: H("pair", dealer, min(i, j), max(i, j)) for j in SET if j != i}, own=H("own", dealer, i)) for i in SET]
            n.show(d.entries)
        else:
            d.key = n.secret(1)[0]
            d.entries = sharing(n, d.key)
        d.g = H("g", d.pk)
        d.name = (d.g, dealer, d.holders) if dealer else (d.g, n.rng.bytes(32), ())

    def reserve(d, h): return h.reserve(dealer=d.dealer, digest=H("reserve", d.dealer, d.pk))

    def box(d, h, i):
        x = H("box", d.dealer, d.holders, d.pk, h.name, i, bool(d.key))
        d.n.boxes[x] = (h.name, d.entries[i], H("reserve", d.dealer, d.pk), (d.holders, i))
        return x

    def give(d, h, i=0, box=None, **more):
        if not d.dealer:
            return h.generated(kid=d.name[1], pk=d.pk, number=i, entry=d.entries[i])
        if d.n.timed and d.dealer == "E":
            h.lapse("D")
            d.n.timed = "past"
        if d.n.timed == "past" and d.dealer == "D":
            return      # an honest dealer sends nothing after its second time
        d.reserve(h)
        k, box = d.n.links.setdefault((d.dealer, h.name), d.n.rng.bytes(32)), box or d.box(h, i)
        return h.take(dealer=d.dealer, tag=H(k, d.pk, d.holders, i, box), pk=d.pk, holders=d.holders, number=i, box=box, **more)

    def load(d, h, proc=0, i=0): return h.load(proc=proc, name=d.name, number=i)

    def ready(d, h, proc=0, i=0, pool="p", source=b"s"):
        return h.engine(proc=proc, name=d.name, number=i, pool=pool, source=source) and h.pool(proc=proc, name=d.name, number=i, pool=pool) is not None

    def approve(d, h, msg="m", i=0):
        d.n.words.append((d.holders, msg))
        return h.approve(g=d.g, dealer=d.name[1], holders=d.name[2], number=i, msg=msg)

    def drop(d, h, parts=Host.PARTS):
        h.drop(name=d.name)
        d.sweep(h, parts)

    def sweep(d, h, parts): [h.sweep(g=d.g, part=p) for p in parts]


def scene(n, dealer=None, holders=("H", "x", "y"), born=False):
    """The host H holds party 0 of the live key, and the parties 1 and 2 are corrupt. The dealer D reserves this key before it shows, unless the key is generated."""
    h, A = Host(n, "H"), Deal(n, None if born else "D", ("H", "a", "b"))
    born or A.reserve(h)
    n.show(A.entries[1:])
    return h, A, Deal(n, dealer or n.second, holders, A.pk)


def another(play, timed=False):
    """The same play, with another dealer for the second deal. With timed it deals after the second time of D."""
    def run(n):
        n.second, n.timed = "E", timed
        return play(n)
    return run


def forged(h, A, msg="m"):
    """Each process tries its live pool, then a new one on all that is loaded, and then one on all that loads."""
    cheats, out = {i: A.entries[i] for i in (1, 2)}, False
    for p in ("p", "late", "last"):
        for proc in (0, 1):
            p == "last" and A.load(h, proc)
            p == "p" or A.ready(h, proc, pool=p)
            out |= signed(h.net, A.key, cheats, [h.reveal(proc=proc, pool=p, msg=msg)], msg, p)
    return out and (A.holders, msg) not in h.net.words


def beside(n, i=0, told=False, **k):
    """The live deal is held, and the second deal comes."""
    h, A, B = scene(n, **k)
    A.give(h), A.load(h), A.ready(h)
    B.give(h, i, **(dict(g=H("another")) if told else {}))
    B.approve(h, i=i)
    return forged(h, A)


def relay(n, **k):
    """The true message is held back, and the second dealer sends the recorded ciphertext of the live entry on its own link."""
    h, A, B = scene(n, **k)
    B.give(h, box=A.box(h, 0)), B.load(h), B.ready(h), B.approve(h)
    return forged(h, A)


def lose(h, X, name=True, entry=True):
    entry and h.disk["entries"].pop((X.name, 0), None)
    name and X.name in h.disk["names"] and h.disk["names"].remove(X.name)


def after_loss(n, how):
    """An entry is lost with no drop, while its approval or its pool lives on. Or the name alone is lost, while the entry stays."""
    h, A, B = scene(n, born=how == "generated")
    if how in ("false", "generated"):
        B.give(h), B.approve(h), lose(h, B), A.give(h)
    elif how == "name":
        A.give(h), lose(h, A, entry=False), B.give(h), B.approve(h)
    else:
        A.give(h), A.load(h), A.ready(h), lose(h, A), B.give(h), B.approve(h)
    return forged(h, A)


def back(n):
    """The second deal comes first and its name alone is lost. The live deal comes, and then the second one at another party, which brings the name back to the entry that stayed."""
    h, A, B = scene(n, holders=("H", "H", "y"))
    B.give(h, 0), lose(h, B, entry=False), A.give(h), B.give(h, 1), B.approve(h, i=0)
    return forged(h, A)


def ahead_of(n, how=None):
    """The live key is generated. A deal under its public key reaches the host before the last step of the run. It is approved before or after the Load, or it is approved and lost before the Load."""
    h, A, B = scene(n, born=True)
    B.give(h), A.give(h)
    how == "late" and A.load(h)
    B.approve(h)
    how == "lost" and lose(h, B)
    return forged(h, A)


def after_live(n, proc=0, pool=True, parts=Host.PARTS, between=None):
    """The live key is dropped, in whole or in part, and the second deal comes."""
    h, A, B = scene(n)
    A.give(h), A.load(h, proc)
    pool and A.ready(h, proc)
    A.drop(h, parts)
    between and between(h, A)
    B.give(h), B.approve(h)
    return forged(h, A)


def reload(h, A): A.load(h, 0), A.sweep(h, ("name", "entries", "approvals", 1))


def after_false(n, how):
    """The second deal comes first and is dropped."""
    h, A, B = scene(n)
    B.give(h)
    if how == "late":
        B.drop(h, ("approvals",)), B.approve(h), B.sweep(h, Host.PARTS)
    if how == "held":
        h.held = "approve act"
    if how in ("whole", "held", "crash"):
        B.approve(h), B.drop(h, ("name", "entries") if how == "crash" else Host.PARTS)
    if how == "crash":
        h.restart()
    A.give(h), h.resume()
    return forged(h, A)


def inside(n):
    """The live key comes while the drop of the second deal is open."""
    h, A, B = scene(n)
    B.give(h), B.approve(h), B.drop(h, ("name", "entries")), A.give(h)
    first = forged(h, A)
    B.sweep(h, Host.PARTS)
    return first or forged(h, A)


def race(n, how, loss=False):
    """The network holds back the write of a taking, or of a load of the live key, which is then dropped or lost."""
    h, A, B = scene(n)
    h.held = how
    A.give(h)
    if how == "load act":
        A.load(h, 1), lose(h, A) if loss else A.drop(h)
    B.give(h), h.resume(), B.approve(h)
    return forged(h, A)


def coins(n, how, on=False):
    """Coins of a session under the second deal reach a pool of the live key. The play stops there, or goes on to a Reveal, which shows the key since coins and nonce are one value here."""
    h, A, B = scene(n, **(dict(holders=("H", "a", "b")) if how == "same" else {}))
    how in ("drop", "loss", "same") or A.give(h)
    if how == "told":
        B.name = (H("another"),) + B.name[1:]
    B.give(h, **(dict(g=B.name[0]) if how == "told" else {})), B.load(h), h.engine(proc=0, name=B.name, number=0, pool="p", source=b"s")
    how == "drop" and (B.drop(h), A.give(h))
    how in ("loss", "same") and (lose(h, B, how == "loss"), A.give(h))
    A.load(h)
    got = h.pool(proc=0, name=A.name, number=0, pool="p")
    if on:
        A.approve(h), h.reveal(proc=0, pool="p", msg="m")
        return n.fixes()
    return got


def again(n):
    """The live key is dropped and its entry comes again. The source repeats, and both messages are approved."""
    h, A, B = scene(n)
    for msg in ("m1", "m2"):
        A.give(h), A.load(h), A.ready(h), A.approve(h, msg), h.reveal(proc=0, pool="p", msg=msg), A.drop(h)
    return n.fixes()


def ahead(n):
    """Both messages are approved before the first drop, and the source repeats."""
    h, A, B = scene(n)
    A.give(h), A.load(h), A.approve(h, "m1"), A.approve(h, "m2")
    for msg in ("m1", "m2"):
        A.ready(h), h.reveal(proc=0, pool="p", msg=msg), A.drop(h)
    return n.fixes()


def lost(n, how):
    """The live share goes, or cannot come."""
    h, A, B = scene(n, **(dict(holders=("H", "a", "b")) if how == "replace" else {}))
    if how == "stuck":
        B.give(h), B.drop(h, ("name",)), h.restart()
    if how == "late":
        B.give(h), B.drop(h)
    A.give(h) or (A.load(h), A.give(h))
    how == "replace" and B.give(h)
    how == "late" and B.drop(h)
    A.load(h), A.ready(h), A.approve(h)
    return not signed(n, A.key, {i: A.entries[i] for i in (1, 2)}, [h.reveal(proc=0, pool="p", msg="m")], "m", "p")


def two(n, restart):
    """An honest run: one host holds two parties of the deal, a second key is dropped and the host restarts."""
    A, h, k = Deal(n, "D", ("H", "H", "K")), Host(n, "H"), Host(n, "K")
    C, who = Deal(n, "E", ("H", "x", "y")), [(h, 0), (h, 1), (k, 2)]
    ok = all([A.give(x, i) for x, i in who] + [C.give(h), C.load(h), C.approve(h)])
    C.drop(h, ("name", 0) if restart else Host.PARTS)
    restart and h.restart()
    ok &= all([A.load(x, i % 2, i) and A.ready(x, i % 2, i) and A.approve(x, i=i) for x, i in who]) and bool(C.give(h))
    return ok and signed(n, A.key, {}, [x.reveal(proc=i % 2, pool="p", msg="m") for x, i in who], "m", "p") and not n.fixes()


def generates(n):
    """An honest run: a generated key signs, and a later deal under its public key is refused."""
    h, A, B = scene(n, born=True)
    ok = A.give(h) and not B.give(h) and A.load(h) and A.ready(h) and A.approve(h)
    return ok and signed(n, A.key, {i: A.entries[i] for i in (1, 2)}, [h.reveal(proc=0, pool="p", msg="m")], "m", "p") and not n.fixes()


born = [P(ahead_of, how=h) for h in (None, "late", "lost")]
glaze = [
    ("one deal", "one deal for each g at a party: a forgery", [beside]),
    ("one deal, oldest digest", "this and the order of digests: the same, by another dealer", [another(beside)]),
    ("any party, approval number", "over all parties, and an approval for one party: the same", [P(beside, i=1, holders=("x", "H", "y"))]),
    ("any party", "over all parties alone: the same, after a loss of the name alone", [back]),
    ("generated too, generated load", "also at the end of a key generation, and the tests of its Load on other keys: the same, under a generated key", born),
    ("approval dealer, approval list", "an approval names the deal that is held: the same, on a word for another dealer", [another(beside)]),
    ("approval list", "its list, after a fall of the dealer: the same", [beside]),
    ("take act", "a taking is one act: the same", [P(race, how="take act")]),
    ("load act", "a load is one act: the same, after a loss", [P(race, how="load act", loss=True)]),
    ("load act, drop ends loads", "this, and a drop ends each load that has begun: the same, after a drop", [P(race, how="load act")]),
    ("approve act", "the filing of an approval is one act: the same", [P(after_false, how="held")]),
    ("drop approvals", "a drop takes approvals: the same", [P(after_false, how="whole")]),
    ("drop pools", "pools: the same", [after_live]),
    ("drop loaded", "all that was loaded: the same", [P(after_live, pool=False)]),
    ("each process", "in each process: the same", [P(after_live, proc=1)]),
    ("drop bars take, drop bars approval", "no taking and no approval while a drop is open: the same", [P(after_live, proc=1, parts=("name",))]),
    ("drop bars load", "no load: the same", [P(after_live, parts=(0,), between=reload)]),
    ("drop bars approval", "no approval: the same", [P(after_false, how="late")]),
    ("mark on disk", "the mark outlasts a restart: the same", [P(after_false, how="crash")]),
    ("take clears", "a write ends what a lost entry has left: the same", [P(after_loss, how=h) for h in ("live", "false")]),
    ("take clears, generated load", "this, and the tests at the Load of a generated key: the same, under such a key", [P(after_loss, how="generated")]),
    ("load name", "a load under the name that is held: the same, after a loss of the name alone", [P(after_loss, how="name")]),
    ("load name, drop entries", "this, and a drop takes entries on disk: the same", [P(after_live, pool=False)]),
]
free = ("take act", "load act", "load act, drop ends loads", "drop pools", "drop loaded", "each process", "drop bars load", "take clears")
bound = [ps[-1] for r, _, ps in glaze if r not in free[:-1] and "generated" not in r and "oldest" not in r and not r.startswith("approval")]
glaze = [(r, t + ", also by another dealer after the second time", ps + [another(ps[0], True)]) if r in free else (r, t, ps) for r, t, ps in glaze]
on_drops = [(r, p) for r, _, p in glaze if r.startswith(("drop", "each", "mark"))]
glaze = [(r + ", take clears", "[and a taking that clears nothing] " + t, p) if (r, p) in on_drops else (r, t, p) for r, t, p in glaze]
glaze = [(r if r.startswith("approval") else r + ", reveal name", t if r.startswith("approval") else "[and no name at Reveal] " + t, p) for r, t, p in glaze]
guards = ", ".join(sorted({x for r, _, _ in glaze if "reveal name" in r for x in r.split(", ")} - {"reveal name"} | {"g formed", "drop coins", "drop name", "start goes on", "load goes on"}))
named = [p for r, _, ps in glaze for p in ps]
glaze += [
    ("entry string", "list and number come from the ciphertext: a forgery, on a recorded one, after a fall of the dealer", [relay]),
    ("entry digest, entry string", "these and the digest on the dealer: the same, by another dealer after the second time", [another(relay, True)]),
    ("drop coins, take clears, one entry", "[step] [and no test that coins come from the entry of the pool] a drop takes coins, and a taking clears: a pool takes the coins of another deal", [P(coins, how="drop")]),
    ("take clears, one entry", "[step] [and no such test] a taking clears: the same, after a loss", [P(coins, how=h) for h in ("loss", "same")]),
    ("g formed, one entry", "[step] [and no such test] g is formed: the same", [P(coins, how="told")]),
    ("one deal, one entry", "[step] [and no such test] one deal for each g at a party: the same", [P(coins, how="both")]),
    *[(r + ", one entry", "[step] [and no such test] %s, and the play on coins goes on: the key, in this toy" % t, [P(coins, how=h, on=True) for h in hows])
      for r, t, hows in (("drop coins, take clears", "the drop of coins and clearing", ["drop"]), ("take clears", "clearing", ["loss", "same"]), ("g formed", "a formed g", ["told"]), ("one deal", "one deal", ["both"]))],
    ("count stays", "the count of the hedge stays: the key, on a source that repeats", [again]),
    ("no replace", "[limit] an entry replaces none: the share is lost", [P(lost, how="replace")]),
    ("drop name", "[limit] a drop names its deal: the same", [P(lost, how="late")]),
    ("start goes on, load goes on", "[limit] a start ends an open drop, and so does a load: the key cannot come", [P(lost, how="stuck")]),
]
tries = [another(beside), beside, P(beside, i=1, holders=("x", "H", "y")), P(beside, dealer="E", holders=("H", "a", "b")), P(beside, i=1, holders=("H", "a", "b")), P(beside, told=True),
         after_live, P(after_live, pool=False), P(after_false, how="whole"), ahead_of]
dealt = [ps[0] for r, _, ps in glaze if "reveal name" in r and "generated" not in r] + [P(after_loss, how="false")]
crossings = [P(coins, how=h, on=x) for h in ("drop", "loss", "same", "told", "both") for x in (False, True)]
glaze_idle = [("reveal name", "the name at Reveal alone", named + [relay, another(relay, True)]),
              ("entry digest", "the digest on the dealer alone, where a word for the same list counts as an approval", [another(p, True) for p in (relay, P(relay, holders=("H", "a", "b")))]),
              ("entry digest, entry string", "digest and string, for another dealer before the second time", [another(relay)]),
              (guards.replace("oldest digest", "reveal name"), "all rules on g, acts, drops and clearing and the name at Reveal, for another dealer while the digest of the true one stands first", [another(p) for p in dealt]),
              (guards.replace("oldest digest", "reveal name"), "the same rules, for another dealer after the second time, where an entry of the live key stands or has not come", [another(p, True) for p in bound]),
              ("generated too, reveal name", "the test at the end of a key generation and the name at Reveal, beside the tests of its Load", born),
              ("generated load, reveal name", "the tests of this Load and the name at Reveal, beside this test and clearing", born + [P(after_loss, how="generated")]),
              ("take clears, reveal name", "clearing and the name at Reveal, for a generated key", [P(after_loss, how="generated")]),
              ("load act, reveal name", "one act for a load and the name at Reveal, where a drop ends the load", [P(race, how="load act")]),
              (guards, "all rules on g, acts, drops and clearing, for coins of another entry, beside the test on the entry", crossings),
              ("one entry", "this test alone", crossings),
              ("start goes on", "the end of an open drop at a start alone", [P(lost, how="stuck")]),
              ("load goes on", "its end at a load alone", [P(lost, how="stuck")]),
              (guards, "all rules on g, acts, drops and clearing at once but the count of the hedge, beside the name at Reveal, for a forgery or the key", named + tries + [again, ahead])]
losses = [P(after_loss, how=h) for h in ("false", "live", "generated", "name")] + [back]
glaze_idle += [(r + ", reveal name", t + ", and no name at Reveal", tries + losses) for r, t in (
    ("approval number", "the number in an approval"), ("approval dealer", "the dealer in an approval, where a word for the same list counts as an approval"), ("approval entry", "an entry at the number of an approval"), ("own number", "the number of a party of this host"))]
glaze_idle += [(r + ", reveal name", t + ", in plays with no loss, and no name at Reveal", tries) for r, t in (("any party", "the test over all parties"), ("drop entries, take clears", "dropping entries on disk and clearing"))]
glaze_idle.append((", ".join(sorted({x for r, _ in on_drops for x in r.split(", ")} | {"drop entries", "drop coins", "drop name", "drop ends loads", "start goes on", "load goes on"})) + ", reveal name",
                   "all rules on drops at once but the count of the hedge, and the name at Reveal, beside the name at a load and a taking that clears, for a forgery or the key",
                   [p for _, ps in on_drops for p in ps] + [P(after_live, pool=False)] + losses + [again, ahead]))
glaze_idle.append(("drop bars take, take clears, reveal name", "the bar on a taking and clearing, in plays with no loss, and no name at Reveal", [P(after_live, proc=1, parts=x, between=lambda h, A: None) for x in (("name",), ("name", "entries"))] + [inside]))
glaze_honest = [P(two, restart=r) for r in (False, True)] + [generates] + [lambda n, how=how: not lost(n, how) for how in ("replace", "late", "stuck")]


# Pingo.
class Machine(Party):
    def __init__(s, net, name, by_key=False, corrupt=False):
        super().__init__(net, name, corrupt)
        s.sk, s.vk = net.pair("sig")
        s.by_key, s.disk = by_key, dict(seed=True, lists={}, strings={}, certs={}, notes={})
        s.restart()

    def restart(s): s.runs, s.loaded, s.pools, s.words = {}, {}, {}, []

    @step("keys")
    def describe(s, keys):
        s.disk["lists"][H("did", keys)] = keys
        return True

    @step("did", "run")
    def start(s, did, run):
        keys = s.disk["lists"].get(did)
        if not keys or s.vk not in keys or not s.disk["seed"]:
            raise Refused("base")
        s.runs[run] = (did, keys.index(s.vk))
        return True

    @step("run", "record", "seeds")
    def end(s, run, record, seeds):
        """Step 13, on the output of an ideal run."""
        if run not in s.runs:
            raise Refused("base")
        i, kid = s.runs.pop(run)[1], H("kid", record)
        s.disk["strings"][kid, i] = dict(record=record, seeds=seeds)
        return dict(sig=s.net.sign(s.sk, kid, i))

    @step("i", "record", "seeds")
    def hand(s, i, record, seeds):
        """A string from another hand."""
        s.need(own_strings=False)
        s.disk["strings"].setdefault((H("kid", record), i), dict(record=record, seeds=seeds))
        return True

    @step("kid", "i", "cert")
    def load(s, kid, i, cert):
        x = s.disk["strings"].get((kid, i))
        keys = x and s.disk["lists"].get(x["record"][0])
        if not keys or not all(s.net.valid(k, c, kid, j) for j, (k, c) in enumerate(zip(keys, cert, strict=True))):
            raise Refused("base")
        s.loaded[kid, i] = x
        return True

    @step("group", "did", "kid", "i")
    def named(s, group, did, kid, i):
        """group is the description on whose channel the name comes."""
        x = s.loaded.get((kid, i))
        if did not in s.disk["lists"] or not x:
            raise Refused("base")
        s.need(own_group=group == did, kid_under_did=x["record"][0] == did, own_place=s.disk["lists"][did][i] == s.vk)
        s.disk["notes"][did, i] = (kid, i)
        for k, y in list(s.disk["strings"].items()):
            if k[0] != kid and (y["record"][0] == did or not s.keeps("wipe did")):
                del s.disk["strings"][k]
        if not s.keeps("seed stays") or [d for d, keys in s.disk["lists"].items() if s.vk in keys] == [did]:
            s.disk["seed"], s.runs = False, {}
        return True

    @step("did", "i", "msg", "pk?", "kid?")
    def approve(s, did, i, msg, pk=None, kid=None):
        if s.by_key:
            if s.net.noted and (did, i) not in s.disk["notes"]:
                raise Refused("base")
            s.need(loaded_record=any(x["record"][:2] == (did, pk) for x in s.loaded.values()))
            s.words.append((pk, msg))
        elif kid and not s.keeps("kid from note"):
            s.words.append(((kid, i), msg))
        elif (did, i) in s.disk["notes"]:
            s.words.append((s.disk["notes"][did, i], msg))
        else:
            raise Refused("kid from note")
        return True

    @step("kid", "i", "pool", "msg")
    def reveal(s, kid, i, pool, msg):
        x = s.loaded.get((kid, i))
        if not x or ((x["record"][1] if s.by_key else (kid, i)), msg) not in s.words:
            raise Refused("base")
        return answer(s.net, i, x["seeds"]["share"], x["seeds"]["pairs"], s.fresh(), msg, pool)


class Born:
    """An ideal key generation. A run with an honest line ends under a fresh public key."""

    def __init__(k, n, ms, pk=None, stop=False, name=True):
        k.n, k.ms, k.keys, k.name = n, ms, tuple(m.vk for m in ms), name
        k.did, k.run, k.key = H("did", k.keys), n.rng.bytes(16), n.secret(1)[0] if sum(m.corrupt for m in ms) < 2 else Lin(5)
        assert not pk or all(m.corrupt for m in ms)
        k.pk, k.seeds = pk or n.rng.bytes(32), sharing(n, k.key)
        k.record = (k.did, k.pk, k.run)
        k.kid = H("kid", k.record)
        [(m.describe(keys=k.keys), m.start(did=k.did, run=k.run)) for m in ms]
        n.show([x for m, x in zip(ms, k.seeds) if m.corrupt])
        stop or k.end()

    def end(k):
        out = [m.end(run=k.run, record=k.record, seeds=x) for m, x in zip(k.ms, k.seeds)]
        k.cert = None if None in out else [x["sig"] for x in out]
        return k.cert and all([m.load(kid=k.kid, i=i, cert=k.cert) and (not k.name or m.named(group=k.did, did=k.did, kid=k.kid, i=i)) for i, m in enumerate(k.ms) if not m.corrupt])

    def approve(k, m, i, msg="m", **names):
        k.n.words.append((k.keys, msg))
        return m.approve(did=k.did, i=i, msg=msg, **names)

    def signs(k, msg="m"):
        parts = [m.reveal(kid=k.kid, i=i, pool="p", msg=msg) for i, m in enumerate(k.ms) if not m.corrupt]
        return signed(k.n, k.key, {i: k.seeds[i] for i, m in enumerate(k.ms) if m.corrupt}, parts, msg, "p")


def lists(n, by_key=False, stop=False):
    """Two honest machines and a cheater hold the protected key. Each honest machine is also told a list of its own."""
    ms = [Machine(n, "h0", by_key), Machine(n, "h1", by_key), Machine(n, "c", corrupt=True)]
    foes = lambda k: [Machine(n, "x", corrupt=True) for _ in range(k)]
    near = [[m] + foes(2) if i == 0 else foes(1) + [m] + foes(1) for i, m in enumerate(ms[:2])]
    [m.describe(keys=tuple(x.vk for x in u)) for m, u in zip(ms, near)]
    return ms[:2], Born(n, ms, stop=stop), near, foes


def crossed(n, how, by_key=False, noted=False):
    """Each honest operator approves the message for another list only."""
    n.noted = noted
    hs, K, near, foes = lists(n, by_key)
    for i, h in enumerate(hs):
        if how in ("handed", "unloaded", "listed"):
            U = Born(n, foes(3), K.pk)
            if how == "listed":      # the record names a list with a line of this machine, whose signature the certificate lacks
                U.keys = tuple(m.vk for m in near[i])
                U.did = H("did", U.keys)
                U.record = (U.did, K.pk, U.run)
                U.kid = H("kid", U.record)
                U.cert = [n.sign(m.sk, U.kid, j) if m.corrupt else H("made up") for j, m in enumerate(near[i])]
            h.describe(keys=U.keys)
            if how != "unloaded":
                h.hand(i=i, record=U.record, seeds=U.seeds[i]), h.load(kid=U.kid, i=i, cert=U.cert), h.named(group=U.did, did=U.did, kid=U.kid, i=i)
        else:
            U = Born(n, near[i], stop=how == "named")
            how == "named" and h.named(group=U.did, did=U.did, kid=K.kid, i=i)
        U.approve(h, i, **(dict(pk=K.pk) if by_key else dict(kid=K.kid) if how == "told" else {}))
    return (K.signs() or n.fixes()) and (K.keys, "m") not in n.words


def twin(n):
    """Machine 0 is handed a string for number 1 under the true kid, and approves at both numbers. Machine 1 approves nothing."""
    hs, K, near, foes = lists(n)
    h, parts = hs[0], []
    h.hand(i=1, record=K.record, seeds=Born(n, foes(3)).seeds[1]), h.load(kid=K.kid, i=1, cert=K.cert)
    for i in (0, 1):
        h.named(group=K.did, did=K.did, kid=K.kid, i=i), K.approve(h, i), parts.append(h.reveal(kid=K.kid, i=i, pool="p", msg="m"))
    return signed(n, K.key, {2: K.seeds[2]}, parts, "m", "p") or n.fixes()


def wiped(n):
    hs, K, near, _ = lists(n)
    Born(n, near[0])
    hs[0].restart()
    return not hs[0].load(kid=K.kid, i=0, cert=K.cert)


def renamed(n):
    """Two keys are certified on the protected list. Before its group names one, a stranger names the other."""
    hs, K, near, _ = lists(n, stop=True)
    spare, K.name = Born(n, K.ms, name=False), False
    K.end()
    hs[0].named(group=H("did", tuple(x.vk for x in near[0])), did=K.did, kid=spare.kid, i=0)
    hs[0].restart()
    return not hs[0].load(kid=K.kid, i=0, cert=K.cert)


def moved(n):
    """Machine 0 is handed a string for number 1 under the true kid, which is then noted."""
    hs, K, near, foes = lists(n)
    hs[0].hand(i=1, record=K.record, seeds=Born(n, foes(3)).seeds[1]), hs[0].load(kid=K.kid, i=1, cert=K.cert), hs[0].named(group=K.did, did=K.did, kid=K.kid, i=1)
    [K.approve(h, i) for i, h in enumerate(hs)]
    return not K.signs()


def ended(n):
    hs, K, near, _ = lists(n, stop=True)
    Born(n, near[0])
    return not K.end()


def plain_run(n, by_key):
    hs, K, near, _ = lists(n, by_key)
    U = [Born(n, u) for u in near]
    for i, h in enumerate(hs):
        h.restart(), h.load(kid=K.kid, i=i, cert=K.cert), K.approve(h, i, **(dict(pk=K.pk) if by_key else {}))
    return K.signs() and not n.fixes() and all(u.cert for u in U)


pingo = [
    ("kid under did", "the kid that a group names has loaded under its did: a forgery", [P(crossed, how="named")]),
    ("kid from note", "kid comes from the note of the caller: the same", [P(crossed, how="told")]),
    ("own strings", "approvals by public key, strings of own runs only: the same, on a word for a list with no line of the machine", [P(crossed, how="handed", by_key=True)]),
    ("own strings, own place", "this and the own place in a note, where such an approval also needs the note: the same", [P(crossed, how="handed", by_key=True, noted=True)]),
    ("loaded record", "approvals by public key, under a loaded record only: the same", [P(crossed, how=h, by_key=True) for h in ("unloaded", "run")]),
    ("wipe did", "[limit] a wipe takes strings on the same did: the share is lost", [wiped]),
    ("own group", "[limit] the name comes from the group of this did: the same", [renamed]),
    ("seed stays", "[limit] a shared seed stays: a run on the protected list ends", [ended]),
]
by_kid = [P(crossed, how=h) for h in ("handed", "named", "told")] + [twin]
pingo_idle = [("own strings", "the rule on strings, where approvals name kid", by_kid + [moved]), ("own strings, own place", "this and the own place in a note", by_kid + [moved]),
              ("own place", "the own place alone", by_kid + [moved]), ("own strings", "the rule on strings, by public key, for a list with a line of the machine or beside the note", [P(crossed, how="listed", by_key=True), P(crossed, how="handed", by_key=True, noted=True)])]
pingo_honest = [P(plain_run, by_key=b) for b in (False, True)]
designs = [("Pingo", pingo, pingo_idle, pingo_honest, make), ("Glaze", glaze, glaze_idle, glaze_honest, make)]
