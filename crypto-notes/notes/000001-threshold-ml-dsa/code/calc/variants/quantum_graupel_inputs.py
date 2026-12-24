"""Two options of Graupel's set-up (proofs/graupel-quantum.md): parties that take messages by Tables B and C, and plays for the rows of Table 3.

Run:  python3 quantum_graupel_inputs.py   (under one minute)

The parties are in _quantum_graupel_hosts.py and _quantum_graupel_runs.py. Hosts have letters, and the first committee makes the key.
Shares, points, blinds, weights and the tests R3 to R5 are computed. The engine and checks of key generation, the signature of a key file, hashes, the PRF and the KEM are ideal.
Committees are 2 of 3 unless a play says otherwise, so one cheater is the most that the bound allows.
A play wins only if it names the opening key, if all honest new parties mark shares that do not open to the key, or, where its name says so, if an honest run stalls.
Late reads come after a key file or a give-up that should have ended what they show. In the plays on the tie the give-up is refused, since a share of a second committee stands there.
At this size a search beats the 2 vectors of the base under all rules. So the plays on false shares show that the 4 further vectors test nothing, apart from the play on the range, where no vector is left.
"""
import sys

from _quantum_graupel_lead import *


def world(n, bad="", form="seed", how=None, hosts="ABC"):
    n.how = how
    w = World(n, form, bad)
    return w, w.make(w.committee(2, hosts, "make"))


def at0(r, T=2): return through({b - NEW: v for b, v in list(r["lists"].items())[:T]}, 0)
def runs(w, old, new, k, **o): return [r for _ in range(k) for r in [w.move(old, new, stop=True, **o)] if r]
def weights(n, r, count=WIDE): return n.weights(r["rid"], r["fresh"], count)


# Table B
def stand_in(w, old, new, i, seed):
    """The network runs place i of the new committee on a seed of its own knowledge, beside the cheater at place 1."""
    h, p = Host(w.n, "stand-in", True), new["seats"][i - 1][1]
    h.keep(p, "move", dict(seed=seed, more=()), w.n.expand(seed, "move")[0])
    h.disk["public"][p] = new["c"]["keys"][i - 1]
    w.hosts["stand-in"], new["seats"][i - 1] = h, (h, p)
    w.move(old, new)
    return w.opened()


def handed(n):
    w, old = world(n, "D")
    seed = n.rng.bytes(64)
    return stand_in(w, old, w.committee(2, "DEF", draw=lambda h, **word: h.draw(**word, **(dict(seed=seed) if h.name == "E" else {}))), 2, seed)


def searched(n):
    w, old = world(n, "D")
    new = w.committee(2, "DEFGHIJKLMNOPQRS")
    for x in range(2 ** 14):
        seed = x.to_bytes(2, "little")
        ek = flow(32, "kem", flow(64, "F", seed, ("identity",)))
        if ek in new["c"]["keys"][1:]:
            return stand_in(w, old, new, new["c"]["keys"].index(ek) + 1, seed)


def torn(n):
    def draw(h, **word):
        h.draw(**word)
        if h.name == "E":
            h.disk["secret"][word["place"]]["seed"] = bytes(64)
        return {}
    w, old = world(n, "D")
    new = w.committee(2, "DEF", draw=draw)
    return new and stand_in(w, old, new, 2, bytes(64))


def late(read, bad="", form="seed", how=None, last="GHI", T=2, hole=False):
    """Two moves and a key file, then reads of hosts that are retired or stay under the last threshold."""
    def play(n):
        w, a = world(n, bad, form, how)
        b = w.committee(2, "DEF")
        c = w.move(a, b) and w.committee(T, last)
        moved = c and w.move(b, c)
        [rec.update(check=bytes(32)) for x in read for rec in w.hosts[x].disk["secret"].values() if hole]
        return moved and w.file(c) and (w.read(read), w.opened())[1]
    return play


def untold(junk=False, cut=False):
    """A committee is listed and passed over. Its honest hosts were never told, or refused a first message. After the key file of a higher committee
    the network reads them and runs their places toward a holder that keeps its leave and has not seen the file.
    If cut is set, the honest draws end at a restart, with the record on disk and no binding."""
    def draw(h, **word):
        h.draw(**word)
        if cut and not h.corrupt:
            h.disk["bind"].pop(word["place"]), h.restart()
        return {}

    def play(n):
        w, a = world(n, "BE")
        if not (b := w.committee(2, "DEF", draw=draw)):
            return False
        what = w.word(a, b, (1, 2))
        [h.tell(place=p, what=what) for h, p in a["seats"][:1] + b["seats"][::2] * junk]
        [New(h, p).hello(request=what["request"] | dict(S=[1, 3]), index=i, table=n.table) for i, (h, p) in enumerate(b["seats"], 1) if junk and not h.corrupt]
        c = w.committee(2, "GHI")
        if not (w.move(a, c, S=(2, 3)) and w.file(c, but="A")):
            return False
        return taken_over(w, a, b)
    return play


def taken_over(w, a, b):
    """The network reads the honest hosts of b and runs each place whose record it finds. No honest host is told anything new."""
    for i, (h, p) in enumerate(b["seats"]):
        if not h.corrupt and p in h.disk["secret"]:
            s = w.hosts[h.name + " read"] = Host(w.n, h.name + " read", True)
            s.disk["secret"][p], s.disk["public"][p], b["seats"][i] = dict(h.disk["secret"][p]), h.disk["public"][p], (s, p)
    w.move(a, b, words=False)
    return w.opened()


def listed_twice(n):
    """A committee 2 of 2 lists two keys that were drawn for a later one, 3 of 4, and their hosts are told the later one alone. After its key file
    the network reads these two hosts and runs the lines of the first toward a holder that keeps its leave and has not seen the file. The other dealer cheats."""
    w, a = world(n, "B")
    b, c = w.committee(2, "DF"), w.committee(3, "DFGH")
    b["c"]["keys"], b["seats"] = c["c"]["keys"][:2], c["seats"][:2]
    later = w.confirmed(c)
    if w.confirmed(b):
        h, p = a["seats"][0]
        h.tell(place=p, what=w.word(a, b, (1, 2)))
    if not (later and w.move(a, c, S=(2, 3)) and w.file(c, but="A")):
        return False
    w.read("DF")
    return taken_over(w, a, b)


def misbound(**word):
    """Places that were drawn for a higher order, or for another key, are told a committee of this key. No file erases them."""
    def play(n):
        w, a = world(n)
        b = w.committee(2, "DEF", draw=lambda h, **x: h.draw(**x | word))
        c = w.move(a, b) and w.committee(2, "GHI")
        return c and w.move(b, c) and w.file(c) and (w.read("DF"), w.opened())[1]
    return play


def same_hosts(n):
    w, a = world(n, how="same")
    b = w.committee(2, "ABC")
    return not (w.move(a, b) and w.marked(b))


def given_up(n):
    n.how, w = None, World(n)
    a = w.make(w.committee(2, "ABCD", "make"), withhold=(2, 3))
    [h.give_up(place=p) for h, p in a["seats"][1:3]]
    w.read("ABC")
    return w.opened()


def listed_again(n):
    """Two places that never stored are listed again by a later committee, where they store and so cannot be given up."""
    n.how, w = None, World(n, bad="B")
    a = w.make(w.committee(2, "ABCD", "make"), withhold=(1, 3))
    b = w.committee(2, "EFG")
    w.move(a, b, S=(2, 4)), w.file(b)
    c = w.committee(3, "HIJK")
    c["c"]["keys"][:2], c["seats"][:2] = a["c"]["keys"][::2], a["seats"][::2]
    w.move(b, c)
    [h.give_up(place=p) for h, p in a["seats"][::2]]
    w.read("AC")
    return w.opened()


def made_again(restart=False, early=False):
    """The same, by a second key generation at the order of the first. If early is set, both start before the first upload."""
    def play(n):
        n.how, w = None, World(n, bad="B")
        a, c = w.committee(2, "ABCD", "make"), w.committee(3, "HIJK", "make", order=0)
        c["c"]["keys"][:2], c["seats"][:2] = a["c"]["keys"][::2], a["seats"][::2]
        one, two = (w.begin(a), w.begin(c)) if early else (None, None)
        w.make(a, (1, 3), one)
        [h.restart() for h, _ in a["seats"] if restart]
        w.make(c, (), two)
        [h.give_up(place=p) for h, p in a["seats"][::2]]
        w.read("AC")
        return w.opened()
    return play


def other_kind(n):
    w, a = world(n, "BE")
    b = w.committee(2, "DEF", "make")
    c = w.move(a, b) and w.committee(2, "GHI")
    return c and w.move(b, c) and w.file(c) and (w.read("AD"), w.opened())[1]


def left_open(n):
    """A later move onto two old hosts stays open while the key file erases their old places."""
    w, a = world(n, "BE")
    b, c, d = w.committee(2, "DEF"), w.committee(2, "GHI"), w.committee(3, "ADJK")
    w.move(a, b), w.move(b, c), w.move(c, d, tap=lambda stage, x: None), w.file(c), w.read("AD")
    return w.opened()


def drawn_twice(n):
    w, a = world(n)
    [h.draw(place=p, kind="make", order=0) for h, p in a["seats"][:2]]
    return not any(w.move(a, w.committee(2, "DEF"), S) for S in ((1, 2), (1, 3), (2, 3)))


def again(n):
    w, old = world(n, "D")
    other = lambda stage, x: (x[0], x[1] | {NEW + 1: n.rng.bytes(64)}) if stage == "fresh" else x
    r = runs(w, old, w.committee(2, "DEF"), 5, tap=other)
    return solve(n, [(a - b, (x - y) % Q) for t in r[1:] for a, b, x, y in zip(weights(n, t), weights(n, r[0]), at0(t), at0(r[0]))])


# Table C: moves on the key
def bare(how=None):
    def play(n):
        w, old = world(n, how=how)
        eqs = []
        for r in runs(w, old, w.committee(2, "DEF"), 6):
            wt, v = weights(n, r), at0(r)
            eqs += [(wt[k] - wt[k % BASE], (v[k] - v[k % BASE]) % Q) if how else (wt[k], v[k]) for k in range(BASE, WIDE)]
        return solve(n, eqs)
    return play


def narrow(n):
    w, old = world(n)
    rows = [(a, centred(v)) for r in runs(w, old, w.committee(2, "DEF"), 24) for a, v in list(zip(weights(n, r), at0(r)))[BASE:]]
    e = np.rint(np.linalg.lstsq(np.array([a for a, _ in rows], float), np.array([v for _, v in rows], float), rcond=None)[0])
    return solve(n, [(a, int(x) % Q) for a, x in zip(np.eye(3 * D, dtype=int), e)])


def zeros_below(n):
    w, old = world(n, "F")
    return solve(n, [(a, (v - b) % Q) for r in runs(w, old, w.committee(2, "DEF"), 6)
                     for a, v, b in list(zip(weights(n, r), at0(r), through({1: [0] * WIDE, 3: r["mine"][NEW + 3]["point"][D:]}, 0)))[BASE:]])


def clear(T=2, hosts="DEF", bad=""):
    """The points that are sent, with those of a cheater, give the blinds if they reach the threshold."""
    def play(n):
        w, old = world(n, bad)
        eqs = []
        for r in runs(w, old, w.committee(T, hosts), 6):
            sent = {b - NEW: functools.reduce(add, [s[b][D:] for s in r["sent"].values()]) for b in r["lists"] if b - NEW >= T}
            bl = through(sent | {b - NEW: m["point"][D:] for b, m in r["mine"].items()}, 0)
            eqs += list(zip(weights(n, r), sub(at0(r, T), bl)))[BASE:]
        return solve(n, eqs)
    return play


def cut_points(n):
    w, old = world(n, "D")
    cut = lambda stage, x: {b: {j: v[:D + BASE] for j, v in m.items()} for b, m in x.items()} if stage == "points" else x
    return solve(n, [(a, (2 * y - x) % Q) for r in runs(w, old, w.committee(2, "DEF"), 6, tap=cut)
                     for a, x, y in list(zip(weights(n, r), r["lists"][NEW + 2], inner(weights(n, r), phases(n.table, r["mine"][NEW + 1]["point"][:D]))))[BASE:]])


def mixed(n):
    """Place 2 was told the base count and place 3 the wide one. The cheater at place 1 compares their lists."""
    w, old = world(n, "D")
    cut = lambda stage, x: x | {NEW + 2: {j: v[:D + BASE] for j, v in x[NEW + 2].items()}} if stage == "points" else x
    eqs = []
    for r in runs(w, old, w.committee(2, "DEF"), 10, tap=cut, told={NEW + 2: BASE}):
        a, b, own = weights(n, r, BASE), weights(n, r), r["mine"][NEW + 1]["point"]
        pa, pb = (inner(x, phases(n.table, own[:D])) for x in (a, b))
        eqs += [(2 * (b[k] - a[k]), (2 * r["lists"][NEW + 2][k] - r["lists"][NEW + 3][k] - 4 * pa[k] + 3 * pb[k] - own[D + k]) % Q) for k in range(BASE)]
    return solve(n, eqs)


# Table C: marks on false shares
def false(lists=lambda x: x, aim=WIDE, **o):
    """A dealer shifts the key modulo the small prime. The cheater at place 1 lists its bytes last, after 3,000 tries at weights that miss the shift."""
    def play(n):
        w, old = world(n, "BD")
        new, shift = w.committee(2, "DEF"), [BIG * int(x) for x in n.rng.integers(1, SMALL, D)]
        x = np.array([y // BIG for y in cat(mul(c, shift) for c in n.table["ct1"])])

        def tap(stage, m):
            if stage == "joined":
                m[2].m["shift"] = shift
            if stage == "fresh":
                tries = [m[1] | {NEW + 1: n.rng.bytes(64)} for _ in range(3000)]
                miss = lambda f: next((k for k, y in enumerate(n.weights(m[0], f, aim) @ x % SMALL) if y), aim)
                return m[0], max(tries, key=miss)
            return lists(m) if stage == "lists" else m
        w.move(old, new, tap=tap, **o)
        return w.marked(new) and not w.opens(w.shares(new, lambda h: not h.corrupt), 2)
    return play


def each(f): return lambda replies: {b: {a: v[:BASE] + f(b, a, lists) for a, v in lists.items()} for b, lists in replies.items()}
line = lambda v, at, to: through({0: [0] * (WIDE - BASE), at - NEW: v[BASE:]}, to - NEW)
zeros = each(lambda b, a, lists: [0] * (WIDE - BASE))
fitted = each(lambda b, a, lists: line(lists[NEW + 2], NEW + 2, a) if a == NEW + 1 else lists[a][BASE:])
short = each(lambda b, a, lists: [] if a == NEW + 1 else lists[a][BASE:])
apart = each(lambda b, a, lists: line(lists[b], b, a))

TABLE = [
    ("own source", "B: the seed from the own source (key)", [handed]), ("length", "B: the length of the seed (key, 2 bytes and 2^14 tries on 15 places)", [searched]),
    ("one place", "B: one seed for one place (stall; key from two hosts under the last threshold)", [same_hosts, late("AD", "BE", how="named", last="ADGH", T=3)]),
    ("nothing beside", "B: no seed beside stored secrets (key)", [late("AD", "BE", "keys"), late("ABC", form="keys")]), ("checksum", "B: the checksum at a load (key)", [torn]),
    ("new name", "B: a new name for each draw (stall)", [drawn_twice]), ("tie, note by name", "B: one committee for a record, with the note under the name (key from two hosts under the last threshold)", [made_again(), made_again(early=True)]),
    ("tie, kind, binding", "B: one committee for a record, with the kind and the base's tests of the binding, by a resharing (key)", [listed_again]),
    ("bound at draw", "base: the binding at the draw, against one at the telling (key from two hosts that were never told)", [untold()]),
    ("binding", "base: the tests of the binding (key from two hosts whose places were drawn for a higher order or another key)", [misbound(order=9), misbound(key=(b"", b""))]),
    ("binding at show", "B: no key is shown with no binding (key from two hosts whose draws were cut)", [untold(cut=True)]), ("telling durable, note by name", "B: the telling outlasts a restart, with the note under the name (key)", [made_again(True)]),
    ("confirmation", "base: operators confirm each line, for keys that two committees list (key from two hosts under the last threshold, beside one cheater, under all rules of hosts)", [listed_twice]),
    ("no load at erasure", "B: erasure with no load (key, after a hole over the checksum)", [late("AD", "BE", hole=True)]),
    ("public keys of others", "B: public keys of other places (key from two hosts under the last threshold)", [left_open]),
    ("read once", "B: no other use of the seed (key)", [again]), ("erase at key file", "B: erasure on a key file (key)", [late("AD", "BE"), late("ABC"), untold(), untold(True)]),
    ("erase at giving up", "B: erasure at giving up (key)", [given_up]),
    ("count told", "C: the count from the operator (false shares)", [false(aim=BASE, extra=dict(count=BASE))]), ("range", "C: the range of the count (false shares, all told 0)", [false(aim=0, count=0)]),
    ("label, one stream", "C: the label of the task, with one stream of weights (key)", [mixed]),
    ("own draws", "C: draws of its own for each blind (key)", [bare(), bare("again")]), ("law", "C: the law of each blind (key)", [narrow]),
    ("streams whole", "C: streams for all values (key)", [zeros_below]), ("pads whole", "C: pads on all values (key, alone at 2 of 3 and beside one cheater at 3 of 4)", [clear(), clear(3, "DEFG", "D")]), ("count of a point", "C: the count of a point (key)", [cut_points]),
    ("new vectors", "C: new vectors (false shares)", [false()]), ("own blind", "C: value k takes blind k (key)", [bare(), bare("again")]),
    ("count of a list", "C: the count of a list (false shares)", [false(short)]), ("R3 whole", "C: R3 on all values (false shares)", [false(zeros)]),
    ("R4 whole", "C: R4 on all values (false shares)", [false(fitted)]), ("R5 whole", "C: R5 on all values (false shares)", [false()]), ("handle whole", "C: the handle on all values (false shares)", [false(apart)])]
IDLE = [("parts apart", "two parts of the stream", [late("AD", "BE"), late("ABC"), given_up, again]), ("kind", "the kind alone", [listed_again, other_kind]), ("label", "the label alone", [mixed]), ("one stream", "one stream alone", [mixed]),
        *((x, "the %s and the %s, in the play that lists places again" % tuple(x.split(", ")), [listed_again]) for x in ("tie, kind", "tie, binding", "kind, binding")),
        ("tie", "the tie alone, by a second key generation", [made_again(), made_again(early=True)]), ("telling durable", "the lasting of the telling alone, the same", [made_again(True)]),
        ("note by name", "the note under the name alone, the same", [made_again(), made_again(early=True), made_again(True)]),
        ("pads whole", "pads on all values, for the coordinator alone at 3 of 4", [clear(3, "DEFG")])]


def honest(form, count, sizes):
    def run(n):
        w = World(n, form)
        c = w.make(w.committee(*sizes[0], "make"))
        good = w.confirmed(c) and w.marked(c) and w.opens(w.shares(c), sizes[0][0])
        for T, hosts in sizes[1:]:
            d = w.committee(T, hosts)
            good = good and w.confirmed(d) and w.move(c, d, range(1, c["c"]["T"] + 1), count if form != "mixed" or d["c"]["order"] == 1 else 4) and w.marked(d) and w.opens(dict(list(w.shares(d).items())[::-1]), T) and w.file(d)
            c = d
        left = {p for h in w.hosts.values() for kind in ("secret", "beside", "share") for p in h.disk[kind]}
        print("%s on disk, %s vectors, %s: %d refusals, %d places left" % (form, "%d, then 4" % count if form == "mixed" else count, " to ".join("%d of %d" % (T, len(x)) for T, x in sizes), len(n.refused), len(left)))
        w.read(sizes[-1][1][:sizes[-1][0] - 1])
        return good and not n.refused and left == {p for _, p in c["seats"]} and not w.opened()
    return run


def unlike(n):
    w, old = world(n)
    return w.move(old, w.committee(2, "DEF"), told={NEW + 2: BASE}) is None and {r[1:] for r in n.refused} == {("deal", "base: joined")}


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    check("at this size the search for weights beats 2 vectors, so that false shares are marked, and fails on 6", false(aim=BASE, count=BASE)(Wire(0)) and not false()(Wire(0)))
    check("a run whose parties were told unlike counts ends before anyone deals", unlike(Wire(1)))
    sizes = [[(2, "ABC"), (3, "DEFGH"), (2, "ABCD")], [(3, "ABCD"), (2, "AB"), (4, "ABCDEFG")]]
    controls(check, TABLE, IDLE, [honest(f, k, s) for f in ("seed", "keys", "apart", "mixed") for k in (WIDE, BASE) for s in sizes], Wire)
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
