"""Graupel over several committees: a key that serves two places, and each part of the count of falls.

Run: python3 adaptive-graupel-count.py   (about four minutes on four cores, 2 GB)
Rows A9 and A10 of Table 5 in proofs/adaptive-graupel.md, on the parties of _graupel_reshare.py under all their rules,
with a dealt key. The network records all messages. A forgery is a message that nobody approved and that the stock
verifier accepts. Lines on one run count the values that are true on the opening key.
The count is a duty of operators. It admits a committee or a read only while each committee lists fewer than T lost keys
and fewer than T numbers of the dealt sharing have fallen. A play drops the parts that it names. Its first control runs
the same schedule with one or all of these parts kept, and further controls name what they change.
Part 1: 2 of 3 on three hosts, and on further hosts where keys are copied. A read shows the ML-KEM keys and records that
the host holds. As in the class history, it also shows the pair keys of past and later runs of each place that is not
erased. A host erases when the schedule says that a key file has come, and no file is signed. Without A9 a host takes
the ML-KEM key of its place two committees back, and keeps it through the erasure between. As printed, such a key counts
for the place whose copy is read, and is lost only if this place drew it. In the strict reading it counts for each place
that held it.
Part 2: among 25. The dealer's link is a pad under one key for each record. The move rests on reads of one secret each:
the ML-KEM key of place a without its record, and T - 1 keys of links without the ML-KEM keys of their places. The
coordinator plays a toward the new parties and deals zero. The new sharing then holds (u / d) ok plus a vector that the
opened records give, and the lists show <wt, e> modulo d for the errors e of the zero rows, as in
attacks-graupel-reshare-dealers.py. The dealers are chosen for a large d, so <wt, e> is exact. Each run fails R5, and
operators tell it anew. The counts of runs are those of plain elimination, n / 40 on a ring of degree n.
"""
from fractions import Fraction
from math import log2, prod
from multiprocessing import Pool

from _graupel_reshare import *

A9, LISTS, PLACES, HANDING, NUMBER = "a key for each place", "each list", "each place", "handing", "key at a number"
DRAWN = set()  # the keys that honest places drew


class Count:
    def __init__(self, T, drop, strict=False):
        self.T, self.drop, self.strict, self.lists, self.lost, self.numbers, self.refused = T, drop, strict, {}, set(), set(), 0

    def admit(self, lists={}, lost=(), numbers=()):
        lists, numbers = self.lists | lists, self.numbers | set(numbers)
        lost = self.lost | set(lost) | {(0, lists[0][j - 1]) for j in numbers if NUMBER not in self.drop}
        counts = lambda order, key: key not in DRAWN or any(key == k and (LISTS not in self.drop or order == o) for o, k in lost)
        if len(numbers) >= self.T or any(sum(counts(o, k) for k in keys) >= self.T for o, keys in lists.items()):
            self.refused += 1
            return False
        self.lists, self.lost, self.numbers = lists, lost, numbers
        return True

    def read(self, host):
        held = [o for o, p in host.places.items() if p["kem"]]
        keys = {host.places[o]["key"] for o in held}
        falls = held[-1:] if PLACES in self.drop else [o for o, p in host.places.items() if p["key"] in keys] if self.strict else held
        lost = [(o, host.places[o]["key"]) for o in falls if self.strict or host.places[o]["drew"]]
        return self.admit(lost=lost, numbers=[host.i] if host.places.get(0, {}).get("record") else [])


class Host:
    def __init__(self, i, label, again=False):
        self.i, self.label, self.again, self.places = i, f"{label} {i}", again, {}

    def place(self, order, kem=None):
        old = self.places.get(order - 2) if self.again else None
        if not (kem or old):
            DRAWN.add(kem_key(seed(self.label, 64, order)))
        kem = kem or (old["kem"] if old else seed(self.label, 64, order))
        self.places[order] = dict(kem=kem, key=kem_key(kem), drew=not old, record=None, pairs={}, fallen=False)
        return kem_key(kem)

    def erase(self, below):
        for o, p in self.places.items():
            if o < below:
                p.update(record=None, pairs={}, fallen=False, kem=p["kem"] if self.again and o == below - 1 else None)


class Thief:
    """What the reads show, and what follows from it and the traffic."""

    def __init__(self, deal):
        self.deal, self.kem, self.pairs, self.shares, self.traffic = deal, {}, {}, {}, []

    def take(self, host, only=lambda p: True):
        for o, p in host.places.items():
            if p["kem"] and only(p):
                self.kem[p["key"]], p["fallen"] = p["kem"], True
                self.pairs |= p["pairs"]
                if p["record"]:
                    self.shares[o, host.i] = read_q(p["record"]["share"], self.deal.ring.n)

    def point(self, relay, old, new, j, i):
        """The point of dealer j at new party i, if the pair key shows."""
        n, key, a, b = self.deal.ring.n, self.pairs.get((new.order, j, i)), relay.S.index(j), relay.m + i - 1
        if not key and old.keys[j - 1] in self.kem and new.keys[i - 1] in self.kem:
            to, back = relay.capsule(relay.seen[1], a, b), relay.capsule(relay.seen[1], b, a)
            key = pair_key(j, NEW + i, relay.tid, to, back, decapsulate(self.kem[new.keys[i - 1]], to), decapsulate(self.kem[old.keys[j - 1]], back))
        if key:
            get = lambda name: stream(key, relay.rid, j, NEW + i, name, n + BLINDS)
            return (get("point") if i < new.T else (read_q(relay.point(relay.seen[3][a], i), n + BLINDS) - get("pad")) % M6)[:, :n]

    def settle(self):
        """Closes shares and points under interpolation and sums. Gives the most shares of one sharing."""
        points = [{j: {i: x for i in (1, 2, 3) if (x := self.point(relay, old, new, j, i)) is not None} for j in relay.S} for relay, old, new in self.traffic]
        size = lambda: len(self.shares) + sum(len(p) for run in points for p in run.values())
        before = -1
        while before < (before := size()):
            for (relay, old, new), run in zip(self.traffic, points):
                for j, p in run.items():
                    w = weight_at(relay.S, 0, j)
                    if (old.order, j) in self.shares:
                        p[0] = self.shares[old.order, j] * scalar(w) % M6
                    if len(p) >= 2:
                        p |= {x: through(dict(list(p.items())[:2]), x) for x in range(4)}
                        self.shares[old.order, j] = p[0] * scalar(pow(w, -1, Q)) % M6
                for i in (1, 2, 3):
                    lack = [j for j in run if i not in run[j]]
                    if not lack:
                        self.shares[new.order, i] = sum(p[i] for p in run.values()) % M6
                    elif len(lack) == 1 and (new.order, i) in self.shares:
                        run[lack[0]][i] = (self.shares[new.order, i] - sum(p[i] for p in run.values() if i in p)) % M6
        by = {}
        for (o, i), x in self.shares.items():
            by.setdefault(o, {})[i] = x
        return max(by.values(), key=len, default={})

    def forges(self):
        shares, R = self.settle(), self.deal.ring
        guess = through(shares, 0)[0] if shares else np.zeros(R.n, dtype=np.int64)
        return forges(self.deal.pk, s1_from_ok(self.deal.loaded, centred(guess, QS[0]).reshape(R.c, 256)))


def move(thief, old, olds, new, news, label):
    """An honest run with dealers 1 and 2. Places keep their pair keys, and a fallen place shows them."""
    deal, S = thief.deal, [1, 2]
    group, n = olds[1].places[old.order]["record"]["group"], deal.ring.n
    relay = Relay(group, old, new, S, n)
    down = [Old(p["record"], p["kem"], n, old, new, relay.request, seed(label, 48, j), {relay.request}) for j in S for p in [olds[j].places[old.order]]]
    up = [New(h.places[new.order]["kem"], seed(label + " hk", 32, i), i, group, deal.loaded, old, new, relay.request,
              seed(label, 48, NEW + i), {relay.request}) for i, h in news.items()]
    records = store(relay, up, to_lists(relay, up, greet(relay, down, up))[1])
    for a, j in enumerate(S):
        for i in news:
            olds[j].places[old.order]["pairs"][new.order, j, i] = down[a].keys[len(S) + i - 1]
            news[i].places[new.order]["pairs"][new.order, j, i] = up[i - 1].keys[a]
    for r in records:
        news[r["i"]].places[new.order]["record"] = r
    thief.traffic.append((relay, old, new))
    for h in (*olds.values(), *news.values()):
        thief.take(h, lambda p: p["fallen"])


def start(drop, strict=False, again=(), keys={}):
    hosts = {i: Host(i, "host", A9 in drop and i in again) for i in (1, 2, 3)}
    K, count = Committee(2, 0, [keys.get(i) or h.place(0) for i, h in hosts.items()]), Count(2, drop, strict)
    register(deal, K)
    for i in set(hosts) - set(keys):
        hosts[i].places[0]["record"] = deal.records[i]
    count.admit({0: K.keys})
    return hosts, K, count, Thief(deal)


def line(size, reads, drop, again=(1, 2, 3), strict=False):
    """The key moves through size committees. reads maps an order to a host and to whether it is read before the erasure."""
    hosts, old, count, thief = start(drop, strict, again)
    read = lambda i: count.read(hosts[i]) and thief.take(hosts[i])
    for order in range(size):
        if order:
            new = Committee(2, order, [h.place(order) for h in hosts.values()])
            if not count.admit({order: new.keys}):
                break
            move(thief, old, hosts, new, hosts, f"move {order}")
            old = new
        who, early = reads.get(order, (None, False))
        early and read(who)
        [h.erase(order) for h in hosts.values()]
        who and not early and read(who)
    return count, thief


def copied(drop, places=(1, 2), own=False):
    """The target lists the keys of places that fell in committees of other keys, or keys that the thief drew, and the thief runs these places."""
    hosts, old, count, thief = start(drop)
    news = {i: Host(i, "target") for i in (1, 2, 3)}
    for i in places:
        other = Host(i, "elsewhere")
        own or count.admit({70 + i: [other.place(70 + i)]}) and count.read(other) and thief.take(other)
        news[i].place(1, seed("thief", 64, i) if own else thief.kem[other.places[70 + i]["key"]])
        thief.take(news[i])
    new = Committee(2, 1, [h.places[1]["key"] if i in places else h.place(1) for i, h in news.items()])
    count.admit({1: new.keys}) and move(thief, old, hosts, new, news, "copied")
    return count, thief


def handed(drop, own=False):
    """The dealt committee lists at number 3 the public key of an honest place elsewhere, or a key of the cheater, and record 3 goes to the cheater."""
    hosts, K, count, thief = start(drop, keys={3: kem_key(seed("thief", 64)) if own else Host(3, "elsewhere").place(70)})
    count.admit(numbers=[] if HANDING in drop else [3])
    thief.shares[0, 3] = read_q(deal.records[3]["share"], deal.ring.n)
    count.read(hosts[1]) and thief.take(hosts[1])
    return count, thief


def show(kind, text, result):
    count, thief = result
    report(kind, f"{text}: the count refuses {count.refused}, shares of one sharing {len(thief.settle())} of 3; a forgery", thief.forges())


class Links:
    def __init__(self, T, a, S, F, components, drop, key=True):
        self.deal = deal = Deal(T, 25, "links", components)
        self.move, self.a, self.S, n = Move(deal, 2, 2, "links"), a, S, deal.ring.n
        link = {j: seed("link", 32, j) for j in deal.records}
        cover = lambda k, x: (np.frombuffer(x, np.uint8) ^ np.frombuffer(hashlib.shake_256(k).digest(len(x)), np.uint8)).tobytes()
        wire = {j: cover(link[j], r["share"]) for j, r in deal.records.items()}
        count = Count(T, drop)
        DRAWN.update(self.move.old.keys)
        count.admit({0: self.move.old.keys})
        self.kem = self.move.old_hosts[a - 1] if key and count.admit(lost=[(0, self.move.old.keys[a - 1])]) else bytes(64)
        held = {j: read_q(cover(link[j], wire[j]), n) for j in F if count.admit(numbers=[j])}
        self.reads, rest = len(held), [j for j in S if j != a]
        weight = lambda points, x, at: prod(Fraction(x - k, at - k) for k in points if k != at)
        self.factor = sum(weight(S, 0, j) * weight([0] + F, j, 0) for j in rest)
        on = lambda f: sum(weight_at(S, 0, j) * weight_at([0] + F, j, f) for j in rest)
        self.known = sum((x * scalar(on(f)) % M6 for f, x in held.items()), np.zeros((6, n), dtype=np.int64)) % M6

    def run(self, number):
        """One run. Gives the weights, <wt, e> modulo d, <wt, ct0> and the checks at which a and the new parties stop."""
        relay, olds, news = self.move.start(self.S, number)
        a, at, n, every = self.a, self.S.index(self.a), self.move.n, olds + news
        one = [p.step1() for p in every]
        fake = [encapsulate(k, seed("coordinator", 32, 2 * number + i)) for i, k in enumerate(self.move.new.keys)]
        one[at] = one[at][:64] + b"".join(c for c, _ in fake)
        replies = relay.after1(one)
        replies, three, stops = relay.after2([p.step2(r) for p, r in zip(every, replies)]), [], []
        for p, r in zip(olds, replies):
            try:
                three.append(p.step3(r))
            except Refuse as stop:
                three.append(None), stops.append(f"{'a' if p is olds[at] else p.S[p.place]} at {stop}")
        back = [relay.capsule(one, relay.m + i, at) for i in range(2)]
        k = [pair_key(a, NEW + i + 1, relay.tid, fake[i][0], back[i], fake[i][1], decapsulate(self.kem, back[i])) for i in range(2)]
        get = lambda i, name: stream(k[i - 1], relay.rid, a, NEW + i, name, n + BLINDS)
        far = (through({0: np.zeros((6, n + BLINDS), dtype=np.int64), 1: get(1, "point")}, 2) + get(2, "pad")) % M6
        three[at] = b"".join(tag(k[i], relay.rid, a, NEW + i + 1, "dealt", a, relay.rid) for i in range(2)) + pack_q(far)
        fresh, lists = to_lists(relay, news, relay.after3(three))
        try:
            store(relay, news, lists)
        except Refuse as stop:
            stops.append(f"new at {stop}")
        loaded, u, d = self.deal.loaded, self.factor.numerator, self.factor.denominator
        wt = weights_of(relay.rid, fresh, n)
        first = weighed(loaded, wt, 0 * self.known)
        value = through({i + 1: read_q(x, BLINDS) for i, x in enumerate(lists)}, 0) - weighed(loaded, wt, self.known)
        whole = centred((crt(value % M6) * d + crt(first) * u) % Q, Q)
        return wt, centred(whole * pow(u, -1, d) % d, d).astype(np.int64), first, ", ".join(stops)

    def true(self):
        """Judge: how many of the 40 values of one run are <wt, e> modulo d."""
        wt, x, _, stops = self.run(0)
        inner = centred(weighed(self.deal.loaded, wt, rns(self.deal.secret["ok"]))[0], QS[0])
        return int(((x - inner) % self.factor.denominator == 0).sum()), stops

    def wins(self, ok):
        return (ok == self.deal.secret["ok"]).all() and forges(self.deal.pk, s1_from_ok(self.deal.loaded, ok))


def on_key(number):
    wt, x, first, stops = world.run(number)
    return rows_on(world.deal.loaded, wt).astype(np.int32), (x - first[0]) % QS[0], stops


def take_key(kind, text):
    n, runs = world.move.n, -(-world.move.n // BLINDS)
    system, stops = np.empty((BLINDS * runs, n + 1), dtype=np.int32), set()
    with Pool(4) as pool:
        for k, (rows, values, stop) in enumerate(pool.imap(on_key, range(runs))):
            system[BLINDS * k:BLINDS * k + BLINDS] = np.hstack([rows, values[:, None]])
            stops.add(stop)
    ok = centred(world.deal.ring.co1(solve_large(system, QS[0])[0], 0), QS[0])
    report(kind, f"{text}, degree {n}: {runs} runs, each stopped ({'; '.join(sorted(stops))}); ok and a forgery", world.wins(ok))


deal = Deal(2, 3, "count")
print("1. A key of 2 of 3 on three hosts, degree 15360.")
APART, LATER = {1: (1, True), 4: (2, True)}, {1: (1, True), 2: (2, False), 3: (3, False)}
SOON, FAR, TWO = {1: (1, False), 2: (2, False)}, {1: (1, False), 4: (2, True)}, {1: (1, False), 2: (2, True)}
show("play", "no A9, the count as printed; two hosts read over five committees", line(5, APART, [A9]))
show("control", "a key for each place", line(5, APART, []))
show("control", "no A9, the strict reading", line(5, APART, [A9], strict=True))
for text, size, reads, part, again in (("a lost key counts in one list; three hosts read over four committees, host 1 takes keys again", 4, LATER, LISTS, (1,)),
                                       ("a read counts for one place; two hosts read over four committees", 4, SOON, PLACES, (1, 2, 3)),
                                       ("a read counts for one place; two hosts read over five committees", 5, FAR, PLACES, (1, 2, 3))):
    show("play", "no A9, strict, " + text, line(size, reads, [A9, part], again=again, strict=True))
    show("control", "with the whole count", line(size, reads, [A9], again=again, strict=True))
    show("control", "with A9", line(size, reads, [part], again=again, strict=True))
show("play", "a lost key counts in one list; the target lists two keys that fell elsewhere", copied([LISTS]))
show("control", "the whole count", copied([]))
show("control", "the whole count, one such key", copied([], (1,)))
show("control", "a lost key counts in one list, and the target lists two keys that the thief drew", copied([LISTS], own=True))
show("play", "a read counts for one place; host 2 is read after the next move and before the key file", line(3, TWO, [PLACES]))
show("control", "the whole count", line(3, TWO, []))
show("control", "a read counts for one place, and host 2 is read after the key file", line(3, SOON, [PLACES]))
show("play", "a number does not count from its handing; record 3 goes to a cheater, and host 1 is read", handed([HANDING]))
show("control", "the whole count", handed([]))
show("control", "a number does not count from its handing, and the key at number 3 is the cheater's own", handed([HANDING], own=True))

print("2. One ML-KEM key and keys of links, among 25. In the plays the key at a fallen number is not lost.")
SETS = {17: (1, [1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22, 23, 24], [2, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25]), 2: (1, [1, 17, 19, 23, 25], [24])}
for T, (a, S, F) in SETS.items():
    world = Links(T, a, S, F, 60, [NUMBER])
    true, stops = world.true()
    report("play", f"{T} of 25, {len(S)} dealers, links read: {world.reads}, d = 2^{log2(world.factor.denominator):.1f}, degree 15360: one run, stopped ({stops}), shows {true} of 40 true values", true == 40)
    world = Links(T, a, S, F, 60, [])
    true, stops = world.true()
    report("control", f"the whole count, links read: {world.reads}; one run, stopped ({stops}), shows {true} of 40", true > 2)
    try:
        Links(T, a, S, F, 6, [NUMBER], key=False).run(0)
        report("control", "no ML-KEM key: lists leave", True)
    except Refuse as stop:
        report("control", f"the same links and no ML-KEM key, degree 1536: the new parties stop at {stop}; lists leave", False)
    for components in (6, 60):
        world = Links(T, a, S, F, components, [NUMBER])
        take_key("play", f"{T} of 25")
    world = Links(T, a, S, F, 6, [])
    take_key("control", "the whole count")
