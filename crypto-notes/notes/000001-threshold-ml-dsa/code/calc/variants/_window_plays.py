"""Plays for window_inputs_toy.py on keys, disks, batches and the ledger (Table A). A play gives True if the move worked."""
import copy

from _window_world import *

SIZES = ((3, 1, 2, 1, {2}), (5, 2, 3, 2, {1, 4}), (7, 2, 4, 2, {3, 6}), (7, 3, 4, 3, {1, 2, 7}))
zeros = lambda w: (0,) * w.rec["row"]["roots"]
on = lambda f, *a, sizes=SIZES: [functools.partial(f, size=z, a=a) for z in sizes]


def play(f):
    @functools.wraps(f)
    def run(net, size, a): return bool(f(net, size, *a))
    return run


@play
def barred(net, size, how):
    """A false place comes first at one honest host, from a stranger or from the named dealer of another key that copies the record. The true deal is then refused."""
    w = World(net, size, give=False)
    h = w.good[0]
    if how == "dealer":
        w.host[h].dealers.add(b"other")
    w.host[h].take(**w.first[h] | dict(link=b"other", places={h: (w.first[w.C[0]]["places"][w.C[0]][0], {j: bytes(32) for j in w.all})}))
    return not w.give()


@play
def degree(net, size, more):
    """Shares of degree f - 1 show the key to f parties. At degree T a set of T signs nothing."""
    N, f, T, d, C = size
    w = World(net, (N, f, T, T if more else f - 1, C), more, honest=True)
    return w.stands and (not any(w.batch(w.few(), 16)["sigs"]) and w.game.done if more else w.game.key())


@play
def copied(net, size):
    """A second dealer, named for another key, copies rho and t and deals a whole group under a name of its own."""
    w = World(net, size, room=4)
    seed, zero = net.rng.bytes(32), np.array([Lin(0)], object)
    net.tell(seed)
    for i in w.all:
        w.host[i].dealers.add(b"other")
        w.kid = w.co.kid = w.host[i].take(link=b"other", record=w.rec, places={i: (zero, {j: net.F(seed, "pair", min(i, j), max(i, j)) for j in w.all})})
    w.game.F[w.kid] = Round(w.game, w.rec, zero, w.F.reach)
    w.start()
    w.F = w.p[w.good[0]].F
    [w.batch(w.few(), 4) for _ in range(3)]
    return w.game.done and w.game.more([x for rho, b, k, ct in w.game.done for x in [b["att"][k]["u"]] + [xs[k][1] for xs in b["pieces"].values()]])


@play
def resumed(net, size, at):
    """The honest signers are resumed from a copy of their memory of a batch."""
    w = World(net, size)
    good = [i for i in w.few() if i not in w.C]

    def one(K):
        b = w.deal(w.request(w.few(), K))
        if not b:
            return None
        snap = lambda: {i: copy.deepcopy(w.p[i].b[b["rid"]]) for i in good}
        old = snap()
        ready = [k for k in range(K) if w.attempt(b, k, until="low")]
        old = snap() if at == "release" else old
        [w.ask(b, k, "release") for k in ready if at != "top"]
        [w.p[i].b.update({b["rid"]: old[i]}) for i in good]
        [w.attempt(b, k, until="low") for k in range(K) if at == "top"]
        w.settle(b, w.close(b, good), lambda j, rs: [(c, zeros(w), w.p[c].told(b["rid"], c, j, zeros(w))) for c in w.C] + rs, w.good)
        return b
    return w.spend(one, 60) or w.game.key()


@play
def paused(net, size):
    """The honest signers are resumed from a copy taken inside Deal, after the write and before the count. No disk goes back."""
    w = World(net, size)
    good, get = [i for i in w.few() if i not in w.C], lambda *f: {i: {x: getattr(w.p[i], x) for x in f} for i in w.few()}

    def one(K):
        req = w.request(w.few(), K)
        before, b = get("nonce", "U", "O", "cnt"), req and w.deal(req)
        if not b:
            return None
        after = get("U", "O", "cnt")
        [w.attempt(b, k) for k in range(K)]
        for p in (w.p[i] for i in good):
            p.b.clear(), vars(p).update(before[p.i], write=lambda *a, p=p: vars(p).update(after[p.i]) or True)      # the write has been made
            p.deal(**req), vars(p).pop("write")
        w.settle(b, w.close(b, good), lambda j, rs: [(c, zeros(w), w.p[c].told(b["rid"], c, j, zeros(w))) for c in w.C] + rs, w.good)
        return b
    return w.spend(one, 60)


@play
def again(net, size):
    w = World(net, size)
    return w.spend() or w.give(w.good) and w.spend()


@play
def stale(net, size):
    """Processes that read the first state deal after the key is spent. The first honest disk never goes back."""
    w = World(net, size)
    old = Holder(w.host[w.good[0]], w.kid, w.good[0])
    w.spend(), w.restore(w.good[1:])
    w.p[w.good[0]] = old
    return w.spend()


@play
def unwritten(net, size):
    """The first honest holder helps, and each of its writes fails. The other disks go back after each batch."""
    w = World(net, size)
    h, S = w.good[0], w.few(1)

    def one(K):
        w.restore(w.good[1:]), w.start([h])
        req = w.request(S, K)
        w.disk(h)["fail"] = True
        b = w.deal(req)
        w.disk(h)["fail"] = False
        return b and [w.attempt(b, k) for k in range(K)]
    return w.spend(one)


@play
def counted(net, size, how):
    """Batches in the tilted form with no release. The coordinator tries to pass the cap on attempts."""
    w = World(net, size, tilted=1)

    def one(K):
        if how == "restart":
            w.start()
        if how == "minus":
            w.batch(w.few(), -K, dict(U=(5000,) * 4), lambda j, rs: [])
        return w.batch(w.few(), K, dict(low=dict(cnt=0), wrap=dict(cnt=WORD - K)).get(how, {}), until="low")
    w.spend(one, 12)
    return w.game.overrun(w.rec)


@play
def kept(net, size):
    """A request with no room and a low count, which the caller lets a party write. Its false triples bear the names of batches with reports of zero."""
    w = World(net, size, tilted=1, room=3)
    old = []
    for _ in range(2):
        while b := w.deal(w.request(w.few(), 4)):
            [w.attempt(b, k, until="low") for k in range(4)]
            old.append((b, w.close(b)))
            w.settle(*old[-1])
        w.deal(w.request(w.few(), 1, cnt=0, keep=True, O=frozenset((b["rid"], w.few(), K) for b, _ in old for K in range(1, 5))))
        [w.settle(b | dict(triple=(b["rid"], w.few(), K)), reps, who=w.good) for b, reps in old for K in range(1, 5)]
    return w.game.overrun(w.rec)


@play
def late(net, size, tilted):
    """A request with no room passes all other tests. The key is then spent, and only then does the word to keep come."""
    w = World(net, size, tilted=1, room=3) if tilted else World(net, size)
    h, old = w.good[0], []
    for _ in range(2):
        b = w.deal(w.request(w.few(), 1))
        old.append((b, w.close(b)))
        w.settle(*old[-1])
    for _ in range(4):
        w.deal(w.request(w.few(), 1, O=frozenset((b["rid"], w.few(), K) for b, _ in old for K in range(1, 5))))
        while (w.p[h].cnt < 12 if tilted else max(w.p[h].U) + 120 <= limit(w.rec)) and w.batch(w.few(), 1, until="low" if tilted else "release"):
            pass
        [w.p[j].keep() for j in w.good]
        [w.settle(b | dict(triple=(b["rid"], w.few(), K)), reps, who=w.good) for b, reps in old for K in range(1, 5) if (b["rid"], w.few(), K) in w.p[h].O]
    return w.game.overrun(w.rec) if tilted else w.game.spent(w.rec)


@play
def merged(net, size):
    """Disks go back in turn, as the operator allows, and each request carries the true count."""
    w = World(net, size, tilted=1)
    for _ in range(4):
        while max(w.p[j].cnt for j in w.good) <= 8 and w.batch(w.few(), 1, until="low"):
            pass
        for who in (w.good[1:], w.good[:1]):
            w.restore(who, True) and w.batch(w.few(), 1, until="low")
    w.spend(lambda K: w.batch(w.few(), K, until="low"), 12)
    return w.game.overrun(w.rec)


@play
def confirmed(net, size, how):
    """All honest disks but one go back and deal on an empty ledger, which the last one refuses. A false tag in its name ends their recovery, and it goes back too."""
    w = World(net, size)
    while max(w.p[w.good[0]].U) < 450:
        old = w.batch(w.few(), 1)["out"]
    w.restore(w.good[1:], True)
    w.deal(w.request(w.few(), 1, U=zeros(w)), tag=dict(junk=lambda out, j, i: bytes(32), old=lambda out, j, i: old[j]["tags"][i], mirror=lambda out, j, i: out[i]["tags"][j])[how])
    return w.restore(w.good[:1], True) and w.spend()


@play
def planted(net, size):
    """A false triple of size 1 under the name of an open batch is settled at its reserve."""
    w = World(net, size, room=6, Kmax=16, bits=12)

    def one(K):
        b = w.deal(w.request(w.few(), K))
        false = b and (b["rid"], w.few(), 1)
        c = b and K > 1 and w.deal(w.request(w.few(), 1, O=frozenset({b["triple"], false})))
        if c:
            w.settle(c, w.close(c))
        if b:
            [w.attempt(b, k) for k in range(K)]
            reps = w.close(b)
            c and w.settle(b | dict(triple=false), {}, lambda j, rs: [], w.good)
            b["triple"] in w.p[w.good[0]].O and w.settle(b, reps)
        return b
    return w.spend(one, 200)


@play
def stray(net, size, how):
    """Beside an honest coordinator, a stranger sends a step out of order, or the network delivers a request twice. Gives True if no attempt completes, or if the ledger holds more than the true sums."""
    w = World(net, size, tilted=1, honest=True)
    S = w.good[:w.T] if how == "charge" else w.few()
    for i in w.good if how in ("top", "low") else ():
        setattr(w.p[i], how, lambda f=getattr(w.p[i], how), **m: (f(**m), f(**m))[0])
    first = lambda req: how == "deal" and w.p[w.good[0]].deal(**req, by="stranger") and None or req
    for b in filter(None, (w.deal(first(w.request(S, 4))) for _ in range(3))):
        how == "release" and [w.p[w.good[0]].release(rid=b["rid"], k=k, by="stranger") for k in range(4)]
        how == "close" and w.p[w.good[0]].close(rid=b["rid"], by="stranger")
        how == "charge" and w.p[w.good[0]].settle(triple=b["triple"], reports=[])
        [w.attempt(b, k) for k in range(4)]
        reps = w.close(b)
        w.settle(b, reps)
        how == "settle" and w.p[w.good[0]].settle(triple=b["triple"], reports=[(l, r["rep"], r["tags"][w.good[0]]) for l, r in reps.items()])
    return any(u > x for u, x in zip(w.p[w.good[0]].U, w.game.sums[w.rec["rho"]])) if how in ("settle", "charge") else not w.game.done


@play
def echoed(net, size):
    """Beside an honest coordinator, a batch with no release is settled, and the network delivers its Deal again. Gives True if the next batch finds no room."""
    w = World(net, size, honest=True)
    S = w.good[:w.T]
    req = w.request(S, 4)
    b = w.deal(req)
    w.settle(b, w.close(b))
    w.p[w.good[0]].deal(**req)
    return not w.batch(S, 4)


@play
def asked(net, size, how):
    """After the key is spent, requests carry a ledger of the coordinator's choice."""
    w = World(net, size)
    if how == "open":
        one = lambda K: (b := w.deal(w.request(w.few(), K, O=frozenset()))) and [w.attempt(b, k) for k in range(K)]
        return w.spend(one)
    over = lambda K: dict(low=dict(U=zeros(w)), short=dict(U=()), wrap=dict(U=(WORD - 120 * K,) * 4), minus=dict(O=frozenset({(b"none", w.all, -99)})), none={})[how]
    return w.spend() or w.spend(lambda K: w.batch(w.few(), K, over(K)))


@play
def wide(net, size, **row):
    """A batch above the largest size, on a budget that can reserve it. Gives True if the ledger then holds less than was released."""
    w = World(net, size, room=20, **row)
    return w.stands and w.batch(w.few(), 64) and any(x > u for x, u in zip(w.game.sums.get(w.rec["rho"], ()), w.p[w.good[0]].U))


@play
def rowed(net, size, how):
    """The caller names a row whose largest batch wraps a report, or whose limit lies above the largest stored sum."""
    if how == "batch":
        return wide.__wrapped__(net, size, Kmax=64)
    w = World(net, size, stop=300)
    return w.stands and w.spend()


@play
def thinned(net, size, how, small=False):
    """Batches on sets of the coordinator's choice, or on labels that repeat. With named, two sets are dealt under one new name that the coordinator gives."""
    w = World(net, size, room=4)
    h, named, how = w.good[0], how == "named", how.replace("named", "split")
    S = dict(all=w.all, split=tuple(sorted(w.good[:w.T - w.f + 1] + w.C[1:])), short=tuple(sorted((h,) + w.C[1:])), repeat=(h,) * w.T).get(how, w.few())
    over = dict(roles=w.C[:1] * (w.f + 1)) if how == "roles" else {}
    each = {w.good[1]: dict(S=tuple(sorted(S + w.C[:1])))} if how == "split" else {}
    release = dict(set=dict(S=lambda i: S if i != h else tuple(l for l in S if l not in w.C)), helpers=dict(J=())).get(how, {})
    [w.say("deal", *two(x["S"], 4)) for x in each.values()]
    for t in range(4):
        b = w.deal(w.request(S, 4, who=S if how == "makers" else None, **over, **(dict(rid=H("name", t)) if named else {})), each)
        if b:
            [w.attempt(b, k, release=release) for k in range(4)], w.settle(b, w.close(b))
    return w.game.key() if how == "roles" else w.game.small() if small else w.game.thin()


@play
def twice(net, size, how):
    """One name is dealt twice: by the old request, with a new Hello or with none, or under a name that the coordinator gives."""
    w = World(net, size)
    req = w.request(w.few(), 4)
    b = w.deal(req, {j: dict(rid=H("name")) for j in w.all} if how == "name" else {})
    early = w.close(b)
    w.settle(b, early)
    for _ in range(4):
        new = w.request(w.few(), 4) if how != "kept" else None
        c = w.deal(new | dict(rid=H("name")) if how == "name" else req)
        if c:
            [w.attempt(c, k) for k in range(4)], w.settle(c, early)
    return w.game.thin()


@play
def delayed(net, size):
    """The first honest holder alone deals the first request. Later the other disks go back and get this request after a new Hello. Its old tags end their recovery, and the first disk goes back too."""
    w = World(net, size)
    req = w.request(w.few(), 1)
    old = w.deal(req, skip=w.good[1:], admit=False)["out"]
    while max(w.p[w.good[0]].U) < 450:
        w.batch(w.few(), 1)
    w.restore(w.good[1:], True), w.request(w.few(), 1)
    w.deal(req, skip=w.good[:1], admit=False, tag=lambda out, j, i: old[j]["tags"][i])
    return w.restore(w.good[:1], True) and w.spend()


@play
def turns(net, size, field):
    """Disks go back in turn, as the operator allows. A party that recovers gets a request with a low ledger or count under the same name."""
    w = World(net, size, tilted=field == "cnt")
    full, low = (lambda: w.p[w.good[0]].cnt > 8, dict(cnt=0)) if field == "cnt" else (lambda: max(w.p[w.good[0]].U) > 450, dict(U=zeros(w)))
    for _ in range(3):
        while not full() and w.batch(w.few(), 1):
            pass
        w.restore(w.good[1:], True)
        b = w.deal(w.request(w.few(), 1), {j: low for j in w.good[1:]})
        if b:
            w.settle(b, w.close(b))
        if not w.restore(w.good[:1], True):
            break
    return w.game.overrun(w.rec) if field == "cnt" else w.spend()


@play
def early(net, size):
    """A helper does not deal. Gives True if an attempt is settled in a batch that is not dealt."""
    w = World(net, size)
    b = w.deal(w.request(w.few(), 2), skip=[j for j in w.good if j not in w.few()][:1])
    [w.attempt(b, k) for k in range(2)]
    return w.game.undealt


@play
def refund(net, size, how):
    """Batches are released whole, and the coordinator tries to settle them at no charge."""
    w = World(net, size)
    S, old, junk = w.all if how in ("own", "false", "mirror") else w.few(), {}, bytes(32)
    h, helper, next_to = min(set(S) - set(w.C)), [j for j in w.good if j not in S][:1], lambda j: min(set(w.good) - {j})

    def one(K):
        b = w.deal(w.request(S, K))
        if not b:
            return None
        if how == "before":
            w.settle(b, w.close(b))
        if how == "old" and not old:
            old.update(w.close(b))
        [w.attempt(b, k, release=dict(e=zeros(w)) if how == "charge" else {}) for k in range(K)]
        if how == "restart":
            w.start(w.good)
        true = w.close(b, helper if how == "helper" else [i for i in S if i not in w.C])
        lie = lambda j, rep=zeros(w): [(c, rep, w.p[c].told(b["rid"], c, j, rep)) for c in w.C]
        edit = dict(few=lambda j, rs: lie(j), repeat=lambda j, rs: lie(j)[:1] * (w.f + 1), false=lambda j, rs: lie(j) + [(next_to(j), zeros(w), junk)], own=lambda j, rs: lie(j) + [(j, zeros(w), junk)],
                    old=lambda j, rs: lie(j) + [(h, old[h]["rep"], old[h]["tags"][j])], body=lambda j, rs: lie(j) + [(l, zeros(w), t) for l, _, t in rs], none=lambda j, rs: [], short=lambda j, rs: rs + lie(j, ()),
                    mirror=lambda j, rs: lie(j) + [(next_to(j), true[j]["rep"], true[j]["tags"][next_to(j)])]).get(how, lambda j, rs: lie(j) + rs)
        w.settle(b, true, edit, w.good)
        return b
    return w.spend(one)


@play
def ended(net, size, how):
    """Beside an honest coordinator, one false report charges more than the reserve, or one reply from another key takes the room of a fresh key."""
    w = World(net, size, honest=True)
    if how == "report":
        b, c, big = w.deal(w.request(w.few(), 1)), w.C[0], (511,) * 4
        w.settle(b, w.close(b), lambda j, rs: [(l, big, w.p[c].told(b["rid"], c, j, big)) if l == c else (l, r, t) for l, r, t in rs])
        return max(w.p[w.good[0]].U) > 120
    v, h = World(net, size, beside=w, dealer=b"second"), w.good[0]
    while max(v.p[h].U) < 300:
        v.batch(v.few(), 1)
    right, w.p[h] = w.p[h], v.p[h]
    req = w.request(w.few(), 1)
    w.p[h] = right
    req and w.deal(req)
    return not w.batch(w.few(), 4)


@play
def peaked(net, size):
    """Batches of one attempt. Only challenges above the peak at one root are released."""
    w = World(net, size)

    def one(K):
        b = w.deal(w.request(w.few(), 1))
        if b and w.attempt(b, 0, until="low") and spectrum(w.p[w.good[0]].b[b["rid"]]["att"][0]["ct"], 1)[0] > 120:
            w.ask(b, 0, "release")
        return b and (w.settle(b, w.close(b)), True)
    return w.spend(one, 400)


@play
def other(net, size, how):
    """Moves that the tables refuse, and after which nothing shows."""
    w = World(net, size)
    if how == "kid":
        v = World(net, size, beside=w, dealer=b"second")
        h = [j for j in w.good if j not in w.few()][0]
        w.p[h] = v.p[h]
        v.say("deal", *two(w.few(), 2))
    req = w.request(w.few(), 2, approve=how != "batch")
    b = w.deal(req)
    if b and how == "word":
        w.F.stop.add((b["rid"], "word")), w.admit(b), w.F.stop.clear(), w.admit(b)
    if b and how == "abort":
        w.F.stop.add((b["rid"], 0, "low"))
    [w.attempt(b, k) for k in range(2) if b]
    return w.game.thin(True) or w.game.spent(w.rec) or w.game.undealt
