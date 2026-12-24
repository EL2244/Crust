"""Plays on Table 2 for stateless_keygen_toy.py. A play gives True if the move worked."""
import copy

from _stateless_keygen_lead import *

ROOT = 1898495      # a square root of -3
UNITY = (ROOT - 1) * pow(2, -1, Q) % Q


def top(N, f): return range(N - f + 1, N + 1)
def low(N, f): return range(1, f + 1)
def kd0_of(K, lst): return H("kd0", K.pid, K.hash(lst))
def snap(K): return {k: copy.deepcopy(K.P[k].disk) for k in K.good}
def two_keys(*runs): return all(r.get("t") is not None for r in runs) and not same(runs[0]["t"], runs[1]["t"])


def back(K, image):
    """Copies of the honest parties start from these disks."""
    for k, d in image.items():
        K.P[k].disk.clear(), K.P[k].disk.update(copy.deepcopy(d)), K.P[k].forget()


def ready(net, N, f, C, **kw):
    K = Com(net, N, f, C, **kw).greet()
    K.list = K.lst(K.all[:f + 1])
    K.sigs = K.commits(K.list, K.all)
    return K


def key_from(net, a, o3):
    """s1, as the adversary forms it from all values a and the opened cubes."""
    fac = factors(net, o3)
    return secret(net, fac, dict(a=a, square=a * a % Q))[:net.z[0]]


def held_key(K): return K.net.read([(K.x(k), v["share"]) for k, v in K.stored().items()][:K.f + 1], 0)


def skipped(net, N, f, how):
    """A second index opens a second key on one list."""
    K = ready(net, N, f, top(N, f))
    if how in ("old", "filled"):
        net.voids = {(None, 0)}
    first = K.make(K.list, K.sigs, 0, upto="final" if how == "finals" else "key")
    jar = first["cookies"]
    if how == "old":
        first = K.make(K.list, K.sigs, 1, extra=jar, upto="key")
    if how == "told":
        jar = K.make(K.list, K.sigs, 0, extra={k: dict(void=True) for k in K.all}, upto="key")["cookies"]
    if how == "forged":
        jar = {k: dict(cookie=net.rng.bytes(32)) for k in K.all}
    second = K.make(K.list, K.sigs, first["x"] + 1, extra=jar, upto="final" if how == "finals" else "key")
    return two_keys(first, second) and (how != "finals" or any(second.get("finals", {}).get(k) and first["finals"].get(k) for k in K.good))


def carried(net, N, f, how):
    """Copies of all honest disks. A void index on one list frees index 1 on another list, whose index 0 gives a key."""
    K = Com(net, N, f, top(N, f)).greet()
    one, two, image = K.lst(K.all[:f + 1]), K.lst(K.all[1:f + 2]), snap(K)
    net.voids = {(kd0_of(K, one), 0)}
    jar = K.make(one, K.commits(one, K.all), 0, upto="key")["cookies"]
    back(K, image)
    [K.P[c].disk.pop(w, None) for c in K.C for w in ("mark", "commits")]
    sg = K.commits(two, K.all)
    if how == "memory":      # step 7 at index 1 of the first list, on true cookies, binds nobody
        K.call("one", K.good, dict(lst=one, x=1), jar)
    return two_keys(K.make(two, sg, 1, extra=jar if how == "cookie" else {}, upto="key"), K.make(two, sg, 0, upto="key"))


def masked_twice(net, N, f):
    """After a void index, the replies of round 1 at both indices and the cubes fix each a."""
    K = ready(net, N, f, top(N, f))
    net.voids = {(None, 0)}
    u = K.make(K.list, K.sigs, 0)
    v = K.make(K.list, K.sigs, 1, extra=u["cookies"])
    roots = lambda c: [power(c[:net.count], 1862315) * pow(UNITY, k, Q) % Q for k in range(3)]
    hits = [(b, (b * b - a * a - v["r"]["o1"] + u["r"]["o1"]) % Q == 0) for a in roots(u["o3"]) for b in roots(v["o3"])]
    return all(any(h[i] for _, h in hits) for i in range(net.count)) and same(key_from(net, np.array([next(b[i] for b, h in hits if h[i]) for i in range(net.count)]), v["o3"]), held_key(K))


def stalls(net, N, f, how):
    """Cheaters with the lowest numbers, beside an honest coordinator. True if the honest parties do not all end on one key within 12 rounds."""
    K = Com(net, N, f, low(N, f))
    L, h = Lead(K), K.P[K.good[0]]
    net.voids = {(None, 0)} if how in ("void", "absent", "later", "deals", "cookie") else set()
    for c in K.C:
        K.P[c].lie = dict(open=dict(mute=lambda w, x: w == "prove", restarts=True), liar=dict(one=lambda v: (v + 1) % Q, restarts=True), void={}, false={}, cookie=dict(mute=lambda w, x: w == "prove" and x == 1),
                          one=dict(mute=lambda w, x: w not in ("hello", "deal")), passed=dict(mute=lambda w, x: bool(L.kept.get(0)))).get(how, dict(mute=lambda w, x: how in ("crash", "twice") or L.x > 0))
        if how == "one":      # it deals to one honest party only
            K.P[c].deal = lambda hello, ek, deal=K.P[c].deal: deal(hello=hello, ek=ek) if hello["j"] == h.name else None
    h.lie = {"crash at": dict(crash=["ends"], twice=["one", "ends"]).get(how, [None])}
    rounds = []
    for k in K.good[-f:] if how in ("absent", "later", "deals", "cookie") else ():      # requests to the last honest parties are late until index 1, or one round more, or those for deals later still
        K.P[k].lie = dict(late=lambda w, x: L.x == 0 or sum(rounds) < dict(absent=0, later=2).get(how, 4 * (w == "deal")))
    for k in K.good[-f:] if how == "passed" else ():      # no index is void: they are late until a check has passed, and from then on the cheaters are silent
        K.P[k].lie = dict(late=lambda w, x: not L.kept.get(0))
    if how == "false":
        K.greet()
        lst, c = K.lst(K.all[1:f + 2]), min(K.C)
        K.P[c].out = [(K.leads[0][1], dict(commits=dict(lst=lst, sigs=[(("new", c), K.P[c].sign("commit", K.hash(lst)))] * N)))]
    while len(rounds) < 12 and not L.run(1):
        rounds.append(L.x > 0)
    return not (L.out and len({v["kd"] for v in K.stored().values()}) == 1 and len(K.stored()) == N - f)


def unseen(net, N, f, how):
    """A replaced coordinator shows Q commits to one party after the new one has asked for marks, and reads rho. This party may learn the new name only then."""
    K = Com(net, N, f, top(N, f), named=1).greet()
    [K.P[k].appoint(lead=K.leads[1][1]) for k in K.all if how == "now" or k != K.good[-1]]
    one, two = K.lst(K.all[:f + 1]), K.lst(K.all[1:f + 2])
    K.commits(two, K.good[:f])
    sg = K.commits(one, K.all[f:])
    for c in K.C:
        K.P[c].lie = dict(mute=lambda w, x: True)
    L = Lead(K, 1, True)
    assert not L.run(4)
    r, e = K.products(one, 0, K.all)
    assert K.opening(K.call("cubes", K.good[-1:] + sorted(K.C), dict(r, commits=sg), e))[1] is not None
    if how == "later":
        K.P[K.good[-1]].appoint(lead=K.leads[1][1])
    return not L.run()


def unmended(net, N, f, how):
    """A party joins after the first requests reached its host, or a finished party loses its writes twice. The cheaters are silent."""
    K = Com(net, N, f, top(N, f), named=0)
    [K.P[k].appoint(lead=K.leads[0][1]) for k in K.all[how == "joins":]]
    h, L, off = K.P[1], Lead(K), [how == "joins"]
    h.lie = dict(mute=lambda w, x: off[0])
    for c in K.C:
        K.P[c].lie = dict(mute=lambda w, x: how == "joins" or bool(L.out))
    if how == "joins":
        assert not L.run(4)
        off[0] = False
        h.appoint(lead=K.leads[0][1])
        return not L.run()
    assert L.run()
    if how == "draws":      # the seed is lost too, and the draw number comes after the restart
        h.lose(), h.disk.pop("sigma"), h.restart(), L.run(), h.draw()
        return not any(L.run(1) and 1 in K.stored() for _ in range(12))
    for draw in (False, False, True):
        h.lose(draw), h.restart()
        if not any(L.run(1) and 1 in K.stored() for _ in range(12)):
            return True


def filled(net, N, f):
    """A listed party draws anew, is forwarded the hidden seed, and fills its other old bytes from its new seed."""
    K = ready(net, N, f, top(N, f))
    h, g = K.good[:2]
    old = {A: k for c in K.C for A, k in K.P[c].holds(K.list, K.items[c])[3].items()}
    bytes_ = {k: b for c in K.C for k, b in K.P[c].holds(K.list, K.items[c])[2].items()}
    K.P[h].lose(True)
    K.items[h] = []
    K.greet([h]), K.forward(K.list, h, [g])
    y = K.call("one", [h], dict(lst=K.list, x=0)).get(h)
    run = K.make(K.list, K.sigs, 0, who=K.all[1:])
    if y is None:
        return False
    kd0, me = kd0_of(K, K.list), ("new", h)
    for c in K.C:      # the cheaters open the new deal of h
        it = K.items[c][-1]["item"]
        body = net.unseal(net.decaps(K.P[c].seed(me), it["ct"]), it["box"], K.pid, me, ("new", c), it["hk"], "deal", H(K.items[c][-1]["T"]))
        bytes_.update({(me, A): b for A, b in zip([A for A in sets(K.p) if h in A and c in A], body) if g not in A})
    odd = [A for A in sets(K.p) if h in A and g not in A]
    new = {A: H((kd0, A), [bytes_[e["i"], A] for e in K.list if e["i"][1] in A]) for A in odd}
    u, v = (shares(net, K.p, S, kd0, 0, K.x(h)) for S in ({A: old[A] for A in odd}, new))
    true = net.read(K.pts(K.call("one", K.all[1:2 * f + 2], dict(lst=K.list, x=0))), K.x(h))
    d = (v["a"] - u["a"]) % Q
    mine = (y - true - d * d - (v["one"] - v["a"] ** 2) + (u["one"] - u["a"] ** 2)) % Q * power(2 * d % Q, Q - 2) % Q
    theirs = [(K.x(c), shares(net, K.p, {A: k for A, k in old.items() if c in A}, kd0, 0, K.x(c))["a"]) for c in K.C]
    return same(key_from(net, net.read([(K.x(h), mine)] + theirs, 0), run["o3"]), held_key(K))


def two_lists(net, N, f, how):
    """Two lists of one purpose open two values of rho, with no copy of a disk."""
    K = Com(net, N, f, top(N, f)).greet()
    one, two, C = K.lst(K.all[:f + 1]), K.lst(K.all[1:f + 2]), sorted(K.C)
    sg = [[], []]
    if how == "lost":
        sg[0] = K.commits(one, K.good[:f + 1] + C)
        K.P[K.good[0]].lose()
        [K.P[c].disk.pop("mark") for c in C]
        sg[1] = K.commits(two, K.good[:1] + K.good[f + 1:] + C)
    views, out = [K.products(l, 0, K.all) for l in (one, two)], []
    for (r, e), s, h in zip(views, sg, (K.good[1], K.good[-1])):
        out.append(r and K.opening(K.call("cubes", [h] + C, dict(r, commits=s), e))[1])
        [K.P[c].disk.pop("commits", None) for c in C]
    return all(o is not None for o in out) and not same(out[0][net.count:], out[1][net.count:])


def shifted(net, N, f):
    """A false reply in round 1. One party has lost its writes and takes part B under repair."""
    K = ready(net, N, f, top(N, f))
    K.P[K.good[0]].lose()
    who = K.good[:1] + sorted(K.C)
    r, e = K.products(K.list, 0, K.all, shift=5)
    false = K.opening(K.call("cubes", who, dict(r, commits=K.sigs), e))[1]
    run = K.make(K.list, K.sigs)
    return false is not None and same(key_from(net, (false - run["o3"])[:net.count] * pow(5, -1, Q) % Q, run["o3"]), held_key(K))


def dropped(net, N, f):
    """A key at index 1, and a restart of each honest party."""
    net.voids = {(None, 0)}
    K = born(net, N, f, top(N, f))
    [K.P[k].restart() for k in K.good]
    return not K.stored()


def mended(net, N, f, how):
    """A party that lost its writes is repaired on false replies."""
    K = born(net, N, f, top(N, f))
    h, run, fin = K.good[0], K.run, K.stored()[K.good[1]]
    K.P[h].lose()
    o = [(run["o"][0] + (how != "bare")) % Q] + run["o"][1:]
    kd, rho, _ = ending(net, K.p, K.P[min(K.C)].stored()[1], kd0_of(K, K.list), 0, 0, o)
    own = [(("new", c), K.P[c].sign("final", kd, H(rho, o[3]))) for c in K.C]
    more = dict(kd=fin["kd"], hp=H(fin["rho"], fin["t"])) if how == "told" else {}
    ask(K.P[h], "repair", lst=K.list, items=K.items[h], commits=[] if how == "bare" else K.sigs, finals=dict(few=own, again=own * 2).get(how, sigs(run["finals"])), x=0, o=o, **more)
    return h in K.stored() and not K.true()


def spoken(net, N, f): return falls(born(net, N, f, top(N, f)))      # reports of commits go out in the clear


def table2(both):
    return (("index", "a later index needs a void one: two keys open on one list", both(skipped, "none")), ("cookie", "the MAC of a cookie: the same", both(skipped, "forged")),
            ("cookie index", "a cookie names its index: the same", both(skipped, "old")), ("cookie list", "a cookie names its list: the same, on copied disks", both(carried, "cookie")),
            ("void list", "the view in memory is on this list: the same, on copied disks", both(carried, "memory")),
            ("void formed", "a party counts the zeros itself: the same", both(skipped, "told")), ("void stops", "no step 10 on a void index: the same", both(skipped, "filled")),
            ("index, one kd", "both the index and one kd: honest parties sign two keys", both(skipped, "finals")),
            ("view index", "the first view names the index: the key shows", both(masked_twice)), ("input index", "the values a read the index: the run does not end", both(stalls, "void")),
            ("final index", "the final state holds the index: a restart drops a true key, which it rebuilds from the replies", both(dropped)),
            ("own bytes", "own bytes meet the listed table: the key shows", both(filled)), ("ban", "no commit after a loss: two lists open", both(two_lists, "lost")),
            ("commits", "Q commits before step 9: the same", both(two_lists, "none")), ("check", "the own pass before step 9: the key shows", both(shifted)),
            ("replies count", "f + 1 final signatures in a repair: a false share is stored", both(mended, "few")), ("replies distinct", "distinct signers: the same", both(mended, "again")),
            ("replies formed", "kd is formed from the replies: the same", both(mended, "told")),
            ("no bytes", "a report holds no byte: the key shows", both(spoken, forms=True)), ("report commits", "commits are reported: the run stalls after rho was read", both(unseen, "now")),
            ("named later", "each new name brings a report: the same, or no end after a late join", both(unseen, "later") + both(unmended, "joins")),
            ("report hello", "a report holds the hello of a party with no final state: no repair", both(unmended, "loses")), ("hello repairs", "each such hello starts a repair: the same", both(unmended, "loses")),
            ("draw report", "each draw brings a report: the same", both(unmended, "draws")), ("report again", "a second, equal report is taken: no end, or no repair", both(stalls, "twice") + both(unmended, "loses")),
            ("resend", "a report brings open requests again: the run does not end", both(stalls, "crash")), ("stays open", "a report closes no request: the same", both(stalls, "open")),
            ("liar stays", "a report frees no liar: the same", both(stalls, "liar")), ("lead commits", "distinct commits at the coordinator: the same", both(stalls, "false")),
            ("index closes", "open requests count for their index only: the same", both(stalls, "later")),
            ("owed draw", "other windows while a signature is owed on each kept check: the same", both(stalls, "absent")), ("owed draw", "the same with no void index", both(stalls, "passed")),
            ("owed carry", "steps 9 and 10 carry a check on which none is owed, at seven parties: the same, where they carry the first kept check", both(stalls, "absent")[1:]),
            ("owed carry", "the same with no void index", both(stalls, "passed")[1:]),
            ("cookie again", "an open request goes again when a cookie comes later: the run does not end", both(stalls, "cookie")),
            ("listing", "N - f parties have an item of each listed dealer: the same", both(stalls, "one")), ("replay", "lower indices run again: the same", both(stalls, "absent") + both(stalls, "deals")),
            ("lower live", "they run again, and a kept transcript does not serve: the same", both(stalls, "absent")))


def idle2(both):
    return (("rho index", "the index in the labels of rho", both(masked_twice) + both(stalls, "void")),
            ("one kd", "the test of a stored kd alone", both(skipped, "finals")), ("index", "the rule on the index alone, for final signatures on two keys", both(skipped, "finals")),
            ("owed carry", "a check on which none is owed, at four parties", both(stalls, "absent")[:1] + both(stalls, "passed")[:1]),
            ("owed carry", "a check on which none is owed, at seven parties, where a request carries all kept checks", both(stalls, "absent", form="all checks")[1:] + both(stalls, "passed", form="all checks")[1:]),
            ("index closes, owed carry", "both the index of open requests and a check on which none is owed, at four parties", both(stalls, "later")[:1]),
            ("owed draw, owed carry", "both other windows and a check on which none is owed, at four parties", both(stalls, "absent")[:1] + both(stalls, "passed")[:1]), ("repair commits", "commits in a repair", both(mended, "bare")))
