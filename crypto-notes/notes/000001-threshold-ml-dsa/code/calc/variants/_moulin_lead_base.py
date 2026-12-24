"""Parties and plays for Table D, for moulin_lead_inputs.py: tasks and roles, the tag test, the request for coins, and the reading of "signed"."""
from _moulin_lead_party import *

ZERO = bytes(32)
def point(co, x): return sum((c * pow(x, k, PRIME) for k, c in enumerate(co)), Lin())


def fixed(net, form):
    """True if the view fixes this form."""
    known, pivots = net.close(), {}
    hidden = {v for (k, _, _), v in net.var.items() if k not in known} | set(net.keyvars)
    for x in net.forms + [form]:
        r = {k: v for k, v in x.c.items() if k in hidden}
        while r and max(r) in pivots:
            t, p = r[max(r)], pivots[max(r)]
            r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        if r:
            pivots[max(r)] = {k: v * pow(r[max(r)], -1, PRIME) % PRIME for k, v in r.items()}
    return not r


class Holder(Party):
    """A party of a batch, on linear forms. It deals a mask and a nonce, opens its share less the mask, and answers one challenge."""

    def __init__(s, net, i, share): super().__init__(net, i); s.i, s.sh, s.approved = i, share, set()
    def key(s, j):
        """With the rule dropped, a pair key that the party does not hold reads as zeros."""
        s.need(it_holds_the_pair_key=j in s.sh["keys"])
        return s.sh["keys"].get(j, ZERO)

    def tags(s, label): return s.net.show({j: H(s.key(j), label, s.i, j, s.th) for j in s.S if j != s.i})
    def auth(s, label, tags): base(tags == {j: H(s.key(j), label, j, s.i, s.th) for j in s.S if j != s.i})

    @step("S", "W", "nonces", "T?", "f?")
    def task(s, S, W, nonces, T=None, f=None):
        T, s.f = (s.sh["T"], s.sh["f"]) if s.keeps("T and f from the share") or T is None else (T, f)
        helped = 2 * s.sh["f"] >= s.sh["T"]
        base(s.i in S and set(W) <= set(S) and rising(W) and (len(S) > 2 * s.f if helped else W == sorted(set(S))))
        s.need(exactly_T_signers=not helped or len(W) == T)
        s.need(each_line_once=rising(S), lines_of_the_description=1 <= min(S) and max(S) <= s.sh["N"], T_lines=len(S) >= T)
        s.S, s.W, s.th = S, W, H(S, W, nonces, s.sh["name"])
        co = s.net.stream(s.fresh(), 2 * s.f + 2, "deal") if s.i in S[:2 * s.f + 1] else np.array([Lin()] * (2 * s.f + 2), object)
        s.own = [co[:s.f + 1], co[s.f + 1:]]
        return s.net.show({j: [point(c, j) + s.pad(s.i, j)[k] for k, c in enumerate(s.own)] for j in S if j != s.i})

    def pad(s, a, b): return s.net.stream(s.net.F(s.key(a + b - s.i), "run", s.th), 2, a, b)

    @step("dealt")
    def commit(s, dealt):
        base(set(dealt) == set(s.S) - {s.i})
        s.m, s.y = (point(c, s.i) + sum((v[k] - s.pad(j, s.i)[k] for j, v in dealt.items()), Lin()) for k, c in enumerate(s.own))
        return s.tags("committed")

    @step("tags")
    def enter(s, tags):
        s.auth("committed", tags)
        return s.net.show(s.sh["x"] - s.m)

    @step("M", "helps?")
    def request(s, M, helps=None):
        helps = s.i not in s.W if s.keeps("the role from the own batch") or helps is None else helps
        base(helps or M in s.approved)
        s.M, s.th = M, H(s.th, M)
        return s.tags("spent")

    @step("tags")
    def answer(s, tags):
        s.auth("spent", tags)
        return s.net.show(s.y + num("c", s.M) * s.sh["x"])


def session(net, T, N, f, bad, S, W, approve, task={}, ask={}):
    """One batch and one phase. Cheaters and strangers deal zeros and tag under the keys that they hold. It gives the key, or a signature on fewer than T consents."""
    key = net.secret(1)[0]
    co, name, keys = [key, *net.stream(net.rng.bytes(32), f, "key")], net.rng.bytes(32), {frozenset(p): net.rng.bytes(32) for p in itertools.combinations(range(1, N + 1), 2)}
    net.tell(ZERO, *(k for p, k in keys.items() if p & set(bad)))
    net.show([point(co, i) for i in bad])
    hs = {i: Holder(net, i, dict(T=T, f=f, N=N, name=name, x=point(co, i), keys={j: keys[frozenset((i, j))] for j in range(1, N + 1) if j != i})) for i in set(S) - set(bad) if 1 <= i <= N}
    [hs[i].approved.add(b"m") for i in approve]
    nonces = net.rng.bytes(32)
    deals = {i: h.task(S=S, W=W, nonces=nonces, **task) for i, h in hs.items()}
    if None in deals.values():
        return ""
    theirs = lambda i, label: {j: H(keys.get(frozenset((i, j)), ZERO), label, j, i, hs[i].th) for j in set(S) - set(hs)}
    round_ = lambda sent, label: {i: {**theirs(i, label), **{j: t[i] for j, t in sent.items() if t and j != i}} for i in hs}
    tags = {i: h.commit(dealt={j: deals[j][i] if j in hs else list(h.pad(j, i)) for j in set(S) - {i}}) for i, h in hs.items()}
    [hs[i].enter(tags=t) for i, t in round_(tags, "committed").items()]
    if net.fixes():
        return "key"
    tags = {i: h.request(M=b"m", **ask) for i, h in hs.items()}
    [hs[i].answer(tags=t) for i, t in round_(tags, "spent").items() if tags[i]]
    if fixed(net, sum((h.own[1][0] for h in hs.values()), Lin()) + num("c", b"m") * key):
        return "signed" if len(approve) + len(bad) >= T else "forged"
    return ""


def lower(net): return session(net, 5, 8, 2, (1, 2), [1, 2, 3], [1, 2, 3], (), dict(T=3, f=1)) == "key"
def outside(net, S=[1, 2, 3, 9, 10]): return session(net, 5, 8, 2, (1, 2), S, S, ()) == "key"
def few(net, S): return session(net, 6, 8, 2, (4, 5), S, sorted(set(S)), (1, 2, 3)) == "forged"  # five lines at 6 of 8, so that 2f + 1 parties deal
def no_signer(net, T): return session(net, T, 2 * T - 1, T - 1, range(1, T), list(range(1, 2 * T)), list(range(1, T)), ()) == "forged"
def as_helper(net, T): return session(net, T, 2 * T - 1, T - 1, range(1, T), list(range(1, 2 * T)), list(range(1, T + 1)), (), ask=dict(helps=True)) == "forged"


B = 3  # blocks of the key
MASKS, EXTRA = 2 * B + 3, 8  # masks of x_0 to x_B, of the MAC key and of the tags; a1, b1, m1, a2, b2, m2, the blind and the coin


class Old(Party):
    """An old party of a helped resharing, on numbers. Its share holds x_0 to x_B, the MAC key and the tags."""

    def __init__(s, net, i, share, S, new, f): super().__init__(net, i); s.i, s.sh, s.S, s.new, s.f = i, share, S, new, f

    def deal(s):
        s.co = [poly(s.net.rng, int(s.net.rng.integers(PRIME)), s.f) for _ in range(MASKS + EXTRA)]
        return {j: [value(c, j) for c in s.co] for j in s.new}

    def term(s): return [(weight(s.S, s.i) * x - c[0]) % PRIME for x, c in zip(s.sh, s.co)]

    @step("r")
    def comb(s, r):
        s.need(the_tag_test=False)
        return sum(pow(r, k, PRIME) * x for k, x in enumerate(s.sh[:B + 1])) % PRIME


class New(Party):
    def __init__(s, net, j, new, S, f, f_old): super().__init__(net, j); s.j, s.new, s.S, s.f, s.f_old, s.at, s.stored = j, new, S, f, f_old, 0, None

    def opened(s, n, lists, own):
        base(s.at == n and all(list(c) == s.new and c[s.j] == x and fits(c, s.f) for c, x in zip(lists, own, strict=True)))
        s.at += 1
        return [at(dict(list(c.items())[:s.f + 1]), 0) for c in lists]

    @step("dealt")
    def take(s, dealt):
        s.all = [sum(v) % PRIME for v in zip(*dealt.values(), strict=True)]
        s.a1, s.b1, s.m1, s.a2, s.b2, s.m2, s.blind, s.r = s.all[MASKS:]
        first = s.new[:2 * s.f + 1]
        return [(weight(first, s.j) * (a * b - m) if s.j in first else 0) % PRIME for a, b, m in ((s.a1, s.b1, s.m1), (s.a2, s.b2, s.m2))]

    @step("d", "c")
    def sums(s, d, c):
        s.d, s.x, s.c1, s.c2 = d, [(m + v) % PRIME for m, v in zip(s.all[:MASKS], d, strict=True)], s.m1 + c[0], s.m2 + c[1]
        s.own = [s.r]
        return s.own

    @step("lists")
    def round(s, lists):
        n, w = s.at, lambda xs, one: sum(pow(s.coin, k + one, PRIME) * x for k, x in enumerate(xs))
        got = s.opened(n, lists, s.own)
        if n == 0:
            s.coin = got[0]
            s.own = [s.x[B + 1] - s.a1, w(s.x[:B + 1], 1) - s.b1, s.blind + w(s.all[:-2], 1)]
        elif n == 1:
            s.own = [got[0] * (got[1] + s.b1) + got[1] * s.a1 + s.c1 - w(s.x[B + 2:], 1) - s.b2]
        elif n == 2:
            s.own = [got[0] * s.a2 + s.c2]
        else:
            s.last, s.own = got[0], [w(s.all[:B + 1], 0)]
        s.own = [v % PRIME for v in s.own]
        return s.own

    @step("old?", "new?")
    def store(s, old=None, new=None):
        """With the rule dropped it tests Fit and Agree on a list of the old parties, as majority Moulin does."""
        s.need(the_tag_test=s.at == 4 and s.last == 0)
        if old:
            gap = sum(pow(s.coin, k, PRIME) * v for k, v in enumerate(s.d[:B + 1]))
            base(s.keeps("the tag test") or list(old) == s.S and fits(old, s.f_old) and (at(old, 0) - s.opened(4, [new], s.own)[0] - gap) % PRIME == 0)
        s.stored = s.x


def move(net, T, shift):
    """A resharing from T old parties, of which one is honest. The cheaters shift one block and guess the shift of its tag. It gives the stored values beside the true ones."""
    f, r, S, new = T - 1, net.rng, list(range(1, T + 1)), list(range(1, 2 * T))
    x, mac = [int(v) for v in r.integers(0, PRIME, B + 1)], int(r.integers(1, PRIME))
    true = x + [mac] + [mac * v % PRIME for v in x]
    co = [poly(r, v, f) for v in true]
    olds, news = {i: Old(net, i, [value(c, i) for c in co], S, new, f) for i in S}, {j: New(net, j, new, S, f, f) for j in new}
    deals = {i: o.deal() for i, o in olds.items()}
    c = [sum(v) % PRIME for v in zip(*(p.take(dealt={i: deals[i][j] for i in S}) for j, p in news.items()))]
    d = [sum(v) % PRIME for v in zip(*(o.term() for o in olds.values()))]
    d[1], d[B + 3] = (d[1] + shift) % PRIME, (d[B + 3] + shift * int(r.integers(PRIME))) % PRIME
    sent = {j: p.sums(d=d, c=c) for j, p in news.items()}
    for n in range(4):
        lists = [{j: v[k] for j, v in sent.items()} for k in range(len(sent[1]))]
        coin = at(lists[0], 0) if n == 0 else coin
        sent = {j: p.round(lists=lists) for j, p in news.items()}
    own = olds[T].comb(r=coin)
    comb = lambda o: sum(pow(coin, k, PRIME) * v for k, v in enumerate(o.sh[:B + 1])) % PRIME
    old = {i: (comb(olds[i]) + (shift * coin * pow(weight(S, 1), -1, PRIME) if i == 1 else 0)) % PRIME for i in S[:-1]}
    [p.store(**(dict(old={**old, T: own}, new={j: v[0] for j, v in sent.items()}) if own is not None else {})) for p in news.values()]
    return all(p.stored for p in news.values()) and ([at({j: p.stored[k] for j, p in news.items()}, 0) for k in range(MASKS)], true)


def shifted(net, T):
    got = move(net, T, 1)
    return got and got[0][:B + 1] != got[1][:B + 1]


class Place(Party):
    """A party of the form for changing committees: rounds 0 and 1, the request for coins, and a deal under pads from run keys."""

    def __init__(s, net, i, eks, x, form, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.eks, s.x, s.form, s.kept, s.run = i, eks, x, form, {}, None
        s.dk, eks[i] = net.pair("kem")
        s.sk, eks["link", i] = net.pair("sig")
        if corrupt:
            net.tell(s.dk), net.show(x)

    @step("kind", "invited")
    def invite(s, kind, invited):
        r = s.run = dict(kind=kind, inv=(kind, invited), nc=s.fresh(), at=0, coins={}, ct={}, half={})
        for j in (j for j in invited if j != s.i and min(s.i, j) < 128):
            r["coins"][j] = s.kept.setdefault(j, s.fresh()) if s.form == "kept" else s.fresh()
            r["ct"][j], ss = s.net.encaps(s.eks[j], r["coins"][j])
            r["half"][j] = s.net.F(ss, "half", r["inv"], r["nc"], s.i, j, r["ct"][j])
        if kind == "batch" and s.form != "kept" and s.keeps("coins are erased in a batch"):
            r["coins"] = {}
        return s.net.show(dict(nc=r["nc"], ct=r["ct"], hash={j: H("half", x) for j, x in r["half"].items()}))

    @step("nc", "ct", "hash")
    def disputes(s, nc, ct, hash):
        """It gives a dispute on each half that misses its hash, with a signature in a signed key run."""
        r = s.run
        base(r and r["at"] == 0 and nc[s.i] == r["nc"] and set(ct) == set(r["ct"]) == set(hash))
        r.update(at=1, list=nc, got=ct, theirs={j: s.net.F(s.net.decaps(s.dk, c), "half", r["inv"], nc[j], j, s.i, c) for j, c in ct.items()})
        signs = s.form != "plain" and r["kind"] == "move"
        return {j: signs and s.net.sign(s.sk, (r["inv"], nc[j], j, s.i, ct[j])) for j in ct if H("half", r["theirs"][j]) != hash[j]}

    @step()
    def coins(s):
        r = s.run
        base(r)
        s.need(coins_after_both_rounds=r["at"] >= 1, no_coins_after_the_task=r["at"] <= 1, no_coins_in_a_batch=r["kind"] == "move",
               no_coins_in_a_signed_run=s.form == "plain" or r["kind"] == "batch", no_coins_beside_kept_secrets=s.form != "kept")
        if s.keeps("a party that shows coins stops"):
            s.run = None
        return s.net.show(r["coins"])

    @step("j", "sig", "key?", "seen?")
    def dispute(s, j, sig, key=None, seen=None):
        """A signed dispute of receiver j. The string and the key come from the own record."""
        r = s.run
        base(r and r["at"] == 1 and r["kind"] == "move" and s.form != "plain" and j in r["ct"])
        key = s.eks["link", j] if s.keeps("the link key of the receiver") or key is None else key
        own = (r["inv"], r["nc"], s.i, j, r["ct"][j]) if s.keeps("a dispute is read on the own record") or seen is None else seen
        s.need(a_dispute_is_signed=lambda: s.net.valid(key, sig, own))
        s.kept.pop(j, None)
        r["at"] = 9  # it takes no task with this place, and the play needs no other
        return s.net.show(r["coins"][j] if s.keeps("one coin opens") else r["coins"])

    def pad(s, a, b):
        r, j = s.run, a + b - s.i
        one, two = s.net.F(r["half"][j], "pair", s.i, j, r["rid"], r["got"][j]), s.net.F(r["theirs"][j], "pair", j, s.i, r["rid"], r["ct"][j])
        s.net.rule((one, two), xor(one, two))
        return s.net.stream(xor(one, two), 1, a, b)[0]

    @step()
    def task(s):
        r = s.run
        base(r and r["at"] == 1)
        r.update(at=2, rid=H(r["inv"], r["list"]))
        if s.form != "kept" and s.keeps("coins are erased at the task"):
            r["coins"] = {}
        if s.i < 128:
            v = s.net.stream(s.fresh(), 3, "deal")
            r["co"] = [v[:2], [v[0], v[2]]]
            return s.net.show({j: point(r["co"][j > 128], j % 128) + s.pad(s.i, j) for j in r["ct"]})

    @step("dealt")
    def offset(s, dealt):
        r = s.run
        base(r and r["at"] == 2 and s.i < 128)
        r["at"] = 3
        return s.net.show(s.x - point(r["co"][0], s.i) - sum((v - s.pad(j, s.i) for j, v in dealt.items()), Lin()))


def handed(zero, i): return dict(nc={j: m["nc"] for j, m in zero.items()}, **{k: {j: m[k][i] for j, m in zero.items() if i in m[k]} for k in ("ct", "hash")})


def keyed(net, form, *runs):
    """Runs among honest places only. A run is a kind and the round after which the coordinator asks for coins. It tells whether the key shows, and whether coins do."""
    co, eks = [net.secret(1)[0], *net.stream(net.rng.bytes(32), 1, "key")], {}
    ps, shown, ends = {i: Place(net, i, eks, point(co, i) if i < 128 else None, form) for i in (1, 2, 3, 129, 130, 131)}, False, 0
    for kind, ask in runs:
        who = [i for i in ps if kind == "move" or i < 128]
        asks = lambda n: n == ask and any([ps[i].coins() for i in who])
        zero = {i: ps[i].invite(kind=kind, invited=who) for i in who}
        shown |= asks(0)
        [ps[i].disputes(**handed(zero, i)) for i in who]
        shown |= asks(1)
        deals = {i: d for i in who if (d := ps[i].task())}
        shown |= asks(2)
        ends += all([ps[i].offset(dealt={j: d[i] for j, d in deals.items() if j != i}) is not None for i in (1, 2, 3)])
        shown |= asks(3)
    return dict(key=net.fixes() > 0, coins=shown, ends=ends)


def disputed(net, how):
    """Kept encapsulations, with one cheater at old place 3. After a move that ends, a second run brings disputes. True if the key shows."""
    co, eks = [net.secret(1)[0], *net.stream(net.rng.bytes(32), 1, "key")], {}
    ps = {i: Place(net, i, eks, point(co, i) if i < 128 else None, "kept", i == 3) for i in (1, 2, 3, 129, 130, 131)}
    for last in (False, True):
        zero = {i: p.invite(kind="move", invited=list(ps)) for i, p in ps.items()}
        if last and how == "record":  # the cheater sends false hashes, and places 1 and 2 sign disputes on its leaves
            zero[3]["hash"].update({1: bytes(32), 2: bytes(32)})
        said = {i: p.disputes(**handed(zero, i)) for i, p in ps.items()}
        if not last:
            deals = {i: d for i, p in ps.items() if (d := p.task())}
            [ps[i].offset(dealt={j: d[i] for j, d in deals.items() if j != i}) for i in (1, 2, 3)]
    for i, j in ((1, 2), (2, 1)):
        on = lambda k: (("move", list(ps)), zero[i]["nc"], i, k, zero[i]["ct"][k])
        fair = (("move", list(ps)), zero[3]["nc"], 3, j, zero[3]["ct"][j])
        ps[i].dispute(**dict(none=dict(j=j, sig=net.rng.bytes(32)), key=dict(j=j, sig=net.sign(ps[3].sk, on(j)), key=eks["link", 3]),
                             record=dict(j=j, sig=said[j].get(3), seen=fair), all=dict(j=3, sig=net.sign(ps[3].sk, on(3))))[how])
    return net.fixes() > 0


class Maker(Party):
    """The end of a key generation for changing committees. The key is the sum of values that the seeds give."""

    def __init__(s, net, i, pair): super().__init__(net, i); s.i, s.pair, s.seed, s.at, s.stored = i, pair, s.fresh(), 0, False
    def part(s): return s.net.stream(s.seed, 1, "key")[0]

    @step()
    def disclose(s):
        s.need(no_disclosure_after_the_last_echo=s.at == 0)
        base(s.seed)
        if s.keeps("a party that discloses stores nothing"):
            s.at = 9
        return s.net.show(s.seed)

    @step()
    def echo(s):
        base(s.at == 0)
        s.at = 1
        if s.keeps("the seed is erased with the last echo"):
            s.seed = None
        return {j: H("last", k, s.i, j) for j, k in s.pair.items()}

    @step("tags")
    def keep(s, tags):
        base(s.at == 1 and tags == {j: H("last", k, j, s.i) for j, k in s.pair.items()})
        s.stored = True


def disclosed(net, when):
    """Three honest parties. The coordinator asks for disclosure before or after the last echo. It gives whether a key is stored, and whether it shows."""
    keys = {frozenset(p): net.rng.bytes(32) for p in itertools.combinations((1, 2, 3), 2)}
    ms = {i: Maker(net, i, {j: keys[frozenset((i, j))] for j in (1, 2, 3) if j != i}) for i in (1, 2, 3)}
    key = sum((m.part() for m in ms.values()), Lin())
    when == "before" and [m.disclose() for m in ms.values()]
    tags = {i: m.echo() for i, m in ms.items()}
    [m.keep(tags={j: t[i] for j, t in tags.items() if t and j != i}) for i, m in ms.items()]
    when == "after" and [m.disclose() for m in ms.values()]
    return any(m.stored for m in ms.values()), fixed(net, key)


class Game(Party):
    """The judge of the game. It knows the sharings of the key, and is told of phases and of each honest start."""

    def __init__(s, net, pk, sharings): super().__init__(net, "game"); s.pk, s.sharings, s.phases = pk, sharings, []

    @step("pk", "name", "T", "N", "corrupt", "signers", "begun", "M")
    def phase(s, pk, name, T, N, corrupt, signers, begun, M):
        base(pk == s.pk)
        s.need(a_sharing_of_the_key=name in s.sharings)
        T, N, corrupt = s.sharings.get(name, (T, N, corrupt))
        s.need(T_signers=len(set(signers)) >= T, signers_of_its_committee=all(1 <= i <= N for i in signers))
        return all(i in begun for i in signers if i <= N and i not in corrupt)


def counted(net, signers, own=False, begun=()):
    name = net.rng.bytes(32)
    return Game(net, b"pk", {name: (5, 8, [1, 2])}).phase(pk=b"pk", name=net.rng.bytes(32) if own else name, T=5, N=8, corrupt=list(range(1, 9)), signers=signers, begun=list(begun), M=b"m")
