"""Pingo for helpers and larger groups, as messages between parties, with the tests of Tables A to D of proofs/pingo-wider-check.md.

Run: python3 wider_check_inputs.py   (about two minutes)

Each play is a move of a lying coordinator beside at most two cheaters. It must fail under all rules and work with the rule of its row dropped (Table 2). One control has three cheaters, and moves of Table 1 run under all rules.
Key generation and the engines for coins are ideal (dealt_coin_inputs.py runs the engine on dealt bits), and no key check runs. Plays run on a small attempt, and the last part signs at true sizes for a stock verifier.
The key of the small attempt is one residue and hides nothing, so a signature there counts only as a sum of responses that the honest signers released.
wider_check_forgeries.py plays the moves on approvals and on active sets at true sizes.
"""
from functools import reduce

from _wider_parties import *

TEXT, SMALL = (b"", b"message"), Small()


class World(Net):
    def __init__(n, seed=0, drop=(), layer=SMALL, window=(64, 96)):
        super().__init__(seed, drop)
        n.layer, n.window, n.coins, n.C = layer, window, Coins(n), set()


def greedy(S, size, f, i=0):
    """A short covering."""
    rest = [j for j in S if j != i]
    todo, out = set(combinations(rest, f)), []
    while todo:
        out.append(max(combinations(rest, size), key=lambda U: sum(set(W) <= set(U) for W in todo)))
        todo = {W for W in todo if not set(W) <= set(out[-1])}
    return out


def cover(S, f):
    T = len(S)
    return dict(coin=greedy(S, (T - 1) // 2, f), masks={i: greedy(S, T - f - 1, f, i) for i in S}, bits={i: greedy(S, (T - 1) // 2, f, i) for i in S})


ALL = lambda n: tuple(range(1, n + 1))
FORMS = dict(ramp=((5, 5, 2, 3, "ramp", "seeds"), None), wide=((5, 5, 2, 4, "ramp", "seeds"), None), triangle=((5, 5, 2, 3, "triangle", "seeds"), ((1, 2), (3, 4, 5))),
             stock=((6, 5, 2, 3, "stock", "seeds"), ((1, 2), (3, 4), (5, 6))), ones=((5, 5, 2, 5, "teams", "seeds"), tuple((i,) for i in ALL(5))),
             seven=((7, 5, 2, 3, "teams", "seeds"), ((1, 2), (3, 4), (5, 6, 7))), eight=((8, 5, 2, 4, "teams", "seeds"), ((1, 2), (3, 4), (5, 6), (7, 8))),
             cover=((7, 7, 2, 3, "teams", "cover"), ((1, 2), (3, 4), (5, 6, 7))), dealt=((5, 5, 2, 5, "teams", "dealt"), tuple((i,) for i in ALL(5))),
             three=((7, 7, 3, 7, "teams", "dealt"), tuple((i,) for i in ALL(7))), pairs=((8, 5, 2, 4, "teams", "dealt"), ((1, 2), (3, 4), (5, 6), (7, 8))))


def born(net, form, C, **change):
    row, teams = FORMS[form]
    d = dict(row=row, teams=teams, T0=row[2] + 1, window=net.window, blind=True, a=2 if form == "three" else 1, sets={ALL(7): cover(ALL(7), 2)} if form == "cover" else {}) | change
    net.C = set(C)
    return keygen(net, Signer, d, C)


def start(net, form, C, sizes=(6, 6), edit=None, S=None, K=None, lies={}, name={}, **change):
    """A key, a set-up where the row asks for one, and a ready pool."""
    K = K or born(net, form, C, **change)
    if not K:
        return None
    d = K[1].store["desc"]
    N, T, _, _, kind, _ = d["row"]
    S = S or (ALL(N) if T == N else (1, 2, 3, 5, 7) if N > 6 else (1, 2, 3, 4, 5))
    for i, lie in lies.items():
        K[i].lie = lie
    more = {} if on_seeds(d) or "run" in name else dict(run=setup(K, ALL(N)))
    if kind in ("teams", "stock"):
        more["active"] = tuple(max(set(t) & set(S), key=lambda j: (j in C, -j)) for t in d["teams"] if set(t) & set(S))
    r = Run(K, S, list(sizes), edit, **(more | name))
    return r if r.pool() else None


def agree(r, who, text=TEXT):
    for i in who:
        r.K[i].approved.add(r.word(i, text))


def honest(form, V, **change):
    def play(net):
        r = start(net, form, (), (6,) * 4, **change)
        agree(r, V)
        sig = r.sign(V, TEXT)
        return sig and net.layer.verify(r.K[1].store["pk"], *TEXT, sig)
    return play


def good(r): return [i for i in r.S if i not in r.net.C]
def inside(r, v): return r.net.window[0] <= v % 2**r.L.bits < r.net.window[1]
def ends(net): return {x for i, _, x in net.refused if i not in net.C}


def known(form, C, **change):
    """The cheaters add up the pieces in their stores, each up to twice, and find a sum that fits the public key."""
    def play(net):
        if K := born(net, form, C, **change):
            held = list({G: v for c in C for G, v in K[c].store["pieces"]}.values())
            return any(net.layer.public(sum(a * v for a, v in zip(x, held)), None) == K[C[0]].store["pk"] for x in product(range(3), repeat=len(held)))
    return play


def stuck(net):
    """Six approvers among five holders, who all approve: a list is too short, holds a number twice or holds a number with no holder."""
    if K := born(net, "ramp", (), T0=6):
        runs = [(start(net, "ramp", (), K=K), V) for V in (ALL(5), (*ALL(5), 5), ALL(6))]
        return not any(agree(r, r.S) or r.sign(V, TEXT) for r, V in runs) and ends(net) > {"count of approvers", "distinct approvers", "approvers are holders"}


def reads(r, i):
    """True if the cheaters compute the mask on kappa of the honest i, from their keys and from roots that read no seed."""
    o, mask = r.o(i), 0
    A = r.K[i].sets(o, i)[0]
    for U in (U for U in o["lists"]["masks"][i] if i not in U):
        G = tuple(j for j in r.S if j not in U)
        c = next((c for c in G if c in r.net.C), None)
        mask += draw(P, 1, r.K[c].group(r.o(c), G) if c else H("sigma", r.kid, G, []), G, ("kappa", o["pid"], A, i))[0] % STEP
    return r.got["roots"][i]["kappa"][A][0] - mask == o["aux"][A]["kappa"][0]


def short_lists(use, change):
    c = cover(ALL(7), 2)
    return {**c, use: {**c[use], 1: change(c[use][1])}}


bare_of = lambda x: [U for U in x if not {3, 5} <= set(U)]
def listed(change, use="masks", test=lambda r: reads(r, 1)): return lambda net: bool(r := start(net, "cover", (3, 5), sets={ALL(7): short_lists(use, change)})) and test(r)
def brought(net): return bool(r := start(net, "cover", (3, 5), name=dict(lists=short_lists("masks", bare_of)))) and reads(r, 1)
def rootless(net): return bool(r := start(net, "wide", (2, 3), name=dict(run=None))) and reads(r, 1)


def clear(r):
    agree(r, (1,))
    return bool(x := r.scores(0, (1, 3, 5), TEXT)) and [y[1] for y in x] == [n % 256 for n in r.o(1)["blocks"][0]["n"]]


def narrow(net):
    """A row with T = 2f: the points of the cheaters give kappa and the twins."""
    r = start(net, "pairs", (1, 3), S=(1, 3, 5, 7), row=(8, 4, 2, 4, "teams", "dealt"))
    return bool(r) and ints(at(p, {1: r.o(1)["kept"][5], 2: r.o(3)["kept"][5]})) == next(iter(r.o(5)["aux"].values()))["kappa"] + r.o(5)["twin"]


def call(r, V, c, shift, pick=None):
    """A call on the first attempt that lies in the window once c moves its score by shift(b, k, total), and lies outside, or meets pick, before."""
    agree(r, V)
    for b in range(len(r.sizes)):
        for k, x in enumerate(r.scores(b, V, TEXT) or ()):
            v = r.total(b, k, x)
            move = shift(b, k, v)
            if inside(r, v + move) and (pick(b, k, move) if pick else not inside(r, v)):
                return bool(r.call(b, k, {**x, c: (x[c] + move) % 256}))
    return False


def far(r, V, c): return call(r, V, c, lambda b, k, v: 80 - v, lambda b, k, move: abs((move + 128) % 256 - 128) > 45)
def false(form, C, V, lies={}, **more): return lambda net: bool(r := start(net, form, C, (12, 12), lies=lies, **more)) and far(r, V, C[-1])


def open_window(net):
    r = start(net, "ramp", (2, 3), window=(0, 256))
    if r:
        agree(r, (1,))
        return any(bool(r.call(0, k, x)) for k, x in enumerate(r.scores(0, (1, 2, 3), TEXT)) if not inside(r, r.total(0, k, x)))


def unapproved(form, C, V, edit=None, first=lambda r: None, **more):
    """A signature with fewer honest approvals than the row asks."""
    return lambda net: bool(r := start(net, form, C, (8, 8, 8), edit, **more)) and bool(r.sign(V, TEXT, first(r)))


def unequal(K, run): return any(K[i].runs[run]["keys"][G] != K[j].runs[run]["keys"][G] for i, j in combinations(K, 2) if not (K[i].corrupt or K[j].corrupt) and run in K[i].runs and run in K[j].runs
                                for G in K[i].runs[run]["keys"].keys() & K[j].runs[run]["keys"].keys())


def flipped(reflect):
    def play(net):
        K = born(net, "ones", (4, 5))
        edit = lambda stage, i, m: {G: H(x) for G, x in m.items()} if stage == "boxes" and i == 3 else setup.last[1][i] if stage == "macs" and reflect else m
        return unequal(K, setup(K, ALL(5), edit))
    return play


def twice(net):
    """An honest party joins one name twice, and a key that only cheaters share with it changes."""
    K = born(net, "ones", (2, 4))
    kid, G = K[1].store["kid"], (1, 2, 4)
    spare = K[1].offer(kid=kid, names=ALL(5))
    names = []
    run = setup(K, ALL(5), nonces=lambda h: names or names.extend([h[1], spare, h[3], h[4], h[5]]) or names)
    sent, macs, old = *setup.last, K[1].runs[run]["keys"][G]
    K[1].join(h=spare, nonces=names)
    boxes = {g: H(x) if g == G else x for m in sent.values() for (j, g), x in m.items() if j == 1}
    K[1].keys(h=spare, boxes=boxes)
    o = K[1].open[spare]
    K[1].keep(h=spare, macs={j: K[j].mac("echo", run, j, 1, K[1].held(o, j)) if K[j].corrupt else macs[j][1] for j in (2, 3, 4, 5)} if "keys" in o else {})
    return K[1].runs[run]["keys"][G] != old


def spare(net):
    """The honest 4 and 5 each join one name twice, first on a nonce at the place of a cheater. The MACs of these spare runs serve the runs that they keep, on two keys."""
    K, G, L = born(net, "cover", (6, 7)), (4, 5, 6, 7), ALL(7)
    kid, key, marks = K[1].store["kid"], {4: H("one"), 5: H("other")}, {}
    h, extra = ({i: K[i].offer(kid=kid, names=L) for i in who} for who in (L, (4, 5)))
    names, at_ = [h[i] for i in ALL(5)] + [extra[4], extra[5]], {6: extra[4], 7: extra[5]}
    run = H("run", kid, L, names)
    for c in at_:
        K[c].open[at_[c]] = dict(turn="join", L=L)
    sent = {i: K[i].join(h={**h, **extra, **at_}[i], nonces=names) or {} for i in L}
    boxes = lambda j, k: {g: x for m in sent.values() for (u, g), x in m.items() if u == j} | ({G: xor(k, H(K[6].pair(j), "send", run, G, 6, j))} if k else {})
    for j in extra:  # a refusal closes the spare run before the next join
        marks[j] = K[j].keys(h=extra[j], boxes=boxes(j, key[9 - j])) or {}
        K[j].keep(h=extra[j], macs={})
        sent[j] = K[j].join(h=h[j], nonces=names) or {}
    macs = {i: K[i].keys(h=h[i], boxes=boxes(i, key.get(i))) or {} for i in ALL(5)}
    for c in at_:
        K[c].keys(h=at_[c], boxes=boxes(c, None))
    mark = lambda c, i: K[c].mac("echo", run, c, i, K[c].held(dict(run=run, keys=K[c].open[at_[c]]["keys"] | ({G: key[i]} if i in key else {})), i))
    for i in ALL(5):
        K[i].keep(h=h[i], macs={j: (marks if {i, j} == {4, 5} else macs)[j].get(i) for j in ALL(5) if j != i} | {c: mark(c, i) for c in at_})
    return unequal(K, run)


def elsewhere(net):
    """The named run was kept for another set, after two runs on S of which one signer kept both."""
    K, S = born(net, "seven", (3, 5)), (1, 2, 3, 5, 7)
    setup(K, S), setup(K, S, lambda stage, i, m: {} if stage == "macs" and i != 1 else m)
    r = Run(K, S, [2], lambda stage, i, m: m if i in (1, 2) else None, run=setup(K, (1, 2, 5, 6, 7)), active=(1, 3, 5))
    return len(r.h) == 2 and K[1].group(r.o(1), (1, 2, 3)) != K[2].group(r.o(2), (1, 2, 3))


def tiny(net):
    K = born(net, "ones", (2, 3))
    return bool(r := start(net, "ones", (2, 3), K=K, name=dict(run=setup(K, (1, 2, 3))))) and reads(r, 1)


def split_name(field):
    def play(net):
        K = born(net, "seven", (3, 5))
        other = setup(K, ALL(7)) if field == "run" else (2, 3, 5)
        return bool(start(net, "seven", (3, 5), K=K, edit=lambda stage, i, m: {**m, field: other} if stage == "begin" and i == 1 else m))
    return play


def partial(form, C, A, V, given=()):
    """A release by a set of active signers that the row does not give. The last one works on a share that it has in none of the given sets."""
    def play(net):
        if r := start(net, form, C, (8, 8), name=dict(active=A)):
            r.pk = net.layer.public(sum(r.K[i].share(A) for i in A), None)
            agree(r, V)
            share = lambda W: ints(r.K[A[-1]].share(W) % net.layer.q)
            return r.o(1)["A"][0] == A and bool(r.sign(V, TEXT)) and all(share(A) != share(W) for W in given)
    return play


def search(toss): return next(n for n in range(2**16) if toss(n)[0] == 0)


def wished(net):
    """More coefficients leave the value at 0 free. The coordinator tries values until the toss begins with a zero byte, and all honest signers take this toss."""
    line = lambda n: coefficients(P, {0: n, **{j: y for j, y in r.got["toss"].items() if j not in net.C}})
    best = lru_cache(None)(lambda: line(search(lambda n: H("turn", r.o(3)["lst"], r.o(3)["dig"], r.o(3)["coin"], line(n)))))
    K = born(net, "cover", (3, 5))
    r = Run(K, ALL(7), [2], lambda stage, i, m: {**m, "line": best()} if stage == "ready" else m, run=setup(K, ALL(7)), active=(1, 3, 5))
    return r.pool() and all(r.o(i)["tr"][0] == 0 for i in good(r))


def ell(m, r, u, x):
    """The polynomial through the honest places that is 1 at u, read at the place x."""
    hs = tuple(r.S.index(j) + 1 for j in good(r))
    return lag(m, hs, x)[good(r).index(u)]


def fresh_run(net, form, C, edit, sizes=(12, 12), **change):
    K = born(net, form, C, **change)
    box = {}
    r = box["r"] = Run(K, ALL(len(K)), list(sizes), lambda stage, i, m: edit(box.get("r"), stage, i, m), run=setup(K, ALL(len(K))), active=ALL(len(K)))
    return r


def tossed(how):
    """The coordinator puts in openings of its own, with their digests or without, and tries them until the toss begins with a zero byte."""
    def edit(r, stage, i, m):
        if stage not in ("toss", "opened") or (stage, how) == ("toss", "open"):
            return m
        o, opened = r.o(4), lambda n: {j: H(j, n) for j in r.S}
        lists = lambda n: {j: {**x, "com": H("com", o["pid"], j, H(j, n))} for j, x in m["lists"].items()}
        if not hasattr(r, "n"):
            r.n = search(lambda n: H("turn", H("list", o["pid"], lists(n)) if how == "com" else o["lst"], o["dig"], o["coin"], opened(n)))
        return {**m, "lists": lists(r.n)} if stage == "toss" else {**m, "opened": opened(r.n)}
    return lambda net: (r := fresh_run(net, "dealt", (4, 5), edit, (2,))).pool() and all(r.o(i)["toss"][0] == 0 for i in good(r))


def twins(how):
    """The cheater 5 deals a twin that differs in bit 6 of each block, or sends a chi that is no bit, and moves its score by that amount.
    A parity of p - 2 or p - 3 reads as 1 or 0 in the small field, and modulo p it has the other parity.
    A single parity comes with all 48 bits of halves. It misses the twin in half of all tosses, so up to four pools are tried."""
    def play(net):
        flip = lambda x: [v ^ (n in (6, 14)) for n, v in enumerate(x)]
        lie = dict(none=dict(twins=flip), tests=dict(twins=flip, tests=1, halves=48), halves=dict(twins=flip, halves=80), chi=dict(chi=lambda x: [x[0] + 32] + x[1:]),
                   parity=dict(twins=flip, parity=lambda sums, x: [v if (y - v) % 2 == 0 else p - 3 + v for y, v in zip(sums, x)]))[how]
        edit = lambda stage, i, m: {**m, "links": {j: x for j, x in m["links"].items() if j != 5}} if stage == "link" and how == "none" else m
        K = born(net, "dealt", (4, 5))
        for _ in range(4 if how == "tests" else 1):
            if r := start(net, "dealt", (4, 5), (12, 12), edit, K=K, lies={5: lie}):
                x, o = r.K[5], r.o(5)
                if call(r, (1, 4, 5), 5, (lambda b, k, v: -32 * (1 - 2 * o["twin"][8 * b])) if how == "chi" else lambda b, k, v: 64 * (2 * x.rho(o, b, k)[6] - 1)):
                    return True
    return play


def long(rows):
    """A direction ten times too long, whose squares wrap modulo p. All row masks are sent, and rows may cut the list of sums."""
    def play(net):
        r = start(net, "dealt", (4, 5), (16, 16), lies={5: dict(direction=lambda st: dict(x=[10] * 6), **rows)})
        return bool(r) and call(r, (1, 4, 5), 5, lambda *a: 0, lambda b, k, move: abs(r.o(5)["blocks"][b]["n"][k]) > 12)
    return play


def long_kappa(rows):
    """kappa = 13/5 modulo p on the direction (1, 1, 1, 1, 1, 0), for a score of size 13, where true scores end at 12. Up to four pools are tried."""
    def play(net):
        K = born(net, "dealt", (4, 5))
        for _ in range(4):
            r = start(net, "dealt", (4, 5), (32, 32), K=K, lies={5: dict(kappa=lambda aux: dict(kappa=[13 * inv(p, 5) % p]), direction=lambda st: dict(x=[1, 1, 1, 1, 1, 0]), **rows)})
            raw = lambda b, k: r.o(5)["blocks"][b]["n"][k]
            n = lambda b, k: (raw(b, k) + p // 2) % p - p // 2
            if r and call(r, (1, 4, 5), 5, lambda b, k, v: n(b, k) - raw(b, k), lambda b, k, move: abs(n(b, k)) == 13 and not K[5].lie.update(n=n(b, k))):
                return True
    return play


def follow(r, b, move):
    """Both cheaters put their points of the block deal of 5 on the polynomial that the honest points define after the point of 1 moved."""
    t = r.o(5)["blocks"][b]
    t["points"] = [(t["points"][0] + move * ell(p, r, 1, 5)) % p]
    r.K[4].lie["points"] = lambda o, ds, out: [(out[0] + move * ell(p, r, 1, 4)) % p] if ds[0].i == 5 and ds[0].label[0][1] == "block" else out


def two_ways(net, ways=(1, -1)):
    """The part for 1 is bound so that the direction is -a with it and a without it. In one pool a call signs on a, with the part left out, and a later call on -a.
    Each call takes the sign that gives a score above zero."""
    def dealt(o, b, t):
        t["true"], lam = obj(t["listing"][0][0]), ell(p, r, 1, 0)
        t["values"] = [(t["values"][0] + lam * t["true"]) % p]
        t["listing"] = [[[2 * inv(p, lam) % p] * 6 + [0] * (len(t["true"]) - 6)]]
        ds = r.K[5].block_deals(o, 5, b)
        t["root"] = bound_deals(ds, [ds[0].parts(t["listing"][0])])[0]

    def way(sign):
        def pick(b, k, move):
            t, r.sign_ = r.o(5)["blocks"][b], sign
            if sign * t["n"][k] > 0:
                cut = obj(t["listing"][0][0]) * (sign < 0)
                r.K[5].lie.update(n=sign * t["n"][k], masks=lambda o, t: (t["values"][0] - ell(p, r, 1, 0) * cut) % p)
                return not follow(r, b, t["true"] - cut)
        return call(r, (1, 4, 5), 5, lambda b, k, v: (sign - 1) * r.o(5)["blocks"][b]["n"][k], pick)
    r = fresh_run(net, "dealt", (4, 5), lambda r, stage, i, m: {**m, "parts": {j: x for j, x in m["parts"].items() if j != 5}} if stage == "answer" and r.sign_ > 0 else m, (16,) * 4)
    r.K[5].lie = dict(dealt=dealt, direction=lambda st: dict(x=[1] * 6))
    return r.pool() and all(way(sign) for sign in ways)


def new_deal(net):
    """After the toss the cheater lists another deal, which turns its direction into the best one."""
    r = start(net, "dealt", (4, 5), (12, 12))

    def masks(o, t):
        k = r.k
        step_ = obj([(s - a) % p for s, a in zip(SMALL.signs(t["rot"][k], t["picks"][k]), t["tries"][k]["x"])] + [0] * (len(t["values"][0]) - 6))
        move, ds = step_ * inv(p, ell(p, r, 1, 0)) % p, r.K[5].block_deals(o, 5, r.b)
        t["listing"] = [[ints((obj(t["listing"][0][0]) - move) % p)]]
        t["root"] = bound_deals(ds, [ds[0].parts(t["listing"][0])])[0]
        follow(r, r.b, move)
        return (t["values"][0] + step_) % p
    best = 6 * next(iter(r.o(5)["aux"].values()))["kappa"][0]
    r.K[5].lie = dict(masks=masks, n=best)
    return call(r, (1, 4, 5), 5, lambda b, k, v: best - r.o(5)["blocks"][b]["n"][k], lambda b, k, move: move and not r.__dict__.update(b=b, k=k))


def power(x, e):
    out = FK.one
    while e:
        out, x, e = FK.mul(out, x) if e & 1 else out, FK.mul(x, x), e >> 1
    return out


def late_part(net):
    """A false score. After all coins the part for 1 moves a mask of the last level, so that the check value is zero."""
    def edit(r, stage, i, m):
        if stage != "answer" or i != 1:
            return m
        x, o, b, at_ = r.K[5], r.o(5), m["b"], [SMALL.later + SMALL.rows + 11 * n + 8 for n in range(3)]
        t = o["blocks"][b]
        v = t["values"][0]
        f = lambda y: x.point({**o, "kept": {5: obj(o["aux"][r.A]["kappa"] + o["twin"])}}, b, m["k"], 5, t["ct"], m["c"], m["scores"][5], m["proofs"][5], y)
        unit = lambda d: obj(d[at_.index(n)] if n in at_ else 0 for n in range(len(v)))
        move = unit(ints(FK.mul(-f(v) % p, power((f(v + unit([1, 0, 0])) - f(v)) % p, p**3 - 2)))) * inv(p, ell(p, r, 1, 0)) % p
        follow(r, b, move)
        got = m["parts"][5]
        return {**m, "parts": {**m["parts"], 5: {**got, "parts": [ints((obj(got["parts"][0]) - move) % p)]}}}
    r = fresh_run(net, "dealt", (4, 5), edit)
    return r.pool() and far(r, (1, 4, 5), 5)


def unmask(place, h, sent):
    """The masks of a folding that fit the sent values, as a function of a guessed claim. The mask of the last value stands at this place of X."""
    coins, weight = [FK.coins(1, h := H("level", h, two)) for two in sent[:-1]], FK.one
    for l, t in enumerate(reversed(coins)):
        weight = FK.mul(weight, t if place >> l & 1 else (FK.one - t) % p)
    back, half = power(weight, p**3 - 2), lambda v, t: (v[:, :v.shape[1] // 2] + FK.mul(t, v[:, v.shape[1] // 2:] - v[:, :v.shape[1] // 2])) % p

    def masks(X, Y, Z):
        x0 = X[:, place:place + 1] = FK.mul((FK.read(sent[-1]) - reduce(half, coins, X)) % p, back)
        out = []
        for t, two in zip(coins, sent):
            n = X.shape[1] // 2
            out.append(np.concatenate([FK.dot(X[:, :n], Y[:, :n]), FK.dot(2 * X[:, n:] - X[:, :n], 2 * Y[:, n:] - Y[:, :n])], axis=1) - FK.read(two))
            X, Y = half(X, t), half(Y, t)
        return (np.concatenate(out + [x0], axis=1) % p).ravel()
    return masks


def links(x, o, m, changed, kappa):
    """The check value of the changed link of 1 for this kappa and each guess of its twins. All masks follow from the guess and the message m."""
    h = H("rows", H("link", o["toss"], 1, m["parity"], m["halves"], m["root"]), m["rows"])
    R, h, T = signs(h, 8, 1), H("second", h, m["z"]), x.tests(o, 1, 12)
    masks, k = unmask(56, h, m["fold"]), obj([kappa])
    for b in product((0, 1), repeat=8):
        nu = (T @ b + m["parity"]) % 2
        w, halves, y = obj([*b, *ints(nu)]), obj(int(v) >> u & 1 for v in (T @ b + nu) // 2 for u in range(3)), obj(m["z"]) - R.astype(object) @ k
        fm = masks(*link_claim(np.concatenate([w, halves]), k, y % p, 0 * FK.one, T, m["parity"], h, R, obj(m["z"])))
        yield x.link_point(o, 1, changed, np.concatenate([k, w]), np.concatenate([(halves - obj(m["halves"])) % p, (y - obj(m["rows"])) % p, fm]))


def tells(r, values, seen):
    """True if the sum toward the corrupt keeper 3 fits one value only, the true kappa of 1. seen maps a guessed check value to this sum less the keys."""
    vw = r.got["answer"][3]["vw"]
    shown = ints((obj(r.sums[3][0]).reshape(3, 1) - sum(FK.coins(1, r.K[3].pair(j), "key", vw, 3, j) for j in r.S if j != 3)) % p)
    return [k for k in (1, 2) if any(ints(seen(vw, v)) == shown for v in values(k))] == r.o(1)["aux"][r.A]["kappa"]


def moved(sent, field, d): return {**sent, 1: {**sent[1], field: [(sent[1][field][0] + d) % p] + sent[1][field][1:]}}


def changed_link(d):
    """One masked value of the link of the honest 1 moves by d."""
    def play(net):
        box = {}
        r = start(net, "dealt", (3, 5), (12,), lambda stage, i, m: box.update(m) or {**m, "links": moved(m["links"], "halves", d)} if stage == "link" else m)
        if r:
            agree(r, (1,)), r.sign((1, 3, 5), TEXT)
            o = r.o(3)
            return tells(r, lambda k: links(r.K[3], o, box["links"][1], moved(box["links"], "halves", d)[1], k),
                         lambda vw, v: FK.mul(FK.mul(FK.read(o["blocks"][0]["values"][1]), FK.coins(1, vw, 0)), FK.mul(FK.coins(1, o["tr"], 1), v)))
    return play


def link_apart(d):
    """Only the idle helper 2 is shown the link of the honest 1 with one masked value moved by d. It is then handed the digest of the others."""
    def play(net):
        box = {}

        def edit(stage, i, m):
            box[stage, i] = m
            return m if i != 2 else {**m, "links": moved(m["links"], "halves", d)} if stage == "link" else {**m, "tr": r.o(3)["tr"]} if stage == "answer" else m
        r = start(net, "pairs", (3, 5), (12,), edit)
        agree(r, (1,)), r.sign((1, 3, 5), TEXT)
        x, o, other, again = r.K[3], r.o(3), moved(box["link", 3]["links"], "halves", d), {}
        for c in (3, 5):  # the points of the cheaters on the list that 2 took
            again[c] = r.K[c].pools["again"] = {**r.o(c), "turn": "link"}
            r.K[c].link(h="again", links=other, parts=box["link", c]["parts"])
        point = lambda v, pools: FK.read(at(p, {0: ints(v), **{x.x(o, c): ints(y["pool"]) for c, y in pools.items()}}, 2))
        true, blind = point(0 * FK.one, {c: r.o(c) for c in again}), x.at(o, x.block_deals(o, 3, 0)[1:], o["blocks"][0]["listing"][1:], None, 2)
        return tells(r, lambda k: links(x, o, box["link", 3]["links"][1], other[1], k),
                     lambda vw, v: lag(p, ALL(5), 0)[1] * FK.mul(FK.mul(FK.read(blind), FK.coins(1, vw, 0)), (point(FK.mul(FK.coins(1, again[3]["tr"], 1), v), again) - true) % p) % p)
    return play


def no_zero(net, out=True):
    """On a covering the sharing of zero of the honest keeper 1 is left out. Two keepers with blinds off their degree read the mask of its score."""
    off = dict(blind=lambda o, ds, x: [[[int(y[0] + n + 1)] for n, y in enumerate(x[0])], x[1]])
    r = start(net, "cover", (3, 5), (12,), lambda stage, i, m: {**m, "proofs": {**m["proofs"], 1: {a: v for a, v in m["proofs"][1].items() if a != "zero"}}} if stage == "answer" and out else m, lies={3: off, 5: off})
    agree(r, (1,)), r.sign((1, 3, 5), TEXT)
    got, o, hs = r.got["answer"], r.o(1), good(r)
    if len(got) < 7:
        return False
    t, vw, Lw = o["blocks"][0], got[3]["vw"], lag(P, ALL(7), 0)
    U1, U2 = ([U for U in o["lists"][use][1] if {3, 5} <= set(U)] for use in ("masks", "bits"))

    class Guess(Signer):
        """The point of j, from the keys of the cheaters and a guess of the hidden bits. Other hidden pieces count as zero."""
        def seeded(s, o, sets, m, n, label, kind="field", owner=0, whole=False):
            out = obj([0] * n)
            for U in (U for U in sets if s.i not in U):
                G = tuple(j for j in r.S if j not in U)
                c, w = next((c for c in (3, 5) if c in G), None), phi(P, U, s.i) if s.i else 1
                y = draw(P, n, r.K[c].group(r.o(c), G), G, label) if c else obj(s.bits if kind == "bit" else [0] * n)
                out = (out + w * (y if kind == "field" or not c else y % (STEP if kind == "mask" else 2))) % P
            return out
        def x(s, o, j=None): return j or s.i

    def delta(j, bits, provers):
        g = Guess(net, j, True)
        g.bits = bits
        return sum(FP.coins(1, vw, i)[0, 0] * g.point(o, 0, t["k"], i, t["ct"], t["c"], r.o(i)["blocks"][0]["score"], {a: v for a, v in r.got["prove"][i].items() if a not in ("listing", "zero")}, None)[0, 0] for i in provers) % P

    def zeros(j):
        """The part of the cheaters' own sharings of zero in the point of j."""
        sent = r.got["prove"]
        return sum(FP.coins(1, vw, c, "zero")[0, 0] * (int(r.K[c].at(r.o(c), r.K[c].cover_deals(r.o(c), c, 0, t["ct"], t["k"])[1:], sent[c]["listing"][1:], 0, j)[0]) - sent[c]["zero"]) for c in (3, 5))
    rows, rest = [[1] * len(U1)], [lambda bits: -delta(0, bits, (1,))]
    for c in (3, 5):
        x, d = r.K[c], r.K[c].cover_deals(r.o(c), c, 0, t["ct"], t["k"])[0]
        lam = {j: int(x.at(r.o(c), [d], r.got["prove"][c]["listing"], 0, j)[0]) for j in hs}
        shown = sum(got[j]["keys"][c][0][0] - FP.coins(1, x.pair(j), "key", vw, c, j)[0, 0] - sum((1 if j < y else -1) * FP.coins(1, r.K[y].pair(j), "pad", vw, c)[0, 0] for y in (3, 5)) for j in hs)
        shown -= sum(Lw[j - 1] * lam[j] * (delta(j, [0] * 8, (3, 5)) + zeros(j)) for j in hs)
        rows.append([sum(Lw[j - 1] * lam[j] * phi(P, U, j) for j in hs if j not in U) % P for U in U1])
        base_ = {j: delta(j, [0] * 8, (1,)) for j in (0, *hs)}
        slope = [(delta(0, [int(n == l) for n in range(8)], (1,)) - base_[0]) % P for l in range(8)]
        rest.append(lambda bits, shown=shown, lam=lam, base_=base_, slope=slope: shown - sum(Lw[j - 1] * lam[j] * (base_[j] + phi(P, U2[0], j) * sum(a * b for a, b in zip(slope, bits))) for j in hs))
    rest[0] = lambda bits: -base_[0] - sum(a * b for a, b in zip(slope, bits))
    assert len(U1) == len(U2) == 1
    fits = [bits for bits in product((0, 1), repeat=8) if all((rest[n](bits) - rows[n][0] * rest[0](bits)) % P == 0 for n in (1, 2))]
    G = tuple(j for j in r.S if j not in U2[0])
    return [list(x) for x in fits] == [ints(draw(P, 8, r.K[1].group(o, G), G, ("bit", o["pid"], 0, t["k"], 1)) % 2)]


def no_blind(how):
    """A false score in the form with no blind."""
    def play(net):
        box = {}

        def poly(o, point, x):
            box["point"] = point
            if how != "count" or "tr" not in o:
                return x
            pts = {0: [0] * 3, **{j: ints(point(j)[0]) for j in (1, 2, 3)}}
            return [[pts[j] for j in (1, 2, 3)], x[1]]

        def edit(stage, i, m):
            if stage != "answer" or how != "view" or i > 3:
                return m
            y = box["point"](i)[0]
            return {**m, "proofs": {**m["proofs"], 5: {**m["proofs"][5], "poly": [[ints(y * n * inv(p, i) % p) for n in (1, 2)], m["proofs"][5]["poly"][1]]}}}
        return bool(r := start(net, "dealt", (4, 5), (12, 12), edit, lies={5: dict(poly=poly)}, blind=False)) and far(r, (1, 4, 5), 5)
    return play


def told(net):
    """Each honest signer is told that another one approves."""
    other = lambda i: (i % 3 + 1, 4, 5)
    edit = lambda stage, i, m: {**{a: v for a, v in m.items() if a != "text"}, "V": other(i), "mu": box[0].mu} if stage == "reveal" and i < 4 else m
    box = [r := start(net, "ones", (4, 5), (8, 8), edit)]
    return bool(r.sign((1, 4, 5), TEXT))


def as_helper(net):
    edit = lambda stage, i, m: {**m, "role": False, "mu": box[0].mu} if stage == "reveal" and i == 1 else m
    box = [r := start(net, "ones", (4, 5), (8, 8), edit)]
    return bool(r.sign((1, 4, 5), TEXT))


def other_text(r):
    agree(r, (6,), (b"", b"other"))
    return {6: r.K[6].approve(kid=r.kid, to=(1, 3, 5), text=(b"", b"other"))}


LONG, JOINED = (bytes(256), b"message"), (b"", bytes(256) + b"message")
ROWS.add(BASE := (7, 5, 2, 3, "ramp", "seeds"))


def wrapped(j):
    """An approval on a context of 256 bytes serves the empty context and a longer message, which nobody approved."""
    def play(net):
        r = start(net, "seven", (3, 5), (8, 8, 8), lambda stage, i, m: {**m, "text": LONG} if stage == "reveal" and i == j else m)
        agree(r, (j,), LONG)
        return bool(r.sign((3, 5, j), JOINED, {} if j in r.S else {j: r.K[j].approve(kid=r.kid, to=(1, 3, 5), text=LONG) or {}}))
    return play


def base_key(net):
    """These steps under a key of the base, a ramp among seven holders, where all five signers must approve. Two cheaters outside S stand in V."""
    if r := start(net, "ramp", (6, 7), (8, 8, 8), S=ALL(5), T0=5, version="base", row=BASE):
        agree(r, (1, 2, 3))
        return bool(r.sign((1, 2, 3, 6, 7), TEXT))


def as_base(net):
    """The row asks for the approval of all seven holders. Under the steps of the base the five signers approve."""
    r = start(net, "seven", (3, 5), (8, 8, 8), T0=7, name=dict(rules="base"))
    agree(r, r.S)
    return bool(r.sign(r.S, TEXT))


def mirrored(r):
    """The host of the keeper 1 approves once, with the word outside. Its keys for the holders 4 and 6 are handed in as their keys for 1, which helps in the pool."""
    r.K[1].approved.add((r.kid, "outside", TEXT))
    return {j: {1: key} for j, key in r.K[1].approve(kid=r.kid, to=(4, 6), text=TEXT).items()}


def called(net):
    """An idle approver is called as a helper."""
    r = start(net, "ramp", (2, 3), (8,), lambda stage, i, m: None if stage == "reveal" and i == 4 else {**m, "helper": dict(V=r.V, mu=r.mu, cms=r.cms, digest=r.digest)} if stage == "answer" and i == 4 else m)
    return bool(r.sign((2, 3, 4), TEXT))


def proved_helper(d):
    """The active helper 1 has proved. It is called as an idle helper on its proof with one masked value moved by d."""
    def play(net):
        box = {}
        edit = lambda stage, i, m: m if stage != "answer" else box.update(m) or {**m, "proofs": moved(m["proofs"], "late", d), **({"helper": dict(V=r.V, mu=r.mu, cms=r.cms, digest=r.digest)} if i == 1 else {})}
        r = start(net, "dealt", (3, 5), (12,), edit)
        agree(r, (2,)), r.sign((2, 3, 5), TEXT)
        if len(r.got["answer"]) < 5:
            return False
        x, o, m, k, c, score = r.K[3], r.o(3), box["proofs"][1], box["k"], box["c"], box["scores"][1]
        t, pub = o["blocks"][0], dict(rot=SMALL.twist(o["toss"], 0, k, 1), ct=c, o=score, chi=m["chi"])
        h = H("rows", H("first", o["pid"], 0, 1, t["ct"], k, c, score, m["leaf"][1], m["late"], m["chi"]), m["rows"])
        R, h = signs(h, 8, 12), H("second", h, m["z"])
        masks = unmask(24, h, m["fold"])

        def values(kappa):
            """The check value of the changed proof for each guess of the direction. Score, mask, twins and all masks follow from the guess and the proof."""
            for a in product((-1, 0, 1), repeat=6):
                aux, st = dict(kappa=[kappa]), dict(x=list(a))
                n = SMALL.score(aux, st, pub["rot"], c, None)
                rho = (n + 128 - score) % 256
                e, kept = obj(st["x"] + SMALL.entries(p, aux, st, 0, 0, n, (score + rho - n - 128) >> 8, None)), obj([kappa] + [rho >> l & 1 ^ u for l, u in enumerate(m["chi"])])
                w = np.concatenate([e, obj(m["z"]) - R.astype(object) @ e[:12]]) % p
                fm = masks(*SMALL.claim(FK, w, kept[:1], kept[1:], 0 * FK.one, pub, h, R, m["z"]))
                yield x.point({**o, "kept": {1: kept}}, 0, k, 1, t["ct"], c, score, moved(box["proofs"], "late", d)[1], np.concatenate([(w - obj(m["leaf"][1] + m["late"] + m["rows"])) % p, fm]))
        return tells(r, values, lambda vw, v: FK.mul(FK.read(t["values"][1]), FK.mul(FK.coins(1, vw, 1), v)))
    return play


def own_toss(net):
    """The only honest active signer takes a toss that the coordinator chose, and the idle helpers are handed its digest."""
    def edit(r, stage, i, m):
        if stage == "ready" and i < 4:
            return {**m, "line": coefficients(P, {0: 7, 1: r.got["toss"][1], 2: 0})}
        return {**m, "tr": r.o(1)["tr"]} if stage == "answer" and i > 3 else m
    K = born(net, "ramp", (2, 3))
    r = Run(K, ALL(5), [16], lambda *a: edit(r, *a) if a[0] != "begin" else a[2])
    return r.pool() and not agree(r, (1,)) and bool(r.sign((1, 2, 3), TEXT))


def toss_apart(d):
    """On a covering one idle helper is shown another line through its point of the toss. It is then handed the digest of the others."""
    def play(net):
        box, (hidden,) = {}, [U for U in cover(ALL(7), 2)["masks"][1] if {3, 5} <= set(U)]
        j = min(set(ALL(7)) - {1, 3, 5, *hidden})

        def edit(stage, i, m):
            if stage == "ready" and i == j:
                m = box["ready"] = {**m, "line": [(a + d * b) % P for a, b in zip(m["line"], (-j, 1, 0, 0))]}
            if stage == "answer":
                box["answer"] = m
            return {**m, "tr": r.o(3)["tr"]} if stage == "answer" and i == j else m
        r = start(net, "cover", (3, 5), (24,), edit)
        agree(r, (1,)), r.sign((1, 3, 5), TEXT)
        if len(r.got["answer"]) < 7:
            return False
        x, o, m, vw = r.K[3], r.o(3), box["answer"], r.got["answer"][3]["vw"]
        ct, other = o["blocks"][0]["ct"], H("turn", o["lst"], o["dig"], o["coin"], box["ready"]["line"])
        shown = (r.sums[3][0][0] - sum(FP.coins(1, x.pair(y), "key", vw, 3, y)[0, 0] for y in r.S if y != 3)) % P
        blind = int(x.at(o, x.cover_deals(o, 3, 0, ct, m["k"])[:1], r.got["prove"][3]["listing"], 0, j)[0])

        class Guess(Signer):
            """The point of j. Only the masks on kappa stay in the gap between the two rotations."""
            def sums(s, *a): return obj([0] * 8)

            def masks(s, o, i, n, label, kind="mask", whole=False):
                if label[0] != "kappa":
                    return obj([0] * n)
                groups = {U: tuple(y for y in r.S if y not in U) for U in o["lists"]["masks"][i]}
                part = {U: int(draw(P, 1, r.K[c].group(r.o(c), G), G, label)[0] % STEP) for U, G in groups.items() for c in (3, 5) if c in G}
                part |= {hidden: o["lists4"][1]["kappa"][r.A][0] - s.kappa - sum(part.values())} if i == 1 else {}
                return obj([sum(phi(P, U, j) * y for U, y in part.items() if j not in U) % P])

        def seen(kappa):
            g = Guess(net, j, True)
            g.kappa = kappa
            at_ = lambda tr, i: g.point({**o, "tr": tr}, 0, m["k"], i, ct, m["c"], m["scores"][i], m["proofs"][i], None)[0, 0]
            return lag(P, ALL(7), 0)[j - 1] * blind * sum(FP.coins(1, vw, i)[0, 0] * (at_(other, i) - at_(o["tr"], i)) for i in r.A) % P
        return [k for k in (1, 2) if seen(k) == shown] == r.o(1)["aux"][r.A]["kappa"]
    return play


def never(net):
    """Both members of the first team have one set too long. Under each set of active signers a call is answered by all, and nothing is signed."""
    c = cover(ALL(7), 2)
    more = {i: [tuple(sorted({*x[0], min(set(ALL(7)) - {i, *x[0]})}))] + x[1:] for i, x in c["masks"].items() if i < 3}
    if K := born(net, "cover", (), sets={ALL(7): {**c, "masks": c["masks"] | more}}):
        run = setup(K, ALL(7))
        for A in product(*FORMS["cover"][1]):
            r = start(net, "cover", (), (12, 12), K=K, name=dict(run=run, active=A))
            if agree(r, A) or r.sign(A, TEXT) or len(r.got.get("answer", ())) < 7:
                return False
        return True


def named(net):
    """An idle signer is called as a helper, with approvers that hold it."""
    r = start(net, "ramp", (2, 3), (24,), lambda stage, i, m: {**m, "helper": {**m["helper"], "V": (2, 3, 4)}} if stage == "answer" and i == 4 else m)
    return agree(r, (1,)) or r.sign((1, 2, 3), TEXT)


def again(net):
    """The approval keys that 6 sent once, from outside S, open a block in two pools on their message."""
    K = born(net, "seven", (3, 5))
    K[6].approved.add((K[6].store["kid"], "outside", TEXT))
    keys = {6: K[6].approve(kid=K[6].store["kid"], to=(1, 3, 5), text=TEXT)}
    K[6].approved.clear()
    return all(start(net, "seven", (3, 5), (8, 8, 8), K=K).sign((3, 5, 6), TEXT, keys) for _ in range(2))


def answer(change=lambda r, i, m: m, sizes=(24,), C=(4, 5), **more):
    """One call in each block on true scores and dealt masks, where change(r, i, m) edits what a signer gets in step 9. Gives True if the last one signs, and counts signatures and answers."""
    def play(net):
        r = start(net, "dealt", C, sizes, lambda stage, i, m: change(r, i, m) if stage == "answer" else m, **more)
        r.kept, net.calls = {}, []
        agree(r, (1, 2, 3))
        for b in range(len(sizes)):
            sig = next(r.call(b, k, x) for k, x in enumerate(r.scores(b, (1, 2, 3), TEXT)) if inside(r, r.total(b, k, x)))
            net.calls.append((bool(sig), len(r.got["answer"])))
        return sig
    return play


def other_part(r, i, m):
    got = m["parts"].get(1)
    return {**m, "parts": {**m["parts"], 1: {**got, "parts": [[(got["parts"][0][0] + 1) % p] + got["parts"][0][1:]] + got["parts"][1:]}}} if got else m


def zero_blind(net):
    """On dealt masks the keeper 3 binds a part that brings its blind in K to zero, and 5 sends a false score. Gives the signature, the count of answers, and whether the sums toward 3 and toward 1 are their keys in K."""
    K, step_ = born(net, "dealt", (3, 5)), lambda ds: -ds[1].make(lambda G: K[3].group(r.o(3), G))[1] * inv(p, ell(p, r, 4, 0)) % p
    mine = lambda o, ds, out, c: [out[0], (out[1] + step_(ds) * ell(p, r, 4, c)) % p, out[2]]
    K[3].lie = dict(block=lambda o, ds, x: [x[0], [ints((obj(x[1][0]) - step_(ds)) % p)], x[2]], dealt=lambda o, b, t: t.update(points=mine(o, K[3].block_deals(o, 3, b), t["points"], 3)))
    K[5].lie = dict(points=lambda o, ds, out: mine(o, ds, out, 5) if ds[0].i == 3 and ds[0].label[0][1] == "block" else out)
    r = Run(K, ALL(5), [12, 12], run=setup(K, ALL(5)), active=ALL(5))
    sig = r.pool() and far(r, (1, 3, 5), 5)
    return [sig, len(r.got["answer"])] + [r.sums[i][0] == ints(sum(FK.coins(1, K[i].pair(j), "key", r.got["answer"][1]["vw"], i, j) for j in r.S if j != i) % p) for i in (3, 1)]


def shifted(n):
    """A new part under a new root in the pool's deal of the honest 1, and two cheaters who follow, add 1 to its twin n. Gives the twin, the signature, and whether the keeper 3 foretells its sum."""
    def play(net):
        def edit(r, stage, i, m):
            if stage == "toss":
                ds, move = r.K[3].pool_deal(r.o(3), 1), one * inv(p, ell(p, r, 2, 0)) % p
                root, parts = bound_deals(ds, [ds[0].parts([ints((obj(r.got["roots"][1]["listing"][0][0]) - move) % p)])])
                for c in net.C:
                    r.K[c].lie["points"] = lambda o, ds, out, c=c: [(out[0] + move * ell(p, r, 2, c)) % p] if ds[0].i == 1 and ds[0].label[0][1] == "pool" else out
                return {**m, "lists": {**m["lists"], 1: {**m["lists"][1], "root": root}}, "parts": {**m["parts"], **({1: parts[i]} if i in parts else {})}}
            box[stage] = m
            return m
        box, one = {}, obj(int(j == 1 + n) for j in range(21))
        r = fresh_run(net, "dealt", (3, 5), edit, (24,))
        if not r.pool():
            return None
        agree(r, (1,))
        sig, x, o, m, vw = r.sign((1, 3, 5), TEXT), r.K[3], r.o(3), box["answer"], r.got["answer"][3]["vw"]
        link, zero = box["link"]["links"][1], lambda d: obj([0] * d[0].count)
        first = lambda y: x.link_point(o, 1, link, y, zero(x.link_deal(o, 1, len(link["halves"]))))
        last = lambda y: x.point({**o, "kept": {1: y}}, 0, m["k"], 1, o["blocks"][0]["ct"], m["c"], m["scores"][1], m["proofs"][1], zero(x.block_deals(o, 1, 0)))
        delta = FK.mul(FK.mul(FK.coins(1, vw, 0), FK.coins(1, o["tr"], 1)), first(one) - first(0 * one)) + FK.mul(FK.coins(1, vw, 1), last(one) - last(0 * one))
        shown = FK.read(r.sums[3][0]) - sum(FK.coins(1, x.pair(j), "key", vw, 3, j) for j in r.S if j != 3)
        return r.o(1)["twin"][n], bool(sig), ints(shown % p) == ints(FK.mul(FK.read(o["blocks"][0]["values"][1]), delta % p))
    return play


pairs_out = lambda x: [U for a, b in combinations(range(2, 8), 2) for U in ((a, b, 8), (a, b, 9))]  # each group twice, under two names
owner = lambda x: bare_of(x) + [(1, 3, 5, j) for j in (2, 4, 6, 7)] + [U for U in combinations(range(2, 8), 4) if not {3, 5} <= set(U) and U not in x]
carry = lambda net: bool(r := start(net, "cover", (3, 5), (12, 12), lambda stage, i, m: {**m, "room": P} if stage == "answer" else m, lies={5: dict(carry=1)})) and far(r, (1, 3, 5), 5)
TABLE = (
    ("table", "A, the row stands in the table: cheaters read kappa at T = 2f, or a release passes no window", [narrow, open_window]),
    ("approvers above f", "A, more than f approvers: a message that nobody approved is signed", [unapproved("ramp", (2, 3), (2, 3), T0=2), unapproved("dealt", (4, 5), (4, 5), T0=2)]),
    ("approvers at most N", "A, at most N approvers: a key that never signs", [stuck]),
    ("count of teams", "A, the count of teams: cheaters hold all pieces", [known("seven", (1, 4), teams=((1, 2, 3), (4, 5, 6, 7)))]),
    ("no empty team", "A, no empty team: the same", [known("seven", (1, 4), teams=((1, 2, 3), (4, 5, 6, 7), ()))]),
    ("disjoint", "A, disjoint teams: the same", [known("seven", (1, 5), teams=((1, 2), (1, 3, 4), (5, 6, 7))), known("stock", (1, 5), teams=((1, 2), (1, 3, 4), (5, 6)))]),
    ("members are holders", "A, members of teams are holders: the same", [known("seven", (1, 4), teams=((1, 2, 3), (4, 5, 6, 7), (9,))), known("stock", (1, 4), teams=((1, 2, 3), (4, 5, 6), (7,)))]),
    ("disjoint, all holders", "A, disjoint and covering on pairs and a triangle: the same", [known("triangle", (1, 3), teams=((1, 2), (1, 3, 4)))]),
    ("members are holders, all holders", "A, holders and covering there: the same", [known("triangle", (1, 3), teams=((1, 2), (3, 8, 9)))]),
    ("pairs and triangle", "A, the sizes of pairs and triangle: the same", [known("triangle", (1, 4), teams=((1, 2, 3), (4, 5)))]),
    ("the least holder carries", "A, the least holder carries a piece, under two builds: the hidden piece stays out of the key", [known("stock", (1, 5)), known("triangle", (1, 5))]),
    ("covers", "A, a list covers: cheaters read kappa", [listed(bare_of)]),
    ("no set twice", "A, no set twice: honest scores travel in the clear", [listed(lambda x: x + x, "bits", clear)]),
    ("inside", "A, sets inside S: the same", [listed(pairs_out, "bits", clear)]),
    ("without owner", "A, sets without their owner: cheaters read kappa", [listed(owner)]),
    ("size of sets", "A, the size of sets: a key that never signs", [never]),
    ("row from the store", "A, the row from the store: a message that nobody approved is signed", [unapproved("ramp", (2, 3), (2, 3), name=dict(row=dict(T0=2)))]),
    ("no step of another protocol", "A, no step of another protocol: a signature with fewer approvals than the row asks", [as_base]),
    ("echo of the set up", "B, the echo of the set-up: unequal keys are kept", [flipped(False)]),
    ("names in a MAC", "B, both ends in a MAC: unequal keys are kept", [flipped(True)]),
    ("own place", "B, the own place: the same", [spare]),
    ("own place, never replaced", "B, the own place and a name that is kept once: a key under a kept name changes", [twice]),
    ("list holds S, this run only", "B, the list of the run holds S, and keys of this run only: two signers read unequal keys", [elsewhere]),
    ("protocol", "B, a key under this protocol: two honest signers serve that have not approved", [base_key]),
    ("source from the row", "B, the source of group keys from the row: cheaters read kappa", [rootless]),
    ("lists from the row", "B, lists from the row: the same", [brought]),
    ("one in each team", "B, one active signer in each team: a release on one hidden piece of two", [partial("eight", (3, 5), (1, 3, 5), (1, 3, 5))]),
    ("workers from the rule", "B, worker sets from the rule: a release on a share that no key check read", [partial("triangle", (3,), (3, 4, 5), (3, 4, 5), list(product((1, 2), (3, 4), (5,))))]),
    ("count of coefficients", "C, d + 1 coefficients: the coordinator picks the toss by a search", [wished]),
    ("part under its root", "C, a part under its root: a false score passes", [late_part]),
    ("own entry in the toss", "C, the own entry in the toss: the coordinator picks the toss by a search", [tossed("com")]),
    ("each opening", "C, each opening meets its digest: the same", [tossed("open")]),
    ("one link each", "C, one link for each prover: a false score passes", [twins("none")]),
    ("own link", "C, the own link stands: a keeper tells kappa", [changed_link(1)]),
    ("count of tests", "C, the count of parities: a false score passes", [twins("tests")]),
    ("parities are bits", "C, parities are bits: the same", [twins("parity")]),
    ("count of halves", "C, the count of bits of a half: the same", [twins("halves")]),
    ("count of approvers", "D, the count of approvers: a message that nobody approved is signed", [unapproved("ramp", (2, 3), (2, 3))]),
    ("distinct approvers", "D, distinct approvers: the same", [unapproved("ramp", (2, 3), (2, 3, 3))]),
    ("role from the approvers", "D, the role from V: the same", [as_helper]),
    ("approvers in the content", "D, V in the content: the same", [told]),
    ("covers for approvers outside", "D, a cover for each approver outside S: the same", [unapproved("seven", (3, 5), (3, 5, 6))]),
    ("approvers are holders, covers for approvers outside", "D, approvers are holders and these covers, with no holder outside S: the same", [unapproved("ramp", (2, 3), (2, 3, 9))]),
    ("message in the approval key", "D, the message in an approval key: the same", [unapproved("seven", (3, 5), (3, 5, 6), first=other_text)]),
    ("short context", "D, the length of a context, inside and outside S: the same", [wrapped(1), wrapped(6)]),
    ("ends in the approval key", "D, both ends in an approval key: one honest approval serves for two", [unapproved("seven", (3, 5), (3, 4, 5, 6), first=mirrored, T0=4)]),
    ("a helper is idle and unbound", "D, a helper is idle and has not bound: a keeper tells kappa", [proved_helper(1)]),
    ("content on the own toss", "D, a helper forms the content on its own digest, on dealt masks and on a covering: the same", [link_apart(1), toss_apart(1)]),
    ("lengths from the row", "C, D, lengths from the row: a false score passes", [carry]),
    ("own deals in the view, one zero for each keeper", "D, the own deals stand, one for each keeper: the mask of an honest score shows", [no_zero]),
    ("deals under the root of the block", "D, deals under the root of the block: a direction is picked after the toss", [new_deal]),
    ("parts are due", "C, a part exactly for the members of U: the same", [two_ways]),
    ("chi are bits", "D, each chi is a bit: a false score passes", [twins("chi")]),
    ("count of rows", "D, the count of rows: a long direction passes", [long(dict(rows=0))]),
    ("bound of rows", "D, the bound of rows: the same", [long({})]),
    ("count in a polynomial", "D, the count in a polynomial: a false score passes", [no_blind("count")]),
    ("polynomials in the view", "D, polynomials in the view: the same", [no_blind("view")]),
    ("fresh bytes at a failed point", "D, fresh bytes at a failed point: the same", [no_blind("")]))
IDLE = (
    ("all holders", "the test that teams cover all holders", [known("seven", (1, 3), teams=((1, 2), (3, 4), (5, 6)))]),
    *((rule, "the rule %s alone, on pairs and a triangle" % rule, [known("triangle", (1, 3), teams=x) for x in (((1, 2), (1, 3, 4)), ((1, 2), (3, 8, 9)))])
      for rule in ("members are holders", "disjoint", "all holders")),
    ("list of a run", "the list of a set-up", [tiny]), ("never replaced", "a name that is kept once, alone", [twice]),
    ("list holds S", "the list that holds S alone", [elsewhere]), ("this run only", "keys of this run only, alone", [elsewhere]),
    ("run in the name", "the run in the name of a pool", [split_name("run")]), ("active signers in the name", "the active signers in this name", [split_name("active")]),
    ("form from the row", "the form from the row", [false("dealt", (4, 5), (1, 4, 5), name=dict(form=False))]),
    ("bound of rows on kappa", "the bound of rows on kappa", [long_kappa({})]), ("count of rows on kappa", "the count of rows on kappa", [long_kappa(dict(sums=lambda z: []))]),
    ("approvers are holders", "the test that approvers are holders, alone, on the keys of this toy (wider_check_forgeries.py has one on other keys)", [unapproved("ramp", (2, 3), (2, 3, 9)), unapproved("seven", (3, 5), (3, 5, 9))]),
    ("covers for approvers outside", "covers for approvers outside S alone, with no holder outside S", [unapproved("ramp", (2, 3), (2, 3, 9))]),
    ("content on the own toss", "the content on the own toss, on seeds with no covering", [own_toss]),
    ("own deals in the view", "the own deals in the view alone", [no_zero]), ("one zero for each keeper", "one sharing of zero for each keeper alone", [no_zero]),
    ("helpers lie outside V", "the test that a helper lies outside V", [called, named]),
    *((rule, "the rule %s (no play is written)" % rule, []) for rule in ("size of a listed set", "most sets", "size of groups", "no empty block", "active in S", "form of a part", "form of entries",
                                                                       "receivers are other holders", "digest in the toss")))
HONEST = [honest(form, V, **more) for form, V, more in (("ramp", (1, 2, 5), {}), ("wide", (1, 2, 5), {}), ("triangle", (2, 4, 5), {}), ("stock", (1, 4, 6), {}), ("ones", (1, 2, 3), {}), ("seven", (2, 4, 6), {}),
          ("eight", (2, 4, 8), {}), ("cover", (2, 5, 7), {}), ("dealt", (1, 2, 3), {}), ("three", (1, 2, 3, 7), {}), ("pairs", (2, 4, 8), {}), ("dealt", (1, 2, 3), dict(blind=False)), ("three", (1, 2, 3, 7), dict(blind=False)))]
LIES = [false(form, C, V) for form, C, V in (("ramp", (2, 3), (1, 2, 3)), ("cover", (3, 5), (1, 3, 5)), ("dealt", (4, 5), (1, 4, 5)), ("three", (5, 6, 7), (1, 5, 6, 7)))]


def check(text, ok):
    print("ok  " if ok else "FAILED", text, flush=True)
    check.bad += not ok


if __name__ == "__main__":
    check.bad = 0
    controls(check, TABLE, IDLE, HONEST, World)
    check("a false score under all rules: %d of 4 pass" % (n := sum(bool(x(World(i))) for i, x in enumerate(LIES))), n == 0)
    still = ((changed_link, "own link"), (proved_helper, "a helper is idle and unbound"), (link_apart, "content on the own toss"), (toss_apart, "content on the own toss"))
    check("with no value moved and the rule dropped, a keeper tells kappa in %d of 4" % (n := sum(bool(x(0)(World(0, (rule,)))) for x, rule in still)), n == 0)
    both = ((long_kappa({}), "bound of rows on kappa"), (long_kappa(dict(sums=lambda z: [])), "count of rows on kappa"))
    check("with the bound of rows in step 9 dropped too, the long kappa passes in %d of 2" % (n := sum(bool(x(World(0, (rule, "bound of rows")))) for x, rule in both)), n == 2)
    check("with the bound of rows in step 9 dropped alone, it passes in %d of 2" % (n := sum(bool(x(World(0, ("bound of rows",)))) for x, _ in both)), n == 0)
    check("at N approvers the key of the row on their count signs", honest("ramp", ALL(5), T0=5)(World(0)))

    def moves(text, play, *tests):
        out = play(net := World(0))
        check("Table 1, %s: no signature, refused at %s" % (text, ", ".join(sorted(ends(net))).replace("base", "a test of the base") or "no test"), not out and ends(net) == set(tests))
        return net
    moves("an idle signer is called as a helper with approvers that hold it", named, "helpers lie outside V")
    check("Table 1, approval keys from outside come again: two pools sign their message", again(World(0)))
    moves("a part of an honest deal changes", answer(other_part), "part under its root")
    moves("part and root of an honest deal change", shifted(0), "own entry in the toss")
    got = [shifted(n)(World(n, ("own entry in the toss",))) for n in range(8)]
    check("without this test a twin moves by 1, from 0 in %d runs and from 1 in %d: %d sign, and a keeper foretells its sum from the messages in %d" % (
        8 - (ones := sum(x[0] for x in got)), ones, sum(x[1] for x in got), sum(x[2] for x in got)), 0 < ones < 8 and all(x[1:] == (False, True) for x in got))
    net = moves("a chi of an honest prover changes", answer(lambda r, i, m: {**m, "proofs": {**m["proofs"], 1: {**m["proofs"][1], "chi": [m["proofs"][1]["chi"][0] ^ 1] + m["proofs"][1]["chi"][1:]}}}), "base")
    check("control: the refusal is that of the prover, in step 9", net.refused == [(1, "answer", "base")])
    check("Table 1, a false part under its root, with f cheaters: the direction that it defines signs", two_ways(World(0), (-1,)))
    net = moves("the same from one cheater", answer(C=(5,), lies={5: dict(block=lambda o, ds, x: [[[(x[0][0][0] + 1) % p] + x[0][0][1:]]])}))
    check("control: all five answered there, and with the true part the call signs", net.calls == [(False, 5)] and answer(C=(5,))(World(0)))
    check("Table 1, blinds off their degree on a covering: all answer, and the mask of an honest score does not show", not no_zero(net := World(0), False) and not ends(net))
    check("Table 1, a blind of zero on dealt masks, beside a false score: all answer, the key of this keeper opens, that of an honest keeper does not, and nothing signs", zero_blind(World(0)) == [False, 5, True, False])
    net = moves("one twin of the second block differs, under a link of the right form", answer(sizes=(24, 24), lies={5: dict(twins=lambda x: [v ^ (n == 14) for n, v in enumerate(x)])}))
    check("control: all five answered a call on true scores in each block, and the first block did not sign either", net.calls == [(False, 5)] * 2)
    moves("an opening of the toss is withheld", lambda net: start(net, "dealt", (4, 5), edit=lambda stage, i, m: {**m, "opened": {j: x for j, x in m["opened"].items() if j != 5}} if stage == "opened" else m), "each opening")
    net = moves("the parts of another block come again", answer(lambda r, i, m: {**m, "parts": r.kept.setdefault(i, m["parts"])}, (24, 24)), "part under its root")
    check("control: the block that these parts belong to signed", net.calls[0] == (True, 5))
    full, signed = Full(), []
    for seed, (a, blind) in enumerate(((1, True), (2, True), (1, False), (2, False)) * 2):
        net = World(seed, (), full, full.window)
        r = start(net, "dealt", (), (8,) * 5, a=a, blind=blind)
        agree(r, (1, 2, 3))
        sig = r.sign((1, 2, 3), TEXT)
        signed.append(bool(sig) and full.verify(r.K[1].store["pk"], *TEXT, sig) and not full.verify(r.K[1].store["pk"], b"", b"other", sig))
    check("at true sizes, with three approvers and two helpers, the stock verifier accepts %d of %d" % (sum(signed), len(signed)), all(signed))
    raise SystemExit(check.bad > 0)
