"""Keys for Pingo with helpers, as messages between parties, with the tests of Table A of proofs/glaze-helpers-whole.md.

Run: python3 helped_keys_inputs.py   (about five minutes)

Each play is a move of a lying coordinator beside at most f cheaters, a fault of a disk or a false value in a trusted row.
It must fail under all rules and work with the rule of its row dropped. A table stands for ML-KEM, a keyed hash for signatures and rounded normals for Sample.
Keys have their true sizes, or one residue with no key check where a play reads only messages and stores or feeds the small attempt of _pingo_small.py.
The plays that end in a release or a signature, and the last parts, sign at true sizes for a stock verifier, on an ideal coin, the engine for powers and floats for exact reals.
The last lines play moves that lie outside the model.
"""
from multiprocessing import Pool as Workers

from _helped_full import *
from _helped_toy_rows import KEYS
from wider_check_inputs import ALL, TEXT, World, agree, check

REAL, TINY = Real(), Tiny()


class Here(World):
    def __init__(n, *a):
        super().__init__(*a)
        n.powers, n.keys = Own(2 * n.layer.wide - 2), TINY


def born(net, name, C=(), real=False, version="online", edit=None, until=None, level=None, each=lambda i, d: d, K=None, form=None, kind=None, **change):
    """A description, and one key generation. Gives the holders, the coordinator and the name of the key."""
    row, teams, x = KEYS[name]
    net.C, net.keys, net.rows = set(C), REAL if real or isinstance(net.layer, Seeded) else TINY, [(r[:5], y) for r, _, y in KEYS.values()]
    if not K:
        N = change.get("row", row)[0]
        K = {i: (kind or (Online if version == "online" else Early))(net, i, i in C) for i in ALL(N)}
        row = (*row[:5], form or (row[5] if version == "online" else "ahead"))
        d = dict(version=(version, () if version == "online" else ("plain", "coin")), row=row, teams=teams, numbers=x, ek=[K[i].ek for i in K], vk=[K[i].vk for i in K])
        d = d | (dict(T0=row[2] + 1) if version == "online" else {}) | (dict(a=row[2] - 1) if row[5] == "dealt" else {}) | change
        if not all([K[i].describe(desc=each(i, d), **({} if level is None else dict(level=level))) for i in K]):
            return None, None, None
    b = Birth(K, edit)
    return K, b, b.go(until)


def on(stage, change, who=None): return lambda b, at_, i, m: change(b, i, m) if at_ == stage and (who is None or i in who) else m
def both(*edits): return lambda b, at_, i, m: [m := e(b, at_, i, m) for e in edits][-1]
def good(K): return next(x for x in K.values() if not x.corrupt)
def has(K, key): return bool((good(K).K.image(good(K).key_["A"], key) == good(K).key_["t"]).all())
def seeds_of(K, more={}): return {G: v for x in K.values() if x.corrupt for G, v in x.key_["seeds"].items()} | more


def opens(K, seeds):
    """True if these seeds give the key."""
    x = good(K)
    o, key = dict(x.key_, seeds=seeds), 0
    for m, G in enumerate(holders(x.desc)):
        if G and all(y in seeds for y in x.listed_ if set(G) <= set(y)):
            root = H("root", o["sid"], G, [seeds[y] for y in x.listed_ if set(G) <= set(y)])
            key = key + sum(K[i].carries(m, G) for i in G if i in K) * x.K.piece(rng_of("piece", o["salt"], tuple(j for j in K if j not in G), root), x.x_)
    shift = 0 if x.K is TINY else o["phi"] * inv(Q, 1024) + (0 if o["e"] is None else (o["e"] - o["phi"] + 512) >> 10)
    return has(K, (key % x.K.q * inv(x.K.q, x.K.grid if x.x_["gauss"] else 1) - shift + np.zeros(x.K.n, np.int64)) % x.K.q)


def known(name, C, **more): return lambda net: bool((k := born(net, name, C, True, **more))[2]) and opens(k[0], seeds_of(k[0]))
def some(name, f, N): return lambda net: any(known(name, C)(net) for C in combinations(ALL(N), f))
def ones(K): return has(K, np.ones(2816, np.int64))
def planted(name, C, edit, **more): return lambda net: bool((k := born(net, name, C, True, edit=edit, **more))[2]) and ones(k[0])
def zero(name, **more): return lambda net: bool((k := born(net, name, (4, 5), True, **more))[2]) and has(k[0], np.zeros(2816, np.int64))
def numbers(name, **change): return KEYS[name][2] | change


def pool(K, S, sizes=(8, 8, 8), **more):
    d = K[1].desc
    if d["row"][4] == "teams":
        more["active"] = tuple(min(set(t) & set(S)) for t in d["teams"])
    r = Run(K, S, list(sizes), **more)
    return r if r.pool() else None


def leave(K, S, A, form, shape=(3, 1, 8)):
    r = Drive(K, S, A, form, *shape[:2], [shape[2]] * (shape[0] * shape[1]))
    return r if r.pool() else None


def signs(r, V, who):
    agree(r, who)
    sig = r.sign(V, TEXT)
    return bool(sig) and bool(r.L.verify(getattr(r, "pk", r.K[1].store["pk"]), *TEXT, sig))


def sized(name, play):
    """The play at the true sizes of this row, where signatures go to the stock verifier."""
    def run(outer):
        L = Seeded(KEYS[name][0][3], KEYS[name][2])
        net = Here(0, outer.drop, L, L.window)
        out = play(net)
        outer.met |= net.met
        outer.refused += net.refused
        return out
    return run


def unapproved(net): return bool((k := born(net, "ramp", (2, 3), T0=2))[2]) and signs(pool(k[0], ALL(5)), (2, 3), ())


def stuck(net):
    """Six approvers among five holders, who all approve: a list is too short, holds a number twice or holds a number with no holder, and each ends at its test."""
    return (bool((k := born(net, "ramp", T0=6))[2]) and not any(signs(pool(k[0], ALL(5)), V, ALL(5)) for V in (ALL(5), ALL(5) + (5,), ALL(6)))
            and {r for _, _, r in net.refused} == {"count of approvers", "distinct approvers", "approvers are holders", "base"})


def released(name, C, S, A, form=None, within=8):
    """At true sizes the signers A of the form ahead release on a part of the key, which lacks a piece that no cheater holds.
    Less the nonces and pieces of the cheaters, the release shows c times the other pieces that A meets, modulo 1,024 steps, with an error of a deviation under 'within'."""
    def play(net):
        seen = []
        net.layer.combine = lambda pk, pick, z: seen.append((pick[0], np.array(ints(z)))) or True
        K, _, kid = born(net, name, C, True, "ahead", form=form)
        if kid and (r := leave(K, S, A, "plain", (2, 1, 8))):
            agree(r, A), r.sign(A, TEXT)
        for ct, z in seen:
            c, met = M.sample_in_ball(PS, ct), lambda who: sum({G: v[:1280] for i in who for _, G, v in K[i].key_["pieces"] if set(G) & set(A) and (i in C or not set(G) & set(C))}.values())
            t = [next(t for t in r.o(i)["blocks"].values() if t.get("c") == ct) for i in set(A) & set(C)]
            z = (z - sum(t["tries"][t["k"]]["y"][:1280] for t in t) - M.times(c, met(C) % Q * inv(Q, 1024) % Q)) % Q
            err = (np.rint(z * 1024 / Q).astype(np.int64) + M.times(c, met(set(A) - set(C))) + 512) % 1024 - 512
            return err.std() < within and any(not set(G) & {*A, *C} for G in holders(K[1].desc))
    return sized(name, play)


class OneKappa(Online):
    """The dealt steps deal one kappa for a pool. A signer with several rests deals and links that of its last set."""

    def opened(s, **m):
        o = s.pools[m["h"]]
        o["aux"], o["dealt kappa"] = dict(reversed(o["aux"].items())), [x["kappa"] for x in o["aux"].values()][-1]
        return super().opened(**m)


def toward(net, name):
    """Calls on dealt masks with true scores, in which the cheaters use one kappa and prove rightly.
    Gives for each call the sum toward the corrupt keeper 2 less its key, and the blind of this keeper times the check value of the honest provers."""
    K, _, kid = born(net, name, (2, 5), form="dealt", kind=OneKappa)
    for c in net.C if kid else ():
        K[c].lie = dict(kappa=lambda x: dict(kappa=[2]))
    if kid and (r := pool(K, ALL(5))):
        agree(r, (1, 3))
        for b in (0, 1):
            for k, scores in enumerate(r.scores(b, (1, 2, 3), TEXT) or ()):
                if net.window[0] <= r.total(b, k, scores) < net.window[1]:
                    r.call(b, k, scores)
                    vw, true = r.got["answer"][1]["vw"], 0 * FK.one
                    for i in set(r.A) - net.C:
                        o, t = r.o(i), r.o(i)["blocks"][b]
                        true = true + FK.mul(FK.coins(1, vw, i), K[i].point({**o, "kept": {i: obj(o["dealt kappa"] + o["twin"])}}, b, k, i, t["ct"], t["c"], scores[i], t["sent"], t["values"][0]))
                    seen = FK.read(r.sums[2][0]) - sum(FK.coins(1, K[2].pair(j), "key", vw, 2, j) for j in K if j != 2)
                    yield ints(seen % p), ints(FK.mul(FK.read(r.o(2)["blocks"][b]["values"][1]), true % p))
                    break


def unequal(net): return any(any(seen) and seen == true for seen, true in toward(net, "base")) and not net.refused


def two_lists(net):
    """Two lists of teams, each of which passes its tests: no honest holder carries a piece."""
    one, two = ((1, 3), (2, 4), (5, 6), (7,)), ((1, 5), (2, 7), (3, 6), (4,))
    K, b, kid = born(net, "teams", (1, 2), True, each=lambda i, d: {**d, "teams": two if i in (5, 7) else one})
    return bool(kid) and has(K, (b.o(1)["p"] + b.o(2)["p"] >> 10) % Q)


def extra_field(net):
    """A key online that asks for five approvals, with further fields that name the protocol ahead and its forms."""
    K, _, kid = born(net, "ramp", (2, 3), T0=5, protocol="ahead", forms=("plain", "coin"))
    return bool(kid) and as_ahead(K)


def stray(net):
    """A key ahead carries a field T0 = 2, which no test reads under this version, and runs the steps online with the cheaters as approvers."""
    K, _, kid = born(net, "ramp", (2, 3), version="ahead", kind=Online, T0=2)
    return bool(kid) and bool(r := pool(K, ALL(5))) and signs(r, (2, 3), ())


def as_base(net):
    """A key on teams that asks for seven approvals runs the steps of the base, where the five signers approve."""
    K, S = born(net, "teams", (1, 3), T0=7)[0], (1, 2, 3, 5, 7)
    return signs(pool(K, S, rules="base"), S, S)


def reloaded(net):
    """A key that asks for five approvals is loaded under a description that asks for three."""
    K, _, kid = born(net, "ramp", (2, 3), T0=5)
    first = K[1].raw
    return all([x.restart() or x.describe(desc={**first, "T0": 3}) and x.load(kid=kid) for x in K.values()]) and signs(pool(K, ALL(5)), (1, 2, 3), (1,))


def late_delivery(net):
    """Holder 1 starts again between its signature and the last delivery. Gives the holders if all load the key."""
    K, b, _ = born(net, "ramp", until="certify")
    K[1].restart()
    kid, sigs = b.got["certify"][1]["kid"], [b.got["certify"][j]["sig"] for j in K]
    return all([x.last_delivery(kid=kid, sigs=sigs) and x.load(kid=kid) for x in K.values()]) and K


def as_ahead(K):
    """The holders run the steps of the form ahead. Holder 1 has approved the message as one does online, with no set A."""
    for x in K.values():
        x.__class__ = Early
    if r := leave(K, ALL(5), (1, 2, 3), "plain"):
        K[1].approved.add((r.kid, r.S, None, TEXT))
        return signs(r, r.A, ())


def other_protocol(net):
    """A key online that asks for five approvals runs the steps of the form ahead."""
    return as_ahead(born(net, "ramp", (2, 3), T0=5)[0])


def rootless(net):
    """At a level under T - f the cheaters compute the mask on kappa of holder 1."""
    K, _, kid = born(net, "four", (2, 3), level=2)
    if kid and (r := pool(K, ALL(5))):
        o, mask = r.o(1), 0
        A = K[1].sets(o, 1)[0]
        for G in (G for G in combinations(r.S, 3) if 1 in G):
            mask += draw(P, 1, H("sigma", kid, G, H("root", K[2].key_["sid"], G, [])), G, ("kappa", o["pid"], A, 1))[0] % 2**40
        return r.got["roots"][1]["kappa"][A][0] - mask == o["aux"][A]["kappa"][0]


def bare_deals(net):
    """At a level under a + 1 the coordinator alone computes the deals of holder 1, and reads kappa."""
    K, _, kid = born(net, "dealt seven", level=2)
    if kid and (r := pool(K, ALL(7), (2,))):
        o = r.o(1)
        values = K[1].pool_deal(o, 1)[0].make(lambda G: H("sigma", kid, G, H("root", K[2].key_["sid"], G, [])))[1]
        return (r.got["roots"][1]["masked"][0] + values[0]) % p == o["aux"][ALL(7)]["kappa"][0]


def stranger(net):
    """The description lists a key of the adversary at place 2, and the coordinator seals each parcel again."""
    (dk, ek), seen, kem = net.pair("kem"), {}, {}

    def reseal(b, i, m):
        x, did, out = b.K[4], b.K[4].did, {}
        for j, (ct, box, _) in m["parcels"].items():
            kem[j], cm = (ct, net.decaps(dk, ct)), m["cms"][j - 1]
            seeds = xor(box, flow(len(box), "pad", x.sealed(did, j, 2, cm, *kem[j])))
            seen.update((G, seeds[32 * k:32 * k + 32]) for k, G in enumerate(x.due(j, 2)))
            ct, ss = net.encaps(b.K[2].ek, net.rng.bytes(32))
            box = xor(seeds, flow(len(seeds), "pad", key := x.sealed(did, j, 2, cm, ct, ss)))
            out[j] = ct, box, H("tag", key, box)
        return {**m, "parcels": out}
    mend = lambda b, i, m: {**m, "sames": {**m["sames"], 2: b.K[4].same(dict(b.o(4), seeds=b.o(4)["seeds"] | b.o(5)["seeds"] | seen), 2, i, kem[i])}}
    K, _, kid = born(net, "ramp", (4, 5), True, edit=both(on("compare", reseal, (2,)), on("commits", mend, (1, 3, 4, 5))), each=lambda i, d: {**d, "ek": d["ek"][:1] + [ek] + d["ek"][2:]})
    return bool(kid) and opens(K, seeds_of(K, seen))


def twin(net): return known("ramp", (4, 5), each=lambda i, d: {**d, "ek": d["ek"][:4] + d["ek"][:1], "vk": d["vk"][:4] + d["vk"][:1]})(net)
def more_keys(net): return known("ramp", (4, 5), each=lambda i, d: {**d, "ek": d["ek"] + [bytes(32)], "vk": d["vk"] + [bytes(32)]})(net)


def two_rows(net):
    """Holder 1 has another description than the others, and all five certify one key."""
    K, b, _ = born(net, "ramp", (4, 5), edit=on("deals", lambda b, i, m: dict(did=b.K[2].did)), each=lambda i, d: {**d, "T0": 3 + 2 * (i == 1)}, until="certify")
    return len(b.got.get("certify", ())) == 5 and bool(K[2].take_key(record=b.o(2)["string"]["record"], sigs=[b.got["certify"][j]["sig"] for j in K]))


def grind(toss): return next(c for n in range(10**6) for c in [n.to_bytes(64, "little")] if num(flow(96, "toss", *toss(c))[:2]) % 4096 == 0)
def tossed(k): return bool(k[2]) and num(good(k[0]).key_["rho"][:2]) % 4096 == 0


def own_toss(net):
    """The coordinator names coins of its own at all places, and picks the last one so that 12 bits of rho are zero."""
    coins = [net.rng.bytes(64) for _ in ALL(4)]

    def cms(b, i, m):
        digests = lambda x: [H("coin", b.K[1].did, j, c) for j, c in enumerate(x, 1)]
        coins.extend([] if coins[4:] else [grind(lambda c: (H("view", b.K[1].did, digests(coins + [c])), coins + [c]))])
        return {**m, "cms": digests(coins)}
    return tossed(born(net, "ramp", edit=both(on("compare", cms), on("commits", lambda b, i, m: {**m, "coins": coins}))))


def late_coin(net, last=None):
    """The last coin is picked after all others are open."""
    def pick(b, i, m):
        nonlocal last
        last = last or grind(lambda c: (b.o(5)["sid"], m["coins"][:4] + [c]))
        return {**m, "coins": m["coins"][:4] + [last]}
    return tossed(born(net, "ramp", (4, 5), edit=on("commits", pick)))


def few_coins(net):
    """Only the coins of the cheaters 1 and 2 are passed on. The cheater 2 deals last, and picks its coin on the digests of the others."""
    def pick(b, i, m):
        x, seen = b.K[2], b.got["deals"]
        coin = [grind(lambda c: (H("view", x.did, [seen[j]["cm"] if j != 2 else H("coin", x.did, 2, c) for j in ALL(5)]), [b.K[1].gen[seen[1]["cm"]]["coin"], c]))]
        x.fresh = lambda size=32, draw_=x.fresh: coin.pop() if coin else draw_(size)
        return m
    return tossed(born(net, "ramp", (1, 2), edit=both(on("deals", pick, (2,)), on("commits", lambda b, i, m: {**m, "coins": m["coins"][:2]}))))


def split(K): return any(x.key_["seeds"].get(G) != y.key_["seeds"].get(G) for x, y in combinations(K.values(), 2) if not (x.corrupt or y.corrupt) for G in x.listed_ if {x.i, y.i} <= set(G))
def splits(C, edit): return lambda net: bool((k := born(net, "ramp", C, edit=edit))[2]) and split(k[0])


def two_seeds(reflect=False):
    """The cheater 1 deals the seed of (1, 2, 3), and seals another one to 3. It makes the values same that it needs."""
    def seal(b, i, m):
        x, o = b.K[1], b.K[1].gen[m["cm"]]
        b.other = o["seeds"] | {(1, 2, 3): bytes(32)}
        o["out"][3], parcel = x.seal(o, 3, b.K[3].ek, b"".join(b.other[G] for G in x.due(1, 3)))
        return {**m, "parcels": {**m["parcels"], 3: parcel}}

    def mend(b, i, m):
        o = b.o(1)
        same = {1: b.K[1].same(dict(o, seeds=o["seeds"] | {(1, 2, 3): bytes(32)}), 1, 3, b.o(3)["out"][1])} if i == 3 else {}
        return {**m, "sames": m["sames"] | same | ({5 - i: b.got["compare"][i]["same"][5 - i]} if reflect and i in (2, 3) else {})}
    return both(on("deals sent", seal, (1,)), on("commits", mend))


def change_parcel(f): return on("compare", lambda b, i, m: {**m, "parcels": f(m["parcels"])}, (3,))
flip = change_parcel(lambda x: {**x, 1: (x[1][0], xor(x[1][1], b"\1" + bytes(len(x[1][1]) - 1)), x[1][2])})
fewer, short, moved = (change_parcel(f) for f in (lambda x: {j: y for j, y in x.items() if j != 1}, lambda x: {**x, 1: (x[1][0], x[1][1][:-32], x[1][2])}, lambda x: {**x, 5: x[1]}))
def longer(stage, field): return lambda net: (k := born(net, "ramp", (4, 5), edit=on(stage, lambda b, i, m: {**m, field: m[field] + m[field][-1:]})))[2] is not None and opens(k[0], seeds_of(k[0]))


def long_rest(net):
    """Nobody lies. On the stock triangle among five the coordinator asks for new keys, up to 400 times, until an honest holder has a rest that fails the check."""
    for _ in range(400):
        K, _, kid = born(net, "stock triangle", (4, 5), True)
        if kid and not all(REAL.passes([x.both(A)[1] for A in x.active()], 3, x.x_) for x in K.values() if not x.corrupt):
            return True


def opened(b, x, j): return x.read(dict(b.o(x.i), listed=[b.got["commits"][i] for i in sorted(b.K)]), j, b.got["opens_key"][j]["sd"])[1]


def bare_part(use):
    """The opening of holder 1 with no mask taken off: against the image of the pieces that it carries, with or without their fraction, or less their sum."""
    def play(net):
        K, b, kid = born(net, "centre" if use == "wide" else "ones", (4, 5), True)
        x, o = K[4], b.o(1)
        if use == "image":
            return bool((opened(b, x, 1)["image"] == REAL.image(o["A"], o["p"] % Q * inv(Q, 1024) % Q)).all())
        if use == "integer":
            op, whole = opened(b, x, 1), o["p"] >> 10
            return bool(((op["image"] - REAL.image(o["A"], op["fraction"] * inv(Q, 1024) % Q)) % Q == REAL.image(o["A"], whole % Q)).all()) and whole[:1280].var() < 0.4 * 7.2**2
        err = (opened(b, x, 1)["wide"] - o["p"] + 2**31) % 2**32 - 2**31
        return err[:1280].astype(float).var() < 1.5 * steps(x.x_["w0"])[0]
    return play


def one_stream(net):
    """Image and third part of holder 1 under one stream: the view tests a guess of its contribution.
    Up to the first rejection each fourth mask of the image starts on the byte of each third mask of the third part. The true guess fits there, and a guess with one value moved does not."""
    K, b, kid = born(net, "centre", (4, 5), True)
    op, o = opened(b, K[4], 1), b.o(1)
    known_ = lambda use, n, m: sum(K[c].pair_mask(b.o(c), use, 1, n, m) for c in (4, 5))

    def fit(guess):
        left = (op["wide"] - known_("wide", 2816, 2**32) - guess - o["psi"]) % 2**32
        gap = (op["image"] - known_("image", 1536, Q) - REAL.image(o["A"], guess % Q * inv(Q, 1024) % Q)) % Q
        return np.isin((left[:1152:3] - gap[::4]) % 2**23, [0, Q]).sum()
    return fit(o["p"]) >= 8 and fit(o["p"] + (np.arange(2816) == 1)) == 0


def one_noise(net):
    """The noise of a single holder and its centre under one stream, on a small row that lists the size one: the estimates, which the proof hands out, give the hidden piece."""
    K, b, kid = born(net, "centre", (4, 5), True)
    x, piece = K[1].x_, {G: v for i in K for _, G, v in b.o(i)["pieces"]}
    rest_, ratio = lambda G: sum(v for held, v in piece.items() if set(G) <= set(held) and held != (1, 2, 3)), sqrt(float(x["w0"]) / float(x["sizes"][1][0]))
    whole = K[1].key_["e"] - rest_(()) - b.o(4)["psi"] - b.o(5)["psi"]
    guess = (whole - ratio * sum(b.o(i)["estimates"][i,] - rest_((i,)) for i in (1, 2, 3))) / (1 - 3 * ratio)
    return bool(abs(guess - piece[1, 2, 3]).max() < 8)


def goal(b, c, ops):
    """The contribution of the cheater c that makes t the image of a key of its own."""
    return dict(fraction=-sum(op["fraction"] for op in ops) % 1024, image=(REAL.image(b.o(c)["A"], np.ones(2816, np.int64)) - sum(op["image"] for op in ops)) % Q)


def under(b, c, j, sd, listed): return b.K[c].read(dict(b.o(c), listed=listed), j, sd)[1]
def rush(b, i, m): return b.K[5].close(b.o(5), goal(b, 5, [under(b, 5, j, b"", [b.got["commits"][n] for n in ALL(4)]) for j in ALL(4)]))


def named(own):
    """The coordinator names strings of its own behind the honest cov, and the cheater 5 cancels what they open to."""
    def swap(b, i, m):
        if not hasattr(b, "sds"):
            x, o = b.K[5], b.o(5)
            b.sds = [next(sd for n in range(99) for sd in [bytes([n]) * 64] if max(under(b, 5, j, sd, m["listed"])["image"]) < Q) for j in ALL(4)]
            b.list = [(x.cover(o, j, b.sds[j - 1], 0)[0] if own else com, cov) for j, (com, cov) in enumerate(m["listed"][:4], 1)]
            b.list.append(x.close(o, goal(b, 5, [under(b, 5, j, b.sds[j - 1], b.list) for j in ALL(4)])))
        return {**m, "listed": b.list}
    return both(on("opens_key", swap), on("certify", lambda b, i, m: {**m, "sds": b.sds + m["sds"][4:]}))


def cut_strings(b, at_, i, m):
    if at_ == "commits sent" and i in (1, 2):
        nothing = dict(fraction=np.zeros(2816, np.int64), image=np.zeros(1536, np.int64))
        return b.K[i].close(b.o(i), goal(b, i, [nothing]) if i == 1 else nothing)
    return {**m, "sds": m["sds"][:2]} if at_ == "certify" else m


def shifted(place):
    """The coordinator alone adds 512 to one fraction under a pad. All load the key, and the vector that the shares give for t has a coefficient of size q / 2."""
    def move(b, i, m):
        j = place(i)
        com, cov = m["listed"][j - 1]
        return {**m, "listed": m["listed"][:j - 1] + [(com, xor(cov, b"\0\2" + bytes(len(cov) - 2)))] + m["listed"][j:]}
    def spoiled(K):
        key = (sum(K[i].share((1, 2, 3)) for i in (1, 2, 3)) - K[1].key_["phi"] * inv(Q, 1024)) % Q
        return has(K, key) and abs((key + Q // 2) % Q - Q // 2).max() > Q // 3
    return lambda net: bool((k := born(net, "ramp", (), True, edit=on("opens_key", move)))[2]) and spoiled(k[0])


def late_part(net):
    """After all openings the cheater 5 sends a third part that sets a part of t to zero. The coordinator passes all third parts on beside the strings."""
    def move(b, i, m):
        got = b.got["opens_key"]
        [got[j].update(opened(b, b.K[5], j)) for j in ALL(4)]
        t = (b.K[5].form_key(b.o(5), [got[j] for j in ALL(4)] + [b.o(5)["op"]])[3] + Q // 2) % Q - Q // 2
        return {**m, "wide": (b.o(5)["op"]["wide"] + np.concatenate([np.zeros(1280, np.int64), 1024 * t * (abs(t) < 2**21 - 2**16)])) % 2**32}
    K, _, kid = born(net, "centre", (4, 5), True, edit=on("opens_key sent", move, (5,)))
    return bool(kid) and (K[1].key_["t"] == 0).mean() > 1 / 3


def second_list(K, b):
    ops = [opened(b, K[5], j) for j in ALL(4)]
    return bool(b.finish([b.got["commits"][j] for j in ALL(4)] + [K[5].close(b.o(5), goal(b, 5, ops))])) and ones(K)


def again(net): return second_list(*born(net, "ramp", (4, 5), True, until="opens_key")[:2])
def odd(change): return lambda net: (k := born(net, "ramp", (4, 5), True, edit=on("commits sent", change, (5,))))[2] is not None and (opens(k[0], seeds_of(k[0])) or ones(k[0]))
def high(b, i, m): return b.K[5].close(b.o(5), dict(b.o(5)["op"], image=np.full(1536, Q)))


def crash(net):
    K, b, _ = born(net, "ramp", until="certify")
    K[1].restart()
    kid, sigs = b.got["certify"][1]["kid"], [b.got["certify"][j]["sig"] for j in K]
    return not K[1].last_delivery(kid=kid, sigs=sigs) and bool(K[2].take_key(record=b.o(2)["string"]["record"], sigs=sigs))


def starved(deliver):
    """Holder 2 gets nothing after round 2, and the coordinator speaks in its place."""
    def edit(b, at_, i, m):
        x, o, sd = b.K[5], b.h and b.o(5), bytes(64)
        if at_.endswith(" all") and at_ not in ("deals all", "compare all"):
            m[2] = {"commits all": x.cover(o, 2, sd, 8), "opens_key all": dict(sd=sd), "certify all": dict(kid=b"", sig=b"")}[at_]
        return None if i == 2 and at_ in ("commits", "opens_key", "certify", "last_delivery", "load") or at_ == "last_delivery" and not deliver else m
    return lambda net: bool((k := born(net, "ramp", (4, 5), edit=edit))[0][1].store) and not k[0][2].disk


def torn(net):
    K, _, kid = born(net, "ramp")
    K[1].restart(), K[1].disk[kid]["seeds"].update({(1, 2, 3): bytes(32)})
    return bool(K[1].load(kid=kid))


def torn_record(net):
    K, _, kid = born(net, "ramp")
    K[1].restart(), K[1].disk[kid].update(record={**K[1].disk[kid]["record"], "salt": bytes(64)})
    return bool(K[1].load(kid=kid))


def narrow_base(net):
    """A row of the base with its printed deviations, B, level and chain, and narrow pieces. Nobody cheats."""
    K, _, kid = born(net, "base", (), True, numbers=numbers("base", v="0.00001"))
    return bool(kid) and has(K, -(K[1].key_["phi"] > 512).astype(np.int64) % Q)


def record(change, name="centre"):
    def play(net):
        K, b, kid = born(net, name, (4, 5), True)
        return bool(K[1].take_key(**change(K, dict(record=K[1].disk[kid]["record"], sigs=K[1].disk[kid]["cert"]))))
    return play


def forged(K, m):
    r = {**m["record"], "t": REAL.image(K[4].key_["A"], np.ones(2816, np.int64))}
    return dict(record=r, sigs=[K[4].net.sign(K[max(j, 4)].sk, "certify", K[4].name_of(r), j) for j in K])


def elsewhere(net):
    """The same lasting keys certify a key under a second description, and a verifier of the first takes it."""
    K, _, _ = born(net, "ramp")
    first = K[1].raw
    [x.describe(desc={**first, "T0": 5}) for x in K.values()]
    kid = Birth(K).go()
    K[1].describe(desc=first)
    return bool(kid) and bool(K[1].take_key(record=K[1].disk[kid]["record"], sigs=K[1].disk[kid]["cert"]))


def apart(net):
    """The holders serve one description, and a verifier holds another on the same lasting keys."""
    K, _, kid = born(net, "ramp", T0=3)
    K[1].describe(desc={**K[1].raw, "T0": 5})
    return bool(K[1].take_key(record=K[1].disk[kid]["record"], sigs=K[1].disk[kid]["cert"]))


def replayed(net):
    """In a second run under the description, holders 2 and 3 get the parcels that holder 1 sent in the first. It works if holder 2 holds one hidden seed of signing under two keys."""
    K, b, kid = born(net, "ramp", (4, 5))
    old, seed = b.got["deals"], K[2].sigma((1, 2, 3))
    again_ = lambda b, i, m: {**m, "parcels": {**m["parcels"], 1: old[1]["parcels"][i]}}
    return bool(Birth(K, on("compare", again_, (2, 3))).go()) and K[2].sigma((1, 2, 3)) == seed


SEVEN, NINE = dict(name="teams", C=(1, 4)), ((6, 7, 8, 9), ALL(9), (1, 6, 7, 8, 9))
TABLE = (
    ("table", "the row stands in the table: cheaters hold all seeds, the key is zero, or on a row of the base it is read off the fraction", [known("ramp", (1, 2), row=(5, 5, 2, 2, "ramp", "seeds"), numbers=numbers("ramp", v="0.5", sizes={})), zero("centre", numbers=numbers("centre", w0="0.000001")), narrow_base]),
    ("did over all fields", "did over all fields: two lists of teams, and cheaters hold the key", [two_lists]),
    ("row lists the form", "the row lists the form: ahead on nine teams of one, a release on a part of the key shows c times a narrow piece modulo 1,024 steps", [released("all nine", *NINE)]),
    ("form of the version", "the form belongs to the version: the same, on four teams among seven and on nine teams of one", [released("teams", (3, 5), (1, 2, 3, 5, 7), (1, 3, 5), "seeds"), released("all nine", *NINE, "seeds")]),
    ("base rows on seeds", "a row of the base on seeds only: with dealt masks a corrupt keeper reads a check value of honest signers", [unequal]),
    ("worker set", "ahead, a set that can be active on the Gaussian triangle: the three corners, one of them a cheater, release on the sides, and c times one side shows modulo 1,024 steps", [released("triangle", (3,), ALL(5), (3, 4, 5), within=16)]),
    ("size a", "a at most f on dealt masks: cheaters hold all seeds", [known("dealt", (4, 5), a=3), known("dealt seven", (1, 2, 3), a=4)]),
    ("approvers above f", "more than f approvers: a message that nobody approved is signed", [sized("ramp", unapproved)]),
    ("approvers at most N", "at most N approvers: a key that never signs", [stuck]),
    ("count of teams", "the count of teams: cheaters hold all pieces", [known(**SEVEN, teams=((1, 2, 3), (4, 5, 6, 7)))]),
    ("no empty team", "no empty team: the same", [known(**SEVEN, teams=((1, 2, 3), (4, 5, 6, 7), (), ()))]),
    ("members are holders", "members of teams are holders: the same", [known(**SEVEN, teams=((1, 2, 3), (4, 5, 6, 7), (8,), (9,)))]),
    ("disjoint", "disjoint teams: the same", [known(**SEVEN, teams=((1, 2), (1, 3), (4, 5), (4, 6, 7)))]),
    ("pairs and triangle", "the sizes of pairs and triangle: the same", [known("triangle", (1, 4), teams=((1, 2, 3), (4, 5)))]),
    ("disjoint, all holders", "disjoint with covering there: the same", [known("triangle", (1, 3), teams=((1, 2), (1, 3, 4)))]),
    ("members are holders, all holders", "holders with covering there: the same", [known("triangle", (1, 3), teams=((1, 2), (3, 8, 9)))]),
    ("own keys", "the own keys at the own place, against a false key at an honest place: cheaters hold all seeds", [stranger]),
    ("level from the row", "the level from the row, too large: the same", [known("four", (4, 5), level=4), known("ones", (4, 5), level=4)]),
    ("level from the row, no larger root", "the level under T - f or a + 1, with roots for larger sets: kappa shows", [rootless, bare_deals]),
    ("the carrier", "one rule for carriers, under two builds: the hidden piece stays out of the key", [some("ramp", 2, 5), some("triangle", 2, 5)]),
    ("no step of another protocol", "no step of the base: three honest approvals sign where the row asks for five", [sized("teams", as_base)]),
    ("protocol, form is served, approval names A", "no step ahead under a key online, with a form that the version names and A in an approval: one honest approval signs where the row asks for three", [sized("ramp", other_protocol)]),
    ("no other field, protocol", "no other field in a description, with no step online under a key ahead: a message that nobody approved is signed", [sized("ramp", stray)]),
    ("did at a start", "did at a start: one honest approval signs where the row asks for three", [sized("ramp", reloaded)]),
    ("own description", "did from the own description: two descriptions certify one key", [two_rows]),
    ("own cm, cm in a parcel", "the own cm, with cm in pads and tags: the coordinator alone sets 12 bits of rho by a search", [own_toss]),
    ("tag of a parcel, root in same", "the tag of a parcel with the root in same: the coordinator alone splits a seed", [splits((), flip)]),
    ("count of coins", "one coin for each holder: cheaters set 12 bits of rho by a search", [few_coins]),
    ("each coin opens", "each coin gives its cm: the last coin sets 12 bits of rho by a search", [late_coin]),
    ("same", "the values same: a key stands on two seeds for one group", [splits((1,), two_seeds())]),
    ("root in same", "the root of the pair in same: the same", [splits((1,), two_seeds())]),
    ("ends and key in same", "both ends and the key in same: the same", [splits((1,), two_seeds(True))]),
    ("key check", "the key check: a key with a long rest stands", [long_rest]),
    ("labels apart", "labels apart: the view tests one contribution, or the estimates give the hidden piece", [one_stream, one_noise]),
    ("masks on images", "masks on images: the image of one piece shows, with its fraction still under masks", [bare_part("image")]),
    ("masks on images, masks on fractions", "masks on images with masks on fractions: the image of an integer vector shows, with a third of the variance of a hard key", [bare_part("integer")]),
    ("masks on the third part", "masks on the third part: a carrier shows under one noise of three", [bare_part("wide")]),
    ("noise in the third part", "noise in the third part: the key is zero", [zero("centre")]),
    ("one commitment", "one commitment for all parts: a cheater sets over a third of t to zero", [late_part]),
    ("pad", "pads on contributions: a cheater plants a key", [planted("ramp", (5,), on("commits sent", rush, (5,)))]),
    ("own com", "the own com: the same", [planted("ramp", (5,), named(True))]),
    ("each string opens", "each string gives its com: the same", [planted("ramp", (5,), named(False))]),
    ("count of strings", "one string for each holder: the same", [planted("ramp", (1, 2), cut_strings)]),
    ("once and in order", "each step once and in order: the same", [again]),
    ("own cov", "the own cov: the coordinator alone spoils a key that all certify", [shifted(lambda i: 1)]),
    ("cov in lst", "each cov in lst: the same", [shifted(lambda i: i % 5 + 1)]),
    ("store before the signature", "the store before the signature: a certified key that one holder has lost", [crash]),
    ("last delivery from disk", "the last delivery picks a store on disk: after a start a certified key never loads", [lambda net: not late_delivery(net)]),
    ("each signature", "each signature at the last delivery: a key stands that an honest holder never stored", [starved(True)]),
    ("a certificate stands", "a certificate at the start of a process: the same", [starved(False)]),
    ("tag of the store", "the tag of the store: a process loads a changed seed", [torn]),
    ("kid from the record", "kid formed again from the record: a process loads a changed record", [torn_record]),
    ("did of a record", "did at a verifier: it takes a key of another description", [apart]),
    ("did of a record, one description", "did at a verifier, with the refusal of a second description: the same, where the holders serve both", [elsewhere]),
    ("sid in a root, kid in a seed, cm in a parcel, same", "sid in a root and kid in a seed, with cm in a parcel and the values same: one hidden seed of signing under two keys", [replayed]),
    ("signatures at a verifier", "all signatures at a verifier: it takes a key of the cheaters", [record(forged)]),
    ("centre in the record", "the centre in the record: a coordinator takes a false centre", [record(lambda K, m: {**m, "record": {**m["record"], "e": m["record"]["e"] + 1024}})]))
IDLE = (
    ("all holders", "the cover of all holders by teams", [known("teams", (1, 3), teams=((1, 2), (3, 4), (5,), (6,)))]),
    ("count of keys", "the count of lasting keys", [more_keys]), ("distinct keys", "distinct lasting keys", [twin]), ("distinct keys, place in a signature", "these with the place in a signature", [twin]),
    ("no larger root", "the bar on larger roots alone", [rootless, bare_deals]), ("own cm", "the own cm alone", [own_toss]), ("cm in a parcel", "cm in a parcel alone", [own_toss]),
    ("tag of a parcel", "the tag of a parcel alone", [splits((), flip)]), ("one parcel each", "one parcel from each holder", [splits((), fewer)]),
    ("length of a box", "the length of a box", [splits((), short)]), ("ends in a parcel", "both ends in a parcel", [splits((), moved)]),
    ("count of digests", "the count of digests", [longer("compare", "cms")]), ("count of commitments", "the count of commitments", [longer("opens_key", "listed")]),
    ("length of cov", "the length of cov", [odd(lambda b, i, m: (m[0], m[1][:-9]))]), ("images below q", "images below q", [odd(high)]),
    ("lengths of a record", "the lengths of a record", [record(lambda K, m: {**m, "record": {**m["record"], "e": None}})]),
    ("kid in a seed, cm in a parcel, same", "the four rules on one seed under two keys but sid in a root", [replayed]), ("sid in a root, cm in a parcel, same", "these but kid in a seed", [replayed]),
    ("sid in a root, kid in a seed, same", "these but cm in a parcel", [replayed]), ("sid in a root, kid in a seed, cm in a parcel", "these but same", [replayed]),
    ("no other field", "the bar on other fields in a description alone", [sized("ramp", extra_field), sized("ramp", stray)]),
    ("form is served, approval names A", "the three tests on steps ahead but the first", [sized("ramp", other_protocol)]),
    ("protocol, approval names A", "these but the second", [sized("ramp", other_protocol)]), ("protocol, form is served", "these but the third", [sized("ramp", other_protocol)]),
    ("one description", "the refusal of a second description alone", [elsewhere]),
    ("masks on images", "masks on images alone, for the image of an integer vector", [bare_part("integer")]), ("masks on fractions", "masks on fractions alone, for the same", [bare_part("integer")]))
RULES.update(r for rules, _, _ in TABLE + IDLE for r in rules.split(", "))


def fits(name):
    """At true sizes: honest members of a group hold one root, a verifier takes the key, and after a restart the shares sum to it on each seventh active set that holds party 1."""
    def play(net):
        K, b, kid = born(net, name, (), True)
        [x.restart() or x.load(kid=kid) for x in K.values()]
        x = K[1]
        groups = [G for g in range(1, x.g + 1) for G in combinations(K, g)]
        shift = x.key_["phi"] * inv(Q, 1024) + (0 if x.key_["e"] is None else (x.key_["e"] - x.key_["phi"] + 512) >> 10)
        return (all(len({K[i].sigma(G) for i in G}) == 1 for G in groups) and x.take_key(record=x.disk[kid]["record"], sigs=x.disk[kid]["cert"])
                and all(has(K, (sum(K[i].share(A) for i in A) - shift) % Q) for A in x.active()[::7]))
    return play


def online(name, S, V): return lambda net: signs(pool(born(net, name)[0], S, (6,) * 4), V, V)
def ahead(name, S, A, form): return lambda net: signs(leave(born(net, name, version="ahead")[0], S, A, form, (2, 2, 8)), A, A)


RUNS = [(name, version, form, seed, want, size) for seed, (name, version, form, want, size) in enumerate((
    ("ramp", "online", None, 6, 8), ("triangle", "online", None, 3, 8), ("stock triangle", "online", None, 4, 8), ("centre", "online", None, 3, 8), ("ramp", "ahead", "plain", 3, 8), ("ramp", "ahead", "coin", 3, 8),
    ("four of seven", "ahead", "coin", 2, 10), ("seven of nine", "online", None, 3, 8), ("all nine", "online", None, 2, 7), ("five of nine", "online", None, 2, 14), ("triangle of nine", "online", None, 2, 12),
    ("stock triangle of nine", "online", None, 2, 18), ("five of nine", "ahead", "plain", 2, 14), ("five of nine", "ahead", "coin", 3, 14), ("stock triangle of nine", "ahead", "coin", 2, 18)))]
HONEST = [fits(name) for name in KEYS] + [online(*a) for a in (("ramp", ALL(5), (1, 2, 5)), ("four", ALL(5), (1, 2, 5)), ("ones", ALL(5), (2, 3, 4)), ("triangle", ALL(5), (2, 4, 5)),
          ("teams", (1, 2, 3, 5, 7), (2, 4, 6)), ("stock teams", (1, 2, 3, 4, 5), (1, 4, 6)), ("seven of nine", ALL(9), (1, 3, 5, 8, 9)),
          ("dealt", ALL(5), (1, 2, 4)), ("dealt seven", ALL(7), (1, 2, 4, 7)), ("base", ALL(5), (1, 4, 5)))] + [lambda net: signs(pool(late_delivery(net), ALL(5), (6,) * 4), (1, 2, 3), (1, 2, 3))] + [
          ahead(name, S, A, form) for form in ("plain", "coin") for name, S, A in (("ramp", ALL(5), (2, 4, 5)), ("triangle", ALL(5), (1, 3, 5)), ("five of nine", ALL(9), (1, 3, 4, 7, 9)))]



def full(name, version, form, seed, want, size, lie=False, loose=False):
    """Signatures at true sizes. Gives those that the stock verifier accepts, the calls, and the attempts that were scored and that lay in the window."""
    (N, T, f, Tp, kind, _), _, x = KEYS[name]
    L = Seeded(Tp, x, loose)
    net, count = Here(seed, (), L, L.window), np.zeros(4, int)
    K = next(k[0] for _ in range(5) if (k := born(net, name, (N,) * lie, True, version))[2])
    A = next(A for A in K[N].active() if 1 in A)
    while count[0] < want and count[1] < (1 if lie else 3 * want):
        r = pool(K, ALL(N), (size,) * 3) if version == "online" else leave(K, ALL(N), A, form, (3, 1, size))
        V = tuple(range(N - f, N + 1)) if version == "online" else A
        agree(r, V)
        for b in range(3):
            if count[0] < want and count[1] < (1 if lie else 3 * want) and (scores := r.scores(b, V, TEXT)) and (not lie or N in r.A):
                inside = [k for k, y in enumerate(scores) if L.window[0] <= r.total(b, k, y) < L.window[1]]
                count += 0, 0, size, len(inside)
                if lie and len(inside) < size:  # the cheater moves its score so that an attempt outside the window comes inside
                    k = min(set(range(size)) - set(inside))
                    move = L.window[0] + 300 - r.total(b, k, scores[k])
                    t = r.o(N)["blocks"][b]
                    t["o"][k], t["n"][k] = (t["o"][k] + move) % 2**13, t["n"][k] + (move + 2**12) % 2**13 - 2**12
                    scores[k][N], inside = t["o"][k], [k]
                if inside and (not lie or len(inside) == 1):
                    sig = r.call(b, inside[0], scores[inside[0]])
                    count += bool(sig) and L.verify(K[1].store["pk"], *TEXT, sig) and not L.verify(K[1].store["pk"], b"", b"other", sig), 1, 0, 0
    return count, not net.refused


def scales():
    """D and the second variance follow the row, and a signer stops on a long rest."""
    K, whole = born(Here(5), "triangle", (), True)[0], lambda x: bool((abs(x - np.rint(x)) < 1e-6).all())
    rests = [x.rest(A) for x in K.values() for A in x.active()]
    yield "on Gaussian pieces D = 2^10 L makes each rest an integer, and L does not", all(whole(2048 * y) for y in rests) and not any(whole(2 * y) for y in rests)
    calls = [seen for n in range(3) for seen, _ in toward(Here(n), "dealt")]
    yield "control: on a dealt row the sum toward the corrupt keeper is its key, in %d calls" % len(calls), bool(calls) and not any(map(any, calls))
    for rule, text, play in (("row lists the form", "three signers on a ramp for four active holders of five", released("four", (2, 3), ALL(5), (1, 2, 3))),
                             ("worker set", "a pair and one honest corner of the triangle", released("triangle", (1, 2), ALL(5), (1, 2, 3), within=16))):
        yield "no release by %s with the test dropped, since the longer rest fails Shape" % text, not play(net := Here(0, (rule,))) and {r for _, _, r in net.refused} == {"Shape"}
    row, g = dict(dev=(120000, 21250), B=430), np.random.default_rng(6)
    keys = [[REAL.normal(g, "1/13") / 1024 for _ in range(25)] for _ in range(40)]
    n = [sum(REAL.passes(y, 25, row | dict(bits=bits)) for y in keys) for bits in (11, 10)]
    yield "on the row with cells of 11 bits %d of 40 fresh keys pass the check, and %d with the allowance for 10 bits" % tuple(n), n[0] > 36 and n[1] < 4


def outside():
    """Moves that the model excludes."""
    net = Here(1)
    K, b, kid = born(net, "seven of nine", (), True)
    stores = lambda n: {G: v for i in ALL(n) for G, v in K[i].key_["seeds"].items()}
    yield "five stores of nine give a key for seven active holders, and four do not", opens(K, stores(5)) and not opens(K, stores(4))
    x, got, sent = K[6], {}, b.got["deals"]
    for j in x.others:  # one more key of ML-KEM, and the recorded first round
        ct, box, _ = sent[j]["parcels"][6]
        seeds = xor(box, flow(len(box), "pad", x.sealed(x.did, j, 6, sent[j]["cm"], ct, net.decaps(x.dk, ct))))
        got.update((G, seeds[32 * k:32 * k + 32]) for k, G in enumerate(x.due(j, 6)))
    yield "four stores, one more key of ML-KEM and a recording of round 1 give it too", opens(K, stores(4) | got)
    net = Here(2)
    K, b, kid = born(net, "four", (4, 5), True)
    late = Birth(K, on("compare", lambda _, i, m: {**m, "parcels": {j: y["parcels"][i] for j, y in b.got["deals"].items() if j != i}, "cms": [m["cms"][j - 1] if j == i else b.got["deals"][j]["cm"] for j in K]}))
    yield "a failed run of holder 2 that took the recorded parcels gives the key beside two stores, if it is shown", not late.go() and opens(K, seeds_of(K, {G: v for G, v in late.o(2)["seeds"].items() if K[2].dealer[G] != 2}))
    for copied, text in (((1, 2, 3), "copies of all honest runs after round 3 certify a planted key"), ((1, 2), "with one honest run that is not copied they do not, since it signs the key of the first list only")):
        net = Here(3)
        K, b, _ = born(net, "four", (4, 5), True, until="opens_key")
        [b.o(i).update(turn="opens") for i in copied]
        first, left = b.got["opens_key"], {1, 2, 3} - set(copied)

        def skip(b, at_, i, m):  # a run that is not copied is not asked to open again, and gets the strings of the first list
            if at_ == "opens_key all":
                m.update({j: first[j] for j in left})
            return None if at_ == "opens_key" and i in left else {**m, "sds": [first[j]["sd"] for j in K]} if at_ == "certify" and i in left else m
        b.edit = skip
        yield text, second_list(K, b) == (not left) and [r for _, _, r in net.refused][:1] == ["each signature"] * len(left)
    RULES.add("did in a parcel")
    yield "holder 2 serves a second description among cheaters and refuses the recorded parcels of the first key by their tags", strangers(("one description",)) == ("tag of a parcel", False, True)
    yield "with no did in pads and tags it takes the hidden seed of the first key, and this run ends at the coins", strangers(("one description", "did in a parcel")) == ("each coin opens", True, True)


def strangers(drop):
    """Holder 2 serves a second description, with strangers at the places 1 and 3. They replay the parcels of the first run, and that of holder 1 carries the hidden seed.
    Gives the refusal of the replay, whether this run took the seed, and whether a true run ended well."""
    net = Here(4, drop)
    K, b, kid = born(net, "four", (4, 5), True)
    other, old, seed = {**K, **{i: Online(net, i, True) for i in (1, 3)}}, b.got["deals"], K[2].key_["seeds"][1, 2, 3]
    d = {**K[2].raw, "ek": [other[i].ek for i in K], "vk": [other[i].vk for i in K]}
    [x.describe(desc=d) for x in other.values()]
    replay = Birth(other, on("compare", lambda _, i, m: {**m, "parcels": {j: old[j]["parcels"][2] if j < 4 else y for j, y in m["parcels"].items()},
                                                        "cms": [old[j]["cm"] if j in (1, 3) else y for j, y in enumerate(m["cms"], 1)]}, (2,)))
    replay.go()
    return net.refused[-1][2], seed in replay.o(2)["seeds"].values(), bool(Birth(other).go())


if __name__ == "__main__":
    check.bad = 0
    controls(check, TABLE, IDLE, HONEST, Here)
    forms = ("online", None), ("ahead", "plain"), ("ahead", "coin")
    with Workers(2) as workers:
        got = workers.starmap(full, RUNS + [("ramp", *form, 20, 1, 4, True, loose) for loose in (False, True) for form in forms], 1)
    rate = lambda name: np.exp(-KEYS[name][2]["level"]) * -expm1(-WINDOW)
    for (name, version, form, _, want, _), (n, _) in zip(RUNS, got):
        check("true sizes, %s, %s%s: the stock verifier accepts %d signatures from %d calls; %d of %d attempts lie in the window, model %.1f"
              % (name, version, form and ", " + form or "", n[0], n[1], n[3], n[2], n[2] * rate(name)), n[0] == want)
    mean, var = (sum(n[2] * rate(r[0]) * (1 - p * rate(r[0])) for r, (n, _) in zip(RUNS, got)) for p in (0, 1))
    check("in all %d of %d attempts lie in the window, model %.0f with deviation %.0f" % (inside := sum(n[3] for n, _ in got[:len(RUNS)]), sum(n[2] for n, _ in got[:len(RUNS)]), mean, sqrt(var)), abs(inside - mean) < 3 * sqrt(var))
    lies = got[len(RUNS):]
    check("true sizes, a false score in three forms: %d sign under all rules, with no test that refuses, and %d without (R9)" % (sum(n[0] for n, _ in lies[:3]), sum(n[0] for n, _ in lies[3:])),
          all(tuple(n[:2]) == (0, 1) and quiet for n, quiet in lies[:3]) and all(n[0] for n, _ in lies[3:]))
    for text, ok in scales():
        check(text, ok)
    for text, ok in outside():
        check("outside the model: " + text, ok)
    raise SystemExit(check.bad > 0)
