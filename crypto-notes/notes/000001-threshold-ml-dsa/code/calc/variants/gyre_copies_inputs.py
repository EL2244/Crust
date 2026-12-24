"""Helped Gyre under copies: parties take messages and make the tests of Table H (proofs/resets-moulin-tracked.md, section 4).

Run: python3 gyre_copies_inputs.py   (about half a minute)
Models: helpers, senders, signers, parties of key generation and a user as objects that can be copied, over F_q, with real dealings, digests, seals, echoes, hand-offs and pads,
a check with a fold of 16 chunks, a last fold with random chunks and the degree test, and an ideal KEM.
A nonce has two values of six bits, and a response is the nonce plus a scalar challenge times the key. Key generation runs the same program once.
Not modelled: locks, levels, the test of form, the batch of products, rho, round 3, Test and stock signatures.
A play reads only messages and the state of corrupt parties, and it hits no more parties than the budget of the claim bears.
In the plays on the shape, callers give parties another form or e0 than the record of the user holds, and the budget is read on this record.
Coins lie in F_q, so the plays on the echoes before a coin can try digests until the coin suits them.
A nonce of one weight is a false value: each of its bits adds 4096 to a public constant. Key and challenge of the toy are not small, so the step from such a nonce to s1 runs apart, at full size.
Counts of copies follow the sizes of the toy. The last lines count them for the moves that grow with the program, at the sizes of specs/gyre-helped.md, section 7.
"""
import _fips204 as fips
from _gyre_copies_plays import *


def twice(net, M, h, copies, n, S2=(0, 2), named=None, how=None, **more):
    """One group under two labels. Each set of n senders holds the corrupt helpers and the copied ones. With named signers a good helper joins the first set."""
    hit, good = list(range(h, h + copies)), list(range(h + copies, M))
    named = named and (named, [net.sg[j].nonce(b"draw") for j in named])
    b = Batch(net, named=named, watch=hit)
    if not b.ok:
        return False
    who, need, pad = dict(b.snap["done"]), max(0, n - h - copies), [0, 0] * (how == "repeat")
    A, B = sorted(list(range(h + copies))[:n - need] + good[:need] + pad), sorted(list(range(h + copies))[:n - need] + good[len(good) - need:] + pad)
    nonces = None
    if named:
        A = sorted(A + good[:1])
    if how == "same":
        nonces = named[1]
    if how == "renamed":
        nonces = [net.sg[j].nonce(b"draw") for j in S2]
        who = {j: b.again(j, named=(S2, nonces))[0] for j in hit}
    one = sign(net, b.hand((0, 1), A, nonces=named and named[1], **more))
    if how == "restart":
        net.restart(1)
        nonces = [named[1][0], net.sg[1].nonce(b"new draw")]
    return both(net, one, sign(net, b.hand(S2, B, nonces=nonces, who=who, **more), b"second"))


def handed(M, h, copies, n, form="a", e0=0, **kw): return lambda net: world(net, M, h, 1, form, e0) or twice(net, M, h, copies, n, **kw)


def one_list(net):
    """Form (b), with holder 1 corrupt. One list of nonces serves the named signers 0 and 1, and then the signers 1 and 2."""
    world(net, 7, 2, form="b", bad={0, 1, 8})
    nonces = [net.sg[j].nonce(b"draw") for j in (0, 2)]
    b = Batch(net, named=((0, 1), nonces), watch=range(2, 6))
    one = sign(net, b.hand((0, 1), range(7), nonces=nonces))
    return both(net, one, sign(net, b.hand((1, 2), range(6), nonces=nonces, who=b.snap["done"]), b"second"))


def bare(net):
    """One copy sends toward a set that holds the corrupt signer only."""
    world(net, 7, 2, e0=1)
    b = Batch(net, watch=[2])
    b.hand((0,), range(6), who={**b.snap["done"], **{j: twin(b.p[0]) for j in (3, 4, 5)}})
    if not b.sent[2]:
        return False
    lab = label(net.hrec[0], b.p[0].rid, b.req, b.p[0].void)
    pts = [b.p[0].out[0], b.p[1].out[0], b.sent[2]["vals"][0] + vals(net.sg[0].rec["keys"][2], NC + 1, "hand", 2, 0, lab, 0)]
    return wins(net, mix(lag((1, 2, 3), 0), arr(pts))[:NC], spend(net, b))


def from_share(net, a, b, w, ca, cb):
    """Two messages of signer 1 under one pad give its share, and the share of the corrupt holder 0 gives the key."""
    return a is not None and b is not None and bool((mix(lag((1, 2), 0), arr([net.sg[0].rec["share"], (a - b) * inv((ca - cb) * int(w)) % Q])) == net.key).all())


def signer(net, how, form="a"):
    world(net, 5, 2, form=form)
    S = (1, 2) if how in ("reply", "message") else (0, 1)
    named = (S, [net.sg[j].nonce(b"draw") for j in S]) if form == "b" else None
    b = Batch(net, named=named)
    got = b.hand(S, range(5), nonces=named and named[1])
    if how == "unasked":
        return sign(net, got, approve=False) is not None
    name, t, x = dict(lab=got[0], group=0, lane=0), net.sg[1].rec["t"], twin(net.sg[1])
    x.approved.add(b"approved")
    c = sign(net, got)[0]
    one, E, msg = net.two[1], arr(net.E + 1), b"approved"
    pad = lambda E: -vals(net.sg[0].key(1), NC, "pad", 0, 1, H("reply", H("attempt", got[0], 0, 0, msg), E)) if S[0] == 0 else 0
    if how == "message":
        E, msg = net.E, b"approved by one"
        x.approved.add(msg)
    if how in ("again", "retake"):
        x = net.sg[1]
    if how == "retake":
        if form == "b":
            net.restart(1)
            x = net.sg[1]
            x.approved.add(msg)
        x.take(req=b.req, rid=b.p[0].rid, pub=b.p[0].void, mac=xor_all(b.sent[a]["macs"][1] for a in range(5)))
    if how != "again":
        x.round1(msg=msg, **name)
    two = x.round2(E=E, **name)
    return two is not None and from_share(net, one - pad(net.E), two - pad(E), lag(tuple(j + 1 for j in S), 0)[S.index(1)], c, challenge(t, msg, E))


def unsent(net):
    """Two slots among 11 helpers, with no corrupt holder. Two sets of seven senders share honest helper 6, which refuses the second label on the group.
    Its missing point is one unknown for both slots, and the two slots give two equations."""
    world(net, 11, 2, 2, bad={0, 1})
    b, z = Batch(net), []
    for A, msg in (((0, 1, 6, 7, 8, 9, 10), b"first"), (range(7), b"second")):
        got = b.hand((1, 2), A)
        z.append([sign(net, got, msg, 0, l) for l in (0, 1)])
    if None in z[0] + z[1]:
        return False
    w, (c, d) = [int(lag(tuple(range(1, 8)), x)[6]) for x in slots(2)], ([(z[1][l][k] - z[0][l][k]) % Q for l in (0, 1)] for k in (0, 1))
    return bool(((d[0] * w[1] - d[1] * w[0]) % Q * inv((c[0] * w[1] - c[1] * w[0]) % Q) % Q == net.key).all())


def middle(net):
    """The network puts its own fresh key and ciphertexts on the links between holder 1 and the helpers."""
    world(net, 5, 2, bad={5}, ideal=False)
    dk, ek = net.pair("kem")
    mine = {}

    def change(g, name, inp):
        for a in range(5):
            if name == "link2":
                inp[a]["eks"][6] = ek
            if name == "link3":
                theirs = net.decaps(dk, inp[6]["cts"][a])
                inp[a]["cts"][6], own = net.encaps(g.one[a]["ek"], b"known")
                mine[a] = theirs, own
    g = Keygen(net, change=change, stop="close")
    if not getattr(g, "hand", None):
        return False
    run, rk = g.m[5].run, lambda a, i: g.m[5].rk[a] if i == 0 else H("run", g.m[5].run, a, 6, mine[a], ())
    pts = [g.hand[a][0]["masked"] + mix(lag((1, 2), 0), np.array([vals(rk(a, i), NC, "mask", run, a, i) for i in (0, 1)])) for a in range(5)]
    return bool((lanes(arr(pts), 1)[:, 0] == net.key).all())


def other_link(net, fresh):
    """A copy gets another ciphertext from a corrupt helper, so another run key, with its new nonce in the list or with the old one."""
    world(net, 5, 2, setting="A", ideal=False)
    g = Keygen(net, watch=[4])
    x, c, inp = g.snap["link2"][4], g.m[0], g.inp["link3"][4]
    ct, ss = net.encaps(c.eks[4], b"known")
    mine = x.link3(cts={**inp["cts"], 0: ct}, macs={**inp["macs"], 0: c.mac(4, 0, 4, c.fek, c.eks[4], ct)})
    nonces = [mine if fresh and p == 4 else v for p, v in enumerate(g.inp["named"][4]["nonces"])]
    if x.named(nonces=nonces) is None:
        return False
    new, b = H("run", c.run, 0, 4, (ss, c.got2[4]), ()), g.b
    m = net.opens(x.dealt(**g.inp["dealt"][4]), 4, {0: new, 1: g.m[1].rk[4]})
    if m is None:
        return False
    side = []
    for key in (new, c.rk[4]):      # the streams of the other pairs cancel in the difference
        y = Helper(net, dict(c.eng.rec, me=4, keys={0: key, 1: b"", 2: b"", 3: b""}), True)
        y.begin(c.eng.rid), y.take(1, **b.inp["dealt"][4], R=FRESH + KEPT, C=SHOWS)
        side.append(y)
    e, z, d = side[0].rand - side[1].rand, side[0].cover - side[1].cover, m - b.read(b.out["dealt"][4], 4)
    s = nonce(b, 4, [(int(d[i] + z[i]) - int(e[i]) ** 2) * inv(2 * e[i]) for i in range(BITS)], b.p[0].pub[0])
    return s is not None and bool((s == net.key).all())


def two_keys(net):
    """Helper 4 and holder 1 start a second key generation on their old draws. True if the masked points of step 5 show the difference of the two keys."""
    world(net, 5, 2, ideal=False)
    a = Keygen(net)
    one = net.key
    b = Keygen(net, old=a, again=(4, 6))
    if not (a.ok and b.ok):
        return False
    pts = lambda g: arr([g.m[0].pt, g.m[1].pt, g.hand[4][0]["masked"] + int(lag((1, 2), 0)[0]) * vals(g.m[5].rk[4], NC, "mask", g.m[5].run, 4, 0)])
    return bool((one != net.key).any() and (mix(lag((1, 2, 5), 0), (pts(a) - pts(b)) % Q) == (one - net.key) % Q).all())


def other_t(net, copy):
    """Two corrupt helpers show helper 4, or a copy of it, other points of t under true MACs. True if the copy's message of step 5 is read, or if honest helpers store unequal kid.
    The fit on t stops both, so they work only with the tests on t dropped too."""
    world(net, 5, 2, ideal=False)

    def bent(m, x):
        lists = [(v + 7 * (c < 2)) % Q for c, v in enumerate(x["lists"])]
        return dict(lists=lists, macs={**x["macs"], **{c: m[c].sealmac(c, 4, 1, m[c].dg, lists[c]) for c in (0, 1)}})

    def change(g, name, inp):
        if name == "opened" and not copy:
            inp[4] = bent(g.m, inp[4])
        if name == "close" and not copy:
            [x.update(macs={}) for x in inp]
    g = Keygen(net, change=change, watch=[0, 1, 4], stop="close")
    if not copy:
        return len({x.stored["kid"] for x in g.m[2:5] if hasattr(x, "stored")}) > 1
    out = g.snap["open"][4].opened(**bent(g.snap["open"], g.inp["opened"][4]))
    return out is not None and net.opens(out["hand"], 4, {c: g.m[c].rk[4] for c in (0, 1)}) is not None


def unfit(net):
    """Form (b). The coordinator names the corrupt holder twice. True if the batch passes, so that it has no honest signer."""
    world(net, 5, 2, form="b")
    return Batch(net, named=((0, 0), [net.sg[0].nonce(b"draw")] * 2)).ok


def stalled(net):
    """Form (b), with nobody corrupt. One take with no MAC and a false pub reaches a signer. True if the true hand-off then fails and the signer holds no attempt."""
    world(net, 5, 2, form="b", bad=())
    named = ((0, 1), [net.sg[j].nonce(b"draw") for j in (0, 1)])
    b = Batch(net, named=named)
    net.sg[1].take(req=dict(groups=[0], S=[0, 1], nonces=named[1], senders=list(range(5))), rid=b.p[0].rid, pub=~b.p[0].void, mac=bytes(32))
    return b.hand((0, 1), range(5), nonces=named[1]) is None and not net.sg[1].att


def crossed(net, back=False):
    """Two holders each start twice, and each listed process has talked to the other draw of its peer. With back, each gets its own MAC on the name back."""
    world(net, 5, 2, ideal=False)
    two = {}

    def change(g, name, inp):
        if name == "link2":
            new = {p: Member(net, p, net.lasting[p][0], net.com, False, g.task, net.rng.bytes(32)) for p in (6, 7)}
            one = {p: new[p].link1() for p in new}
            two.update({p: new[p].link2(**inp[p]) for p in new})
            for p, o in ((6, 7), (7, 6)):
                inp[p]["eks"][o], inp[p]["cts"][o] = one[o]["ek"], one[o]["cts"][p]
        if name == "link3":
            for p, o in ((6, 7), (7, 6)):
                inp[p]["cts"][o], inp[p]["macs"][o] = two[o]["cts"][p], two[o]["macs"][p]
        if name == "hold" and back:
            inp[6]["macs"][7], inp[7]["macs"][6] = inp[7]["macs"][6], inp[6]["macs"][7]
    g = Keygen(net, change=change)
    return g.ok and g.m[6].stored["keys"][7] != g.m[7].stored["keys"][6]


def told(net, how):
    """The user's record names form (b), or form (a) with room for one copy. Callers give the helpers, or all parties, form (a) with no room.
    Or the user takes a true key, and all parties then start again on their draws under form (a)."""
    com = world(net, 7, 2, form="a" if how == "e0" else "b", e0=int(how == "e0"), ideal=False)
    lax = {p: dict(form="a", e0=0) for p in range(7 if how == "form" else 10)}
    g = Keygen(net, given=lax if how != "again" else None)
    if not g.ok or User(net, com).accept(reports={i: report(net.sg[i].rec) for i in (1, 2)}) is None:
        return False
    key = net.key
    return (how != "again" or Keygen(net, given=lax, old=g, again=range(10)).ok) and twice(net, 7, 2, 1, 5) and bool((net.key == key).all())


def made(net, how):
    """Key generation beside a lying coordinator and no corrupt party."""
    world(net, 5, 2, e0=3 * (how == "e0"), bad=(), ideal=False)

    def change(g, name, inp):
        for x in inp:
            if how == "t" and name == "opened":
                x["lists"] = [(v + 5) % Q for v in x["lists"]]
            if how == "share" and name == "hold" and x:
                x["rows"][0] = dict(x["rows"][0], masked=(x["rows"][0]["masked"] + 1) % Q)
            if how == "echo" and name == "close":
                x["macs"] = {}
    g = Keygen(net, change=change)
    if not g.ok:
        return False
    false = (mix(lag((1, 2), 0), arr([x.rec["share"] for x in net.sg[:2]])) != net.key).any() or any(x.stored["t"] != mix(A_ROW, net.key) for x in g.m)
    return bool(false) or how == "e0" and Batch(net).hand((0, 1), range(5)) is None


def honest(M, h, k, setting, form, e0):
    def run(net):
        com = world(net, M, h, k, form, e0, setting, (), False)
        g, S = Keygen(net), tuple(range(com["T"]))
        named = (S, [net.sg[j].nonce(b"draw") for j in S]) if form == "b" else None
        b, ok = Batch(net, 2, named), User(net, com).accept(reports={i: report(net.sg[i].rec) for i in S}) == mix(A_ROW, net.key)
        for grp in (0, 1):
            got = b.hand(S, range(M), (grp,), named and named[1])
            ok &= all(wins(net, lanes([x.out[grp][:NC] for x in b.p], k)[:, l], sign(net, got, b"m", grp, l)) for l in range(k))
        return ok and not net.refused
    return run


def P(f, *a, **kw): return lambda net: f(net, *a, **kw)
def cells(f, *a): return [P(f, 5, 2, 1, *a), P(f, 7, 2, 2, *a)]


TABLE = [("groups", "the name hashes the number of groups: the key, among three helpers", [P(groups, 3, 1)]),
         ("own nonce", "the own nonce stands: the key, with no copy", [replayed]),
         ("own digest", "a helper tests its own digest: the key", cells(false_point, False)),
         ("own digest", "the same on the check's dealing: a nonce of one weight passes, with M - 2h copies", cells(false_mask, False)),
         ("list", "the list enters the digest: the key", cells(false_point, True)),
         ("list", "the same on the check's dealing: a nonce of one weight passes, with M - 2h copies", cells(false_mask, True)),
         ("seal round", "rounds are sealed: the key", cells(false_point, True) + cells(false_squares)),
         ("seal fold", "the kept shows of a fold are sealed: the key, with four copies", cells(other_coin)),
         ("direction", "a tag names sender and receiver: the key", cells(false_squares)), ("peers", "a seal reads the tags of all helpers: the key", cells(false_squares, "peers")),
         ("order", "each step comes once: the key, with no copy", cells(false_squares, "again")), ("echo 3", "the last opening waits for the echo: the key, with 39 copies", [last_coin]),
         ("slots enter", "slots enter the digest: the key", cells(false_squares)), ("lists enter", "lists enter the digest: the key, with four copies", cells(other_coin)),
         ("lists enter", "the same at the last opening: a nonce of one weight passes, with no copy", [P(false_show, "each")]),
         ("echo 1", "the echo before the first coin: a false value passes, by tries on the small coin", [first_coin]),
         ("echo 2", "the echo after a fold: a nonce of one weight passes, by tries on the small coin", [fold_coin]),
         ("echo 4", "the last echo: a nonce of one weight passes, with no copy", [P(false_show, "each")]),
         ("own list", "the own list stands: the same", [P(false_show, "zeros")]), ("fit", "lists fit the degree: the same", [P(false_show, "mended")]),
         ("product", "the product is tested: the same", [P(false_show, "plain")]),
         ("count, e0", "the count of senders: the key, with no copy", [handed(9, 2, 0, 5)]), ("e0", "the count holds e0: the key, with one copy", [handed(7, 2, 1, 5, e0=1)]),
         ("e0 formed", "e0 comes from the key: the same", [P(lambda net: world(net, 7, 2, e0=1) or twice(net, 7, 2, 1, 5, e0=0))]),
         ("senders", "each sender stands once: the key, with no copy", [handed(7, 2, 0, 4, how="repeat")]), ("spent", "a sender marks groups: the same", [handed(5, 2, 0, 5)]),
         ("mac", "a signer tests the senders' MAC, on two slots: the same", [unsent]),
         ("signers", "T distinct signers: the key, with one copy", [bare]),
         ("task form", "form (b) takes no task without signers: the key", [handed(7, 2, 4, 6, "b")]),
         ("named set", "it names T distinct holders: a batch passes with no honest signer", [unfit]), ("marks after mac", "marks follow the MAC: a take with no MAC ends the batch", [stalled]),
         ("mac", "a signer tests the senders' MAC: the same", [stalled]),
         ("named in rid", "the name hashes signers and their nonces: the key", [handed(7, 2, 4, 6, "b", named=(0, 1), how="renamed")]),
         ("named signers", "a sender compares the signers: the key", [one_list]),
         ("named nonces", "a sender compares their nonces: the key, after a restart", [handed(7, 2, 4, 6, "b", named=(0, 1), S2=(0, 1), how="restart")]),
         ("group once", "a signer takes a group once: the key", [handed(7, 2, 4, 6, "b", named=(0, 1), S2=(0, 1), how="same")]),
         ("live", "the nonce is live: the key, with no copy", [P(signer, "retake"), P(signer, "retake", "b")]), ("once", "a round is answered once: the same", [P(signer, "again")]),
         ("approval", "round 1 needs the approval: it is answered with none", [P(signer, "unasked")]),
         ("chain message", "pads read the message: the key", [P(signer, "message")]), ("chain reply", "pads read the reply: the key", [P(signer, "reply")]),
         ("link mac", "the MAC on fresh keys: the key", [middle]), ("name", "the name hashes the digests of the links: the difference of two keys", [two_keys]),
         ("name, batch name", "the name and the name of the first batch hash them, both dropped: the key", [P(other_link, True)]),
         ("own link nonce", "the own digest of links stands: the key", [P(other_link, False)]), ("name mac", "the MAC on the name: two holders store unequal pair keys", [crossed]),
         ("name mac direction", "it names sender and receiver: the same", [P(crossed, True)]),
         ("form in name", "the printed name hashes form and e0: the key, after all start again", [P(told, "again")]),
         ("form in name, form in kid", "the printed name and kid hash them, both dropped: the key", [P(told, "form")]), ("report form", "a user compares form and e0: the key", [P(told, "e0")]),
         ("e0 bound", "e0 lies below M - h: a key that never signs is stored", [P(made, "e0")]), ("open macs", "MACs, own point and fit on t: a false t is stored", [P(made, "t")]),
         ("hand mac", "a holder tests the MACs of all helpers: a false share is stored", [P(made, "share")])]
IDLE = [("groups", "the number of groups in the name, among five helpers", [P(groups, 5, 2)]), ("seal dealing", "the seal on the check's dealings", [same_deal]), ("seal open, seal hand", "the seals on t and on step 5", [P(other_link, True), P(other_link, False), middle, P(other_t, True)]),
        ("kid echo", "the echo on kid", [P(made, "echo"), P(other_t, False)]),
        ("batch name", "the nonces in the name of the first batch alone", [P(other_link, True), two_keys]), ("form in kid", "form and e0 in kid alone", [P(told, "form"), P(told, "again")])]
IDLE += [("echo 0", "the echo before the check's dealings", [p for _, _, ps in TABLE for p in ps])]
HONEST = [honest(*a) for a in ((3, 1, 1, "A", "a", 0), (3, 1, 1, "A", "b", 0), (5, 2, 1, "B", "a", 2), (7, 2, 2, "B", "b", 0), (7, 2, 2, "B", "a", 1))]
controls(lambda text, ok: print("ok  " if ok else "FAIL", text), TABLE, IDLE, HONEST, World)


def response(false):
    """Round 2 opens psi = xi + 8 c s1 before Test. One polynomial, with bits of xi on true squares or on squares of one weight. True if psi modulo 4096 gives s1.
    A coordinator that can mend the check also tells the products of the range tests as passing, so all candidates serve."""
    rng = np.random.default_rng(0)
    s1, c, xi = rng.integers(-4, 5, 256), fips.ntt(fips.sample_in_ball(b"c")), 0
    for i in range(23):
        by = pow(4, i, Q) * inv(WEIGHT ** 2) % Q if false else 1
        xi = (xi + arr([(1 + a * inv(root(a * a * by % Q))) * HALF * (1 << i) % Q for a in map(int, rng.integers(1, Q, 256))])) % Q
    psi = (xi + 8 * fips.intt(c * fips.ntt(s1) % Q)) % Q
    y = (psi - HALF * ((1 << 23) - 1 - 23 * WEIGHT) % Q + WEIGHT // 2) % Q % WEIGHT - WEIGHT // 2
    return bool((fips.intt(fips.ntt(y // 8) * arr([inv(x) for x in c]) % Q) == s1 % Q).all())


print("ok  " if response(True) and not response(False) else "FAIL", "full size: one response on a nonce of one weight gives its polynomial of s1, and one on a true nonce does not")

# One group at one slot, in the order of code/gyre-helped/src/circuit.rs. A coin lies in the field of q^16 elements, so each value on it gives 16 equations modulo q.
# A fold does not show its last chunk. A kept square of a trit has three candidates from the opened cube, and that of a character test at most 1,024 from the opened test.
bits, trits, tests, candidates, up = 85334, 5632, 4608, 2842, lambda a, b: -(-a // b)
fresh, kept = bits + trits + tests + candidates, trits + 2 * tests + 2 * candidates
products = bits + 2 * trits + 3 * tests + 3 * candidates + 9 * 1536
print("full size: {:,} products; other first coins give those in 15 of the 16 chunks with {:,} copies".format(products, up(up(products, CHUNKS), 16)))
print("full size: {:,} random sharings; other last coins give all of them with {:,} copies".format(fresh + kept, up(fresh + kept, 16)))
print("full size: among three helpers, a start with three of four groups masks kept squares with the first {:,} draws of the fourth, whose nonce takes {:,}".format(3 * (trits + tests), 23 * 1292))
