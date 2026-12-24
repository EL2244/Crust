"""Helped Nilas: checks that its families of groups hold (C1), and attacks run with a rule dropped and with it in place.

Run: python3 code/calc/run.py variants/nilas_helped_toy.py   (about a minute)

Real: ML-DSA-65 at its true size, seeds, wraps, chains, locks, parts, ledgers, durable counts, vouches and OpenSSL's verifier.
Ideal: pair keys come from a dealer. Draws are rounded normals.
"""
from copy import copy

from _nilas_helped import *

US, UY = (1, 2), (1, 7, 49, 55)
print("(C1) holds, and T of nD:", *(f"{k} {f.c1()} {f.T} of {f.nd};" for k, b in FAMILIES.items() for f in [blocks(*b)]))
print("path and pairs at T = 2, 3, 5, 9, 13:", *(f"{path(t).c1()} {pairs(t, t - 1).c1()};" for t in (2, 3, 5, 9, 13)))
print("control, one group left out: 44 fours", blocks(EIGHT, NINE).without(0).c1(), "| path at 13 with no group of all signers", path(13).without(24).c1())


def start(form, fam, name, n=None, drop=(), bad=(), cheat=None):
    row = Row(form, fam, US, UY, 10, 10 if form == "ahead" else 16, 14800, 48800)
    return Key(List(row, n or fam.nd, drop), tuple(range(fam.nd)), name, bad, cheat)


def tries(f, *a):
    try:
        return f(*a)
    except AssertionError as e:
        return f"refused ({e})"


def often(key, step, n=3):  # an honest session fails now and then, so an attack gets three numbers
    got = any(step(j) for j in range(1, n + 1))
    return f"{got}, approvals {key.approvals}" + f" ({', '.join(sorted(key.why))})" * (not got)


nobody, FIVE, TWO = {i: set() for i in range(25)}, blocks(every(5, 3)), blocks(EIGHT, NINE)
first = lambda key, gs: sum(key.r.piece(key.seeds[g], key.kid, g, 0)[:5] for g in gs)


def apart(drop):  # each honest holder is shown a signer set that leaves it out
    k = start("by request", FIVE, "apart", drop=drop, bad=(1, 2))
    told = {0: ((1, 2, 3), b"m"), 3: ((1, 2, 4), b"m"), 4: ((1, 2, 3), b"m")}
    return often(k, lambda j: k.session(j, b"m", (1, 2, 3), nobody, told))


def short(drop, S):  # the signer set is too small, or names a corrupt place twice
    k = start("by request", FIVE, "short", drop=drop, bad=(1, 2))
    return often(k, lambda j: k.session(j, b"m", S, nobody))


def other_block(drop):  # the one honest signer stands in a block whose seeds are all known
    bad = (5, 6, 7, 8, 9, 10, 11, 12)
    k = start("by request", TWO, "block", drop=drop, bad=bad)
    return often(k, lambda j: k.session(j, b"m", bad + (13,), nobody))


def holder_approves(drop):  # a holder binds one message in its run and sends parts on another with no run
    k, S = start("by request", FIVE, "outside", drop=drop, bad=(1, 2)), (1, 2, 3)
    total, both = k.total(1), {b"one", b"two"}
    sd = G("sum", k.kid, 1, total.tobytes())
    locks = {i: k.runs[i].reveal(1, S, total, m, message_rep(k.pk, m), both) for i, m in ((0, b"two"), (4, b"two"), (3, b"one"))}
    locks[3] = k.l.approve(3, k.D, b"terms", k.us, k.dgs, k.pk, 1, S, sd, b"two", both)
    links = k.links(1, locks, {0: (S, k.runs[0].v)})
    for i in (0, 3, 4):
        k.runs[i].answer(1, links)
    return len({k.runs[i].c.tobytes() for i in (0, 3, 4)}) > 1


def twice(drop):  # a signer that is also a speaker is shown another message than the rest
    k = start("by request", FIVE, "twice", drop=drop, bad=(1, 2))
    k.session(1, b"two", (1, 2, 3), {3: {b"one"}, 0: set(), 4: set()}, {3: ((1, 2, 3), b"one")})
    return len({k.runs[i].c.tobytes() for i in k.answers}) > 1 or f"False ({', '.join(sorted(k.why))})"


def cancel(drop, repeat=False):  # the helper opens first, and the honest signer gets a sum that cancels all pieces
    mine = np.rint(rng(G("mine")).normal(0, 4, (11, 256))).astype(np.int64)
    def cheat(k, early):
        r, seeds = k.r, k.runs[2].sd  # the corrupt signer holds the seed of the group of both signers
        pads = [k.bodies[0] - r.pack(2, 0, r.images({2: seeds[2]}, k.kid, 0)[0], Q), r.pad(k.kid, 1, 1, early[1][0])[1], r.pad(k.kid, 2, 2, k.runs[2].op)[1]]
        return (r.image(mine) + r.unpack(pads, 6, Q)) % Q
    if repeat:  # the source of place 0 repeats: it helped on an earlier key, where it sent link L as its anchor
        old = Key(List(Row("ahead", path(2), US, UY, 10, 10, 14800, 48800), 3, drop), (1, 0, 2), "earlier", same=(0,))
        k = Key(old.l, (0, 1, 2), "cancel", (2,), ({1}, cheat), (0,), {0: old.us[1]})
    else:
        k = start("ahead", path(2), "cancel", drop=drop, bad=(2,), cheat=({1}, cheat))
    return forge(k.r, k.pk, mine[:5])


def returned(drop):  # the honest holders bind a message as helpers, another is approved at the next number, and they return to the earlier state
    k, S = start("by request", FIVE, "return", n=6, drop=drop, bad=(1, 2)), (1, 2, 5)
    total = k.total(1)
    for i in (0, 3, 4):
        k.runs[i].reveal(1, S, total, b"m", message_rep(k.pk, b"m"), set())
    saved = {i: copy(k.runs[i]) for i in (0, 3, 4)}
    k.session(2, b"harmless", S, {i: {b"harmless"} for i in range(6)})
    links = [k.l.down(k.D[x], k.runs[0].top[x][1], 2, 1) for x in k.f.X]  # these links 2 passed in the open
    k.runs.update(saved)
    k.why = set()
    return k.close(1, b"m", S, total, links) or f"False ({', '.join(sorted(k.why))})"


def two_voices(drop):  # the request asks two signers to answer for the group of all signers, on two messages
    k = start("ahead", path(3), "voices", drop=drop, bad=(1, 3))
    both = {i: {b"one", b"two"} for i in range(5)}
    k.session(1, b"one", app=both, told={2: (k.signers, b"two")}, asked={0: [0, 4], 2: [1, 2, 4]})
    rest = lambda i, gs: unrice(k.answers[i], 10) - sum(k.r.replies({g: k.seeds[g] for g in gs}, k.kid, 1, k.runs[i].c))
    inv = np.array([pow(int(x), -1, Q) for x in ntt(k.runs[0].c - k.runs[2].c)])
    piece = centre(intt(ntt(rest(0, [0]) - rest(2, [1, 2])) * inv % Q))
    return forge(k.r, k.pk, first(k, k.seeds) + piece)


def pair_voices(drop):  # the request asks both members of the hidden pair to answer for it, and the helper is handed the mu of another message
    k = start("ahead", path(2), "pair", drop=drop, bad=(2,))
    k.runs[1].finish(k.ops, k.first)
    total, mus = k.total(1), [message_rep(k.pk, m) for m in (b"one", b"two")]
    lock = k.runs[0].reveal(1, k.signers, total, b"one", None, {b"one"})
    k.runs[1].reveal(1, k.signers, total, None, mus[1], set())
    links = k.links(1, {0: lock}, {0: (k.signers, None)})
    z = [unrice(k.runs[i].answer(1, links, [0]), 10) for i in (0, 1)]
    c = [k.r.pick(k.kid, 1, k.l.view(k.kid, 1, k.signers, mu, G("sum", k.kid, 1, total.tobytes())), links, total, mu)[3] for mu in mus]
    inv = np.array([pow(int(x), -1, Q) for x in ntt(c[0] - c[1])])
    return forge(k.r, k.pk, first(k, k.seeds) + centre(intt(ntt(z[0] - z[1]) * inv % Q)))


def helpers_forge(fam):
    k = start("ahead", fam, "helpers", bad=(1, 3))
    return forge(k.r, k.pk, first(k, k.seeds))


print("\nattack: rule dropped | rule kept")
print("the view omits S, and each honest holder is told that it helps:", apart(("S",)), "|", apart(()))
print("S has f places:", short(("fit",), (1, 2)), "|", short((), (1, 2)))
print("S repeats a place:", short(("fit",), (1, 2, 2)), "|", short((), (1, 2, 2)))
print("by request, parts from speakers only:", other_block(("signers",)), "|", other_block(()))
print("a holder runs Approve, two challenges on one nonce:", holder_approves(("outside",)), "|", tries(holder_approves, ()))
print("a part counts twice in a lock, two challenges on one nonce:", twice(("once",)), "|", twice(()))
print("ahead, no part from the helper at number 0, a forgery:", cancel(("helper",)), "|", tries(cancel, ()))
print("ahead, a witness takes its own link from memory, a forgery:", cancel(("own",)), "|", tries(cancel, ()))
print("Answer reads no count, three returns, a signature that nobody approved:", returned(("count",)), "|", returned(()))
print("the count lies under the anchor, one repeat of a source, a forgery:", cancel(("role",), True), "|", tries(cancel, (), True))
print("ahead, the request picks who answers, both members of a pair, a forgery:", pair_voices(("voice",)), "|", tries(pair_voices, ()))
print("ahead, the request picks who answers, two signers for the group of all signers, a forgery:", two_voices(("voice",)), "|", two_voices(()))
print("a path with no group of all signers, the helpers forge:", helpers_forge(path(3).without(4)), "|", helpers_forge(path(3)))
