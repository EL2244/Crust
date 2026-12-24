"""A model of Frazil for large groups with few signers (proofs/tables-large-alone.md) at full size, under a stock verifier.

Run:  python3 tables_few_toy.py   (about five minutes)

Runs, key generation and batches are ideal: batches run on values, and their outputs and the key are dealt as points. All other steps are messages between
parties, which make the tests of Tables A to C. Floats stand for exact Gaussians and SHAKE256 for F and Hash. A net names the rules that are dropped.
Plays take kits whose coin makes a pass or a refusal all but sure, and a right guess is taken from the hidden value.
"""
from time import time

from _tables_few_parties import *


def sign(name, s, S, L, k, total, length=1, per=1, pipe=False, early=True, wires=1, groups=1, quiet=False):
    n, D, t0 = Box(ok=0, lists=0, tests=0, odd=0, rounds=0, again=0), None, time()
    seen, tested, free = set(), set(), ([], [])
    while n.ok < total:
        pos, kits = [], list(free[1])
        for a in sorted(free[0], key=lambda a: (D.hid,) + a not in seen):
            x = next((x for x in kits if x[1] == a[1]), None)
            if x and len(pos) < length:
                pos.append(a + x); kits.remove(x)
        if len(pos) < min(length, 2) or D.coin == 40:
            D = s.pool(S, s.attempts(L, k, groups), s.kits(L, k, ["." * k] * wires), range(groups), range(wires), coins=40)
            free = [(g, t) for g in range(groups) for t in range(k)], [(x, t) for x in range(wires) for t in range(k)]
            continue
        x = play(s, D, b"message %d" % n.ok, pos, per=per, pipe=pipe, early=early)
        back = pos[x.claim[0] + 1:] if x.claim and s.p.chain else []
        free = [a for a in free[0] if a not in [y[:2] for y in pos if y not in back]], [a for a in free[1] if a not in [y[2:] for i, y in enumerate(pos) if y not in back or i in x.W]]
        n.lists += 1; n.rounds += x.rounds; n.ok += bool(x.sig); n.odd += x.sig is False
        for i in x.W:
            T_, b, rho = s.exact(x, i)
            n.odd += s.p.W.trace(x.W[i]) != (T_ + rho) % 2 ** 64
            n.again += (D.hid,) + pos[i][:2] in seen
            seen.add((D.hid,) + pos[i][:2])
        for i in x.b:
            n.tests += 1; n.odd += x.b[i] != s.exact(x, i)[1] or x.b[i] != (i in x.z) or (D.hid,) + pos[i][:2] in tested
            tested.add((D.hid,) + pos[i][:2])
        want = {("a",) + a for a in free[0]} | {("k",) + a for a in free[1]}      # no tested attempt and no masked kit
        n.odd += sum({y for y, m in s.sign[j].pools[D.hid].mark.items() if m == "free" and y[0] != "c"} != want for j in S)
    n.odd += len(s.net.refused)
    if not quiet:
        check("%s: %d of %d verify; %d lists, %d tests, %d against the verdict or the marks or refused, %d Masks on an attempt that an earlier coin had masked; rounds %.2f, a signer sends %.1f kB" % (
            name, n.ok, total, n.lists, n.tests, n.odd, n.again, n.rounds / total, s.sign[S[0]].sent / total / 1e3), not n.odd)
        print("      (%.0f s)" % (time() - t0), file=sys.stderr)
    return not n.odd


print("1. Signatures")
N25 = lambda seed, T=9, **k: World(Stage(seed), 25, 8, T, 5, {(25, 5): (13, 19, 12)}, key=seed, turns=True, **k)
N13 = lambda seed, T=5, panels={(13, 3): (8, 11, 12)}, **k: World(Stage(seed), 13, 4, T, 8, panels, key=seed, turns=True, **k)
if "--moves" not in sys.argv:
    sign("inside, 9 of 25, one position, early", N25(1, chain=False), range(3, 12), range(25), 5, 15)
    sign("inside, 9 of 25, a pipeline on lists of four, late", N25(2), range(16, 25), range(25), 5, 20, 4, 1, True, False, 4, 2)
    sign("inside, 5 of 13, two positions a step, early", N13(3), [0, 2, 4, 6, 8], range(13), 3, 30, 4, 2, False, True, 5, 3)
    sign("the same under rule (S)", N13(1, form="S"), [0, 2, 4, 6, 8], range(13), 3, 10, 4, 2, False, True, 5, 3)
    sign("inside, 5 of 13, eleven prepare and two signers do not, one position, late", N13(1, panels={(11, 2): (7, 11, 12)}, chain=False), [0, 1, 5, 11, 12], range(11), 2, 25, early=False)
    sign("outside, 3 signers, 13 helpers, a pipeline, early", N13(2, 3, outside=5), [0, 2, 4], range(13), 3, 30, 4, 1, True, True, 6, 3)
    sign("the same under rules (S) and (R)", N13(3, 3, outside=5, form="R"), [0, 2, 4], range(13), 3, 10, 4, 1, True, True, 6, 3)
    sign("outside, 17 signers, 25 helpers, one position a step, late", N25(3, 17, outside=20), range(2, 19), range(25), 5, 12, 4, 1, False, False, 1)
    sign("inside, 34 of 100, a pipeline, late", World(Stage(1), 100, 33, 34, 8, {(100, 17): (50, 68, 13)}, key=1, turns=True), range(60, 94), range(100), 17, 8, 4, 1, True, False, 2)

# ---- plays at 5 of 13: signers 0, 2, 4 and 6 cheat and are the corrupt helpers, and 8 is honest
S5, C, HON, ALL, ONE = (0, 2, 4, 6, 8), [0, 2, 4, 6], [1, 3, 5, 7, 8, 9, 10], range(13), [(0, 0, 0, 0)]
big = lambda net, **k: World(net, 13, 4, 5, 8, {(13, 3): (8, 11, 12)}, cheats=C, **k)


def world(net, kinds, groups=1, bend=None, **k):
    s = big(net, **k)
    s.A, s.B = s.attempts(ALL, 3, groups), s.kits(ALL, 3, kinds, bend=bend)
    return s, s.pool(S5, s.A, s.B, range(groups), range(len(kinds)))


cheats = lambda y: [l for l, x in y.who.items() if x.corrupt]
cells = lambda s, n: limbs(ints(s.p.W.embed([1] + [0] * (s.p.w - 1))) * (n << 57))
lower = lambda n=40: lambda W, y, i: cut(sub(W, cells(y.s, n)), y.s.p.n)
own_xi = lambda v, y: {**v, **{l: y.own(l, "xi", y.now[0]) for l in cheats(y)}}
own_k = lambda v, y, i: np.array([[y.own(l, "sigma" + b, i) if l in cheats(y) else x[r] for r, l in enumerate(y.D.S)] for b, x in zip("01"[not y.s.p.chain:], v)])
opens = lambda y: any(not y.s.exact(y, i)[1] for i in y.z)      # a refused response has opened
false = lambda s, D, n=40, pos=ONE, **adv: play(s, D, b"m", pos, dict(dict(W=lower(n), xi=own_xi, sums=own_k), **adv))
is_key = lambda s, z, c, kid=None: (centre(divide(z % q, c), q) == s.secret[kid or s.kid].s[:1280]).all()
key_from = lambda s, a, b: a is not None and b is not None and (a[1] != b[1]).any() and is_key(s, a[0] - b[0], a[1] - b[1])
seen = lambda y: (ints(cut(add(y.part, *(y.who[l].full for l in C)), y.s.p.n)) >> 63 - y.s.p.g) + ints(y.out[8]["ring"])      # the digits of each sum, with the cheaters' terms whole
rise = lambda s, x: (x + 1 >> s.p.g) % 2 ** (s.p.more + 1)
twice = lambda x, i, y, k=0: i in x.W and k in y.W and (x.s.p.W.trace(x.W[i]) - x.s.p.W.trace(y.W[k]) - x.s.exact(x, i)[0] + y.s.exact(y, k)[0]) % 2 ** 64 == 0      # T'(c) - T'(c') shows
plain = lambda **adv: lambda net: opens(false(*world(net, ["rrr"]), **adv))
factor = lambda v, y: {**own_xi(v, y), 8: limbs((rise(y.s, seen(y)[4] - seen(y)[0]) + ints(y.own(0, "xi", 0))) % 2 ** (y.s.p.more + 1))}


def factor_k(v, y, i):
    out = own_k(v, y, i)
    out[1][4] = v[1][4] ^ v[1][0] ^ out[1][0]
    return out


def narrow(net):
    """A profile with s = 0. An error in digit 62, and 256 guesses of the lowest digit of the honest key, each tested on the accept key of a cheater."""
    s, D = world(net, ["rrr"], more=0)
    def xi(v, y):
        v = own_xi(v, y)
        open_ = lambda j, k: y.out[j]["bodies"][0] ^ raw(len(y.out[j]["bodies"][0]), "body", y.d, 0, j, H("step", y.before[j], y.d, k))
        rest = xor([open_(l, v[l])[:-16] for l in C]).reshape(2, 5, -1)[1, 0] ^ D.o.k_terms(y.pos[0], y.es[0][1], "1")[0]
        for g in range(256):
            k = limbs((ints(v[8]) & ~1) + np.array([g >> i & 1 for i in range(8)], object))
            if (open_(8, k)[:-16].reshape(2, 5, -1)[1, 0] ^ rest == y.own(0, "sigma1", 0)).all(): return {**v, 8: k}
        return v
    return opens(false(s, D, 32, xi=xi))


def lasting(net):
    """Digit by digit on values: each test stands for one kit, on which four cheaters see the digits of beta w from 63 on."""
    s, D = world(net, ["rrr"])
    got, n = np.zeros(8, object), 0
    dealt = [x.lv[t, 0] for x in s.B.items + s.kits(ALL, 3, ["..."] * 5).items for t in range(3)]      # tests take these 18 keys in turn
    for t in range(44):
        at = min(63, 103 - t)
        for g in range(256):
            lam, x = dealt[n % len(dealt)], got + (np.array([g >> i & 1 for i in range(8)], object) << t)
            n += 1
            if not (ints(s.p.W.by(limbs((ints(lam) - x) << at), s.rand((4,), s.p.n))) >> at + t & 1).any():
                got = x
                break
    lasting.kits.append(n)
    return opens(false(s, D, e=lambda e, y, i: (cut(sub(e[0], s.p.W.mul(limbs(got), cells(s, 40))), s.p.n), e[1])))


def reads(net):
    s, D = world(net, ["rrr"])
    xs = [play(s, D, b"m", [(0, t, 0, t)], dict(W=lower(c))) for t, c in ((0, 40), (1, -40), (2, 40))]
    return all(x.e[0][1].any() == s.B.items[0].b[t][first(s.p.W.trace(x.Ws[0]))] for t, x in enumerate(xs))


def misfit(name):
    """Offsets 2^64 o(a) at seven honest helpers, so that a product at slot 0 gains 2^64 times the other factor at slot 1."""
    def bend(s, b):
        p, x = s.p, b.items[0].p
        off = {a: limbs(ints(p.W.mul(p.wt(HON, 3)[1, i], winv(p.wt(ALL, 3)[0, a], p.W.taps))) << 64) for i, a in enumerate(HON)}
        for a in HON: x[name][a, 0] = cut(add(x[name][a, 0], off[a]), p.n)
        s.lin = cut(add(*(p.W.mul(p.wt(range(7), 3)[0, a], off[a]) for a in HON if a < 7)), p.n)      # the offset in the row of the wire itself
        return s.fits(b, [x[k] for k in ("rho", "lam", "a", "beta")])
    return bend


def bent_key(net):
    """A guess of eight parities of a form in Gamma is tested, once right and once wrong."""
    def one(right):
        s, D = world(net, ["ppp"], bend=misfit("lam"))
        first_, v, got = play(s, D, b"a", [(0, 1, 0, 1)]), 1 + (G64 & -G64).bit_length() - 1, []
        def e(e, y, i):
            eta = limbs(((y.picks[0][4] - first_.picks[0][4]) // 2).reshape(-1, 8))
            t = (ints(s.p.W.dot(eta, s.B.Gv)) + (not right) * np.eye(8, dtype=int)[net.seed % 8]) % 2      # the guess, which the toy takes from the key
            return cut(add(e[0], s.p.W.mul(y.Ws[0], s.lin), limbs(-(ints(first_.W[0]) + (t << v)) << 64)), s.p.n), e[1]
        def xi(x, y):
            got.append(not any(((rise(s, seen(y)[r]) - ints(y.own(l, "xi", 0))) % 2 ** (v + 2)).any() for r, l in enumerate(C)))
            return x
        play(s, D, b"b", ONE, dict(e=e, xi=xi))
        return got[0]
    return one(True) and not one(False)


def bent_factor(net):
    """The sum for a cheater shows the screen of slot 1 modulo 2^40, and then the key there."""
    s, D = world(net, ["ppr"], bend=misfit("beta"))
    got = []
    def xi(x, y):
        t = (ints(cut(sub(add(y.part, *(y.who[l].full for l in C))[0], s.p.W.mul(y.es[0][0], s.lin)), s.p.n)) >> 63 - s.p.g) + ints(y.out[8]["ring"])[0]
        got.append((rise(s, t) - ints(y.own(0, "xi", 0))) % 2 ** 41 >> 1)
        return x
    play(s, D, b"a", ONE, dict(xi=xi))
    x = play(s, D, b"b", [(0, 1, 0, 1)], dict(W=lambda W, y, i: cut(sub(W, limbs([1] + [0] * 7)), s.p.n)))
    return ((ints(x.e[0][0]) + got[0] - ints(s.B.items[0].lv[1, 0])) % 2 ** 40 == 0).all()


def false_open(net):
    """A false e'* on a true D, on a kit that refuses and on one that passes. The two sums for a cheater leave one value of lambda' for each verdict."""
    s, D = world(net, ["rpr"])
    K, eps, got = s.p.W, s.krand(()), []
    def sums(v, y, i):
        own = own_k(v, y, i)
        x, z, t = v[0][0] ^ own[0][0], v[1][0] ^ own[1][0], eps ^ s.B.items[0].l2[y.pos[0][3], 0]
        got.append(x.any() and z.any() and any((K.kmul(a, t) == K.kmul(b, eps)).all() for a, b in ((x, z), (z, x))))
        false_open.keys.append(any((v[b][4] == y.own(8, "sigma%d" % b, i)).all() for b in (0, 1)))
        return own
    for t in (0, 1):
        y = play(s, D, b"m%d" % t, [(0, t, 0, t)], dict(e=lambda e, y, i: (e[0], e[1] ^ eps), sums=sums))
        false_open.keys[-1] |= 0 in y.z
    return len(got) == 2 and all(got)


def forge(y, seeds, fixed=None, extra=False, last=False):
    """New seeds at the first place, at the last place or behind it, until six bits of the challenge are zero. Gives the seeds and the field root."""
    D = y.D
    while True:
        x = seeds[:len(seeds) - last] + [y.s.rng.bytes(32)] if extra or last else [y.s.rng.bytes(32)] + seeds[1:]
        cms = [commit(D.kid, j, salt, y.i, e) for j, salt, e in zip(D.S, D.req["salts"], x)]
        root = cms if y.s.p.form == "R" else root_of(D.hid, y.i, cms)
        c = y.pick(x, y.first(fixed or root), 0)
        if c and c[2][0] % 64 == 0: return x, root


def ahead(known=None):
    """Hooks that fix all seeds before the list, with the honest seed false or known."""
    def root(v, y):
        y.kept = forge(y, [y.s.rng.bytes(32) for _ in y.D.S[:-1]] + [known or y.s.rng.bytes(32)])
        return y.kept[1]
    return dict(root=root, seeds=lambda v, y: (y.kept[0], {}))


late = lambda **k: dict(seeds=lambda v, y: (lambda x: (x[0], {} if y.s.p.form == "R" else dict(root=x[1])))(forge(y, v[0], y.root, **k)))      # after the honest seed has left
at_own = lambda: dict(seeds=lambda v, y: (forge(y, v[0], y.root, last=True)[0], {}))      # a string at the honest place, after all seeds have shown
chosen = lambda y: 0 in y.z and y.picks[0][2][0] % 64 == 0      # a release under six chosen bits of the challenge
pick_by = lambda adv, **k: lambda net: chosen(play(*world(net, ["ppp"], **k), b"m", ONE, adv()))


def false_entry(net):
    """Under (R), made-up commitments at all places. The reply holds the true string of the honest signer, so no later test refuses."""
    y = play(*world(net, ["ppp"], form="R"), b"m", ONE, dict(ahead(), seeds=lambda v, y: (y.kept[0][:-1] + v[0][-1:], {})))
    false_entry.signed.append(0 in y.z)
    return chosen(y)


def masked(net):
    s, D = world(net, ["ppp"])
    return twice(play(s, D, b"a", [(0, 0, 0, 0), (0, 1, 0, 1)], per=2), 1, play(s, D, b"b", [(0, 1, 0, 1)]))


def resumed(net):
    """A showing frees the second position. It is listed again, and while the new list is open the old one is asked for its Mask there."""
    s, D = world(net, ["ppp"])
    x, y = play(s, D, b"a", [(0, 0, 0, 0), (0, 1, 0, 1)]), play(s, D, b"b", [(0, 1, 0, 1)], end=False)
    assert 0 in x.z and 0 in y.W
    x.round({}, {}, 1)
    return twice(x, 1, y)


def once(net):
    s, D = world(net, ["ppp"], 2)
    x = play(s, D, b"a", ONE)
    return twice(x, 0, play(s, s.pool(S5, s.attempts(ALL, 3, 1), s.B, [0], [0]), b"b", ONE))


def cut_hand(net):
    """Honest helpers restart between the send of Hand and the erasure, and are asked for the same wire again. The signers stand outside, and 4 is honest."""
    s = big(net, outside=5, bad=range(4))
    A, B = s.attempts(ALL, 3, 1), s.kits(ALL, 3, ["ppp"])
    for h in s.hold: h.cut = not h.corrupt
    x = play(s, s.pool(range(5), A, B, [0], [0]), b"a", ONE)
    return twice(x, 0, play(s, s.pool(range(5), s.attempts(ALL, 3, 1), B, [0], [0]), b"b", ONE))


def second(net): return opens(play(*world(net, ["rrr"]), b"m", [(0, 0, 0, 0), (0, 1, 0, 1)], dict(W=lambda W, y, i: lower(40 * i)(W, y, i), xi=own_xi, sums=own_k)))


def masks(s, D, msg, pos):
    y = Play(s, D, msg, pos)
    y.coin()
    must(y.live and y.round({}, {}, len(pos)))
    return y


def split(net):
    """Honest helpers are split over two hand-offs of the same items, whose senders take different turns. The signers stand outside, and 4 is honest."""
    s, logs = big(net, outside=5, bad=range(4), turns=True), []
    A, B = s.attempts(ALL, 3, 1), s.kits(ALL, 3, ["ppp"])
    for turn in (0, 7):
        D = s.turned(turn, range(5), A, B, [0], [0])
        must(s.hand(D, set(s.p.senders(D.req, D.hid, "U") + C)) and s.take(D))
        logs.append(masks(s, D, b"m", ONE))
    return twice(logs[0], 0, logs[1])


def relist(kinds, **adv):
    def run(net):
        s, D = world(net, [kinds, "ppp"])
        x, y = play(s, D, b"a", [(0, 0, 0, 0), (0, 1, 0, 1)], adv, per=2), play(s, D, b"b", [(0, 1, 1, 1)])
        return (1 in x.b and 0 in y.b) if "order" in adv else key_from(s, x.z.get(1), y.z.get(0))
    return run


def recoin(net):
    s, D = world(net, ["ppp", "ppp"])
    x = play(s, D, b"a", [(0, 0, 0, 0), (0, 1, 0, 1)], {"go on": 1, "recoin": 1})
    return key_from(s, x.z.get(1), play(s, D, b"b", [(0, 1, 1, 1)]).z.get(0))


def label(a, b, want):
    def run(net):
        s, D = world(net, ["...", "..."])
        return (cut(sub(D.o.share(*a, 0)[0], D.o.share(*b, 0)[0]), s.p.n) == cut(sub(*want(s)), s.p.n)).all()
    return run


three = lambda net: World(net, 3, 1, 2, 5, {(3, 1): (2, 3, 13)}, cheats=[0], turns=True)


def likeliest(s, item, part, cheats, sets, d, V, top=31):
    """d sums the terms of honest makers on one slot, where maker a weighs over sets[a], under noise of variance V. Gives how many of the first 180 places of x_1 or x_2 the likeliest values read."""
    p, T, lo = s.p, s.p.R.taps, 427 * part
    xs = np.array(np.meshgrid(*[np.arange(-top, top + 1)] * 3)).reshape(3, -1).T
    g = {a: weights(p.R.at([0] + [p.top + c for c in cheats]), p.R.at([p.top + a]), T)[0] for a in sets}      # the point of a from the slot and the points of the cheaters
    L = [sum(mul(p.wt(R, 1)[0, R.index(a), :, 0] * U((CON.k1, CON.k2)[part]), g[a][n], T) for a, R in sets.items()) for n in range(1 + len(cheats))]
    base, prior, right = ((1 + part) * xs).astype(U) @ np.array([mul(L[0], v, T) @ p.R.OUT for v in p.R.IN]), np.log(CON.tab[part].p + 1e-300)[xs + 31].sum(1), 0
    for i in range(60):
        at = (base + sum(mul(L[1 + n], item.p["px"][c][lo + i], T) for n, c in enumerate(cheats)) @ p.R.OUT & U(2 ** 17 - 1)).astype(I)
        best = xs[np.argmax(prior - (centre(d[3 * i:3 * i + 3] - (q * at >> 17), q) ** 2).sum(1) / (2 * V))]
        right += (best == item.x[0][1280 * part + 3 * i:][:3]).sum()
    return int(right)


def digits(net):
    """Three helpers, one corrupt. The digits of an honest maker outside R_1 are read by the likeliest values on 60 wires."""
    s = three(net)
    p, A = s.p, s.attempts(range(3), 1, 1)
    D = s.pool([0, 1], A, s.kits(range(3), 1, ["."]), [0], [0])
    R2 = p.makers(D.req, 0, 0)[1]
    c, a = R2[0], R2[2]
    d = ((2 * D.out[a]["digits"][0, 0] + 1) * q >> 14) + qstream(pair_of(s, c, ("holder", a)), ("commit", D.hid, 0, 0), 1536) * has(net, "pads R2")
    digits.got.append(likeliest(s, A.items[0], 1, [c], {a: R2}, d, p.widths(D.req)[1]))
    return digits.got[-1] > 150


def pair_of(s, c, line, role="holder", kid=None):
    """A layer key with a cheater at one end."""
    x = (s.hold if role == "holder" else s.sign)[c]
    assert x.corrupt
    K = x.keys[kid or s.kid if role == "holder" else s.names[kid or s.kid, c]]
    return x.pair(K, s.runs, K.me, line)


def own_hand(net, n=32):
    """Three holders, 0 corrupt. Holder 2 hands and 1 takes, then 1 hands the same items under another name and 2 takes. The differences of W give Gamma."""
    s, L, got, every = three(net), [0, 1, 2], [], list(range(n))
    p, A, B = s.p, s.attempts(L, 1, n), s.kits(L, 1, ["."] * n)
    for taker, hander, turn in ((1, 2, 2), (2, 1, 0)):
        D = s.turned(turn, [0, taker], A, B, every, every, [(i, i) for i in every])
        must(s.hand(D, (0, hander)) and s.take(D))
        ys = [masks(s, D, b"m %d %d" % (taker, lo), [(g, 0, g, 0) for g in range(lo, lo + 8)]) for lo in range(0, n, 8)]
        got.append({y.pos[k][0]: (y.W[k], y.picks[k][4]) for y in ys for k in range(8)})
    v, nk, eye, a = (G64 & -G64).bit_length() - 1, -(-128 // p.w), limbs(np.eye(p.w, dtype=int)), []
    mod = 2 ** (46 - v)
    for g in every:      # modulo 2^47 the difference reads Gamma-hat only
        d = np.array([int(x) // 2 for x in got[0][g][1] - got[1][g][1]] + [0] * (-128 % p.w), object).reshape(-1, p.w)
        M = np.array([ints(p.W.mul(limbs(d[k]), eye[b])) for k in range(nk) for b in range(p.w)], object).T
        t = (ints(cut(sub(got[0][g][0], got[1][g][0]), 47)) >> v + 1) * pow(G64 >> v, -1, 2 ** 64)
        a += [list(r % mod) + [x % mod] for r, x in zip(M, t)]
    for c in range(nk * p.w):
        at = must(next((r for r in range(c, len(a)) if a[r][c] & 1), None))
        a[c], a[at] = a[at], a[c]
        a[c] = [x * pow(a[c][c], -1, mod) % mod for x in a[c]]
        a = [r if i == c or not r[c] else [(x - r[c] * z) % mod for x, z in zip(r, a[c])] for i, r in enumerate(a)]
    gam = np.array([p.W.coords(limbs(r)) % mod for r in np.array([r[-1] for r in a[:nk * p.w]], object).reshape(nk, p.w)], object).ravel()[:128]
    return (gam == np.array(s.secret[s.kid].gam, object) % mod).all()


def factor_out(s, P, known):
    """P[a][k] = mu(a) V_k(a) at all points and known[c][k] = V_k(c) on C. Gives the slots of V_0, V_1, V_2 and the points of V_0, by one system over the ring."""
    n, W, hon, zero, a = s.p.n1, s.p.W, [x for x in ALL if x not in C], np.zeros((8, 2), U), []
    wt = wweights(W.at(list(range(3)) + [s.p.top + c for c in C]), W.at([s.p.top + x for x in ALL]), W.taps)
    base = {(x, k): cut(add(*(W.mul(wt[x, 3 + i], known[c][k]) for i, c in enumerate(C))), n) for x in hon for k in range(3)}
    for x in hon:
        for k, l in ((0, 1), (0, 2), (1, 2)):
            r = [zero] * 9
            for t in range(3): r[3 * l + t], r[3 * k + t] = cut(W.mul(P[x][k], wt[x, t]), n), cut(sub(zero, W.mul(P[x][l], wt[x, t])), n)
            a.append(r + [cut(sub(W.mul(P[x][l], base[x, k]), W.mul(P[x][k], base[x, l])), n)])
    for c in range(9):
        at = must(next((r for r in range(c, len(a)) if (a[r][c][:, 0] & U(1)).any()), None))
        a[c], a[at] = a[at], a[c]
        a[c] = [cut(W.mul(winv(a[c][c], W.taps), x), n) for x in a[c]]
        a = [r if i == c else [cut(sub(x, W.mul(r[c], z)), n) for x, z in zip(r, a[c])] for i, r in enumerate(a)]
    return [r[-1] for r in a[:9]], {x: cut(add(base[x, 0], *(W.mul(wt[x, t], a[t][-1]) for t in range(3))), n) for x in hon}


def no_group(net):
    """Two groups on one wire of kits give lambda modulo 2^57."""
    s, D = world(net, ["rrr", "rrr"], 2)
    n, W = s.p.n1, s.p.W
    P = {a: cut(sub(D.rows["lU", (0, 0)][a], D.rows["lU", (1, 0)][a]), n) for a in ALL}
    r = factor_out(s, P, {c: cut(sub(s.A.items[0].p["U"][c], s.A.items[1].p["U"][c]), n) for c in C})
    hon = [a for a, v in r[1].items() if (v[:, 0] & U(1)).any()][:3]
    lam = [cut(W.mul(P[a][0], winv(r[1][a], W.taps)), n) for a in hon] + [cut(s.B.items[0].p["lam"][c][0], n) for c in C]
    got = cut(wapply(wweights(W.at([s.p.top + a for a in hon + C]), W.at(range(3)), W.taps), np.array(lam)[:, None], W.taps)[:, 0], n)
    return opens(false(s, D, e=lambda e, y, i: (cut(sub(e[0], W.mul(got[0], cells(s, 40))), s.p.n), e[1])))


def no_kit(net):
    """One group on two wires of kits gives all values of u."""
    s, D = world(net, ["rrr", "rrr"])
    P = {a: cut(sub(D.rows["lU", (0, 0)][a], D.rows["lU", (0, 1)][a]), s.p.n1) for a in ALL}
    for k in list(range(0, 30, 3)) + [29]:
        r = factor_out(s, {a: P[a][k:k + 3] for a in ALL}, {c: s.A.items[0].p["U"][c][k:k + 3] for c in C})
        must(all((s.p.W.coords(r[0][3 * l + t]) % 2 ** 17 == np.array(s.A.items[0].u[t][8 * (k + l):8 * (k + l) + 8], object) % 2 ** 17).all() for l in range(3) for t in range(3)))
    return True


def two_sets(net):
    """Among 14 helpers the coordinator names two sets of nine for one group and kit. The signers stand outside."""
    s, logs, rest = World(net, 14, 4, 5, 8, {(14, 1): (5, 9, 12), (9, 1): (5, 9, 12)}, outside=5, cheats=C, bad=range(4)), [], [a for a in range(14) if a not in C]
    A, B = s.attempts(range(14), 1, 1), s.kits(range(14), 1, ["p"])
    for L, m in ((sorted(C + rest[:5]), b"a"), (sorted(C + rest[5:]), b"b")):
        logs.append(masks(s, s.pool(range(5), A, B, [0], [0], L=L), m, ONE))
    return twice(logs[0], 0, logs[1])


# ---- plays among seven holders, of which 0 and 1 cheat. Signers 0 and 1 cheat too, and 2 is honest.
S3, SEVEN, TWO = (0, 1, 2), range(7), [0, 1]
small = lambda net, T=3, panels={(7, 2): (5, 7, 12), (7, 1): (3, 7, 13), (5, 1): (3, 5, 12)}, **k: World(net, 7, 2, T, 8, panels, **dict(dict(cheats=TWO, bad=TWO), **k))
stock = lambda s, kinds, groups=1, k=2, L=SEVEN, **more: (s.attempts(L, k, groups, **more), s.kits(L, k, kinds, **more), range(groups), range(len(kinds)))
out = lambda net, **k: small(net, outside=4, **k)


def rows_give(s, D, key):
    """s_1 from the rows of one hand-off, where key(a, j) is the layer key that the cheaters try for an honest helper a."""
    must(s.hand(D))
    who = s.p.senders(D.req, D.hid, "s1")
    pts = [s.hold[a].keys[D.kid].point if s.hold[a].corrupt else D.rows["s1", 0][a] + sum(s.p.r(s.net, key(a, j), D.kid, D.hid, a, j, "s1", 0) for j in D.S) for a in who]
    return (centre(s.p.weigh(who, 1, "s1", 0, np.array(pts) % q), q) == s.secret[D.kid].s[:1280]).all()


def few(S, **k):
    """A hand-off to cheaters only."""
    def run(net):
        s = small(net, **k)
        return rows_give(s, s.request(S, *stock(s, [".."])), lambda a, j: pair_of(s, j, ("holder", a)) if s.p.inside else layer(s.runs[0], ("holder", a), ("signer", j), s.kid, s.pairs[s.runs[0]](a, 7 + j)))
    return run


def other_run(how):
    """The list of runs begins with one whose keys toward the honest signer are known: a dealer's that nobody admitted, one with a stranger at its number, or one among holders only."""
    def run(net):
        s = out(net, T=2, bad=[1])
        lines = {"dealt": s.lines, "stranger": s.lines[:7] + [("signer", 0, b"stranger")] + s.lines[8:], "holders": s.lines[:7]}[how]
        X = s.run(lines, how != "dealt")
        D = s.request((0, 1), *stock(s, [".."]), runs=(X,) + s.runs)
        return rows_give(s, D, lambda a, j: layer(X, ("holder", a), ("signer", j), s.kid, s.pairs[X](a, j + 7 * (how != "holders"))))
    return run


def late_run(net):
    """The caller admits the first run of the list after Take. Lists go on, with true and with false numbers, and the cheaters pad under either run."""
    s = out(net)
    X = s.run(s.lines, False)
    [x.runs.pop(X) for x in s.all if x.corrupt]      # they hand and take on the admitted run
    D, ys = s.pool(S3, *stock(s, ["rr", "rr"], 2), runs=(X,) + s.runs), []
    s.sign[2].admit(X, s.names[s.kid, 2])
    for g in (0, 1):
        ys += [false(s, D, pos=[(g, 0, g, 0)]), play(s, D, b"m", [(g, 1, g, 1)], dict(xi=own_xi, sums=own_k))]
        for c in TWO:
            o = s.sign[c].pools[D.hid]
            o.key = lambda x, c=c, old=o.key: layer(X, ("signer", c), x, s.kid, s.pairs[X](7 + c, 9)) if x == ("signer", 2) else old(x)
    assert all(0 in y.b for y in ys) and (s.p.W.trace(ys[1].W[0]) == sum(s.exact(ys[1], 0)[::2]) % 2 ** 64) == ("choice kept" not in net.drop)
    return any(opens(y) for y in ys)


def false_key(how):
    """An honest outside signer stores a record of a key that the cheaters drew, or under another profile of its caller."""
    def run(net):
        s = out(net)
        kid = s.keygen(1, records=False)
        if how == "profile":
            other = must(s.sign[2].profile(fields={**s.fields, "panels": {(7, 2): (4, 7, 12)}}))
            s.ahead(who=[s.sign[2]], profile=other)
            return s.record(2, kid, profile=other)
        return s.record(2, kid, keys(4), TWO, senders=TWO) if how == "macs" else s.record(2, kid, keys(4))
    return run


def old_word(how):
    """A dealt run is admitted ahead for an earlier key, or for a key of another profile. Its dealer reads a hand-off under a later key, or forges the MACs of a record."""
    def run(net):
        s = out(net) if how == "record" else small(net)
        X, Y = s.run(s.lines, False), s.runs
        s.ahead((X,), profile=b"another profile" if how == "profile" else None)
        s.runs = (X,)
        if how != "profile":
            s.keygen(4)
        s.runs, s.ahead = (X,) + Y, lambda: World.ahead(s, Y)
        kid, F = s.keygen(5, records=False), keys(6)
        if how == "record":
            mac = xor([key_mac(net, layer(X, ("signer", 2), ("holder", a), kid, s.pairs[X](a, 9)), F.pk[:32], F.t, s.p, a, 2) for a in SEVEN])
            return s.sign[2].record(profile=s.p.hash, kid=kid, rho=F.pk[:32], t=F.t, runs=(X,), mac=mac)
        return rows_give(s, s.request((0, 1, 3), *stock(s, [".."], kid=kid), kid=kid), lambda a, j: layer(X, ("holder", a), ("holder", j), kid, s.pairs[X](a, j)) if a != j else bytes(32))
    return run


def stored_again(erased):
    """The MACs of a record come again, with one more name in the list of runs, or after the caller has erased the record and a restart."""
    def run(net):
        s = out(net)
        h, K = s.sign[2], s.secret[s.kid]
        mac = xor([must(x.vouch(kid=s.kid, signer=2, runs=s.runs)) for x in s.hold])
        if erased:
            h.erase(s.names[s.kid, 2]), h.restart()
        s.ahead()
        return h.record(profile=s.p.hash, kid=s.kid, rho=K.pk[:32], t=K.t, runs=s.runs + (b"junk",), mac=mac)
    return run


def key_again(net):
    """Honest holders reach their cap, erase the key, restart and store their points again, as after a repair."""
    s = small(net, cap=4)
    s.attempts(SEVEN, 2, 2)
    old = [(x, x.keys[s.kid]) for x in s.hold if not x.corrupt]
    [(x.erase(s.kid), x.restart()) for x, _ in old]
    s.ahead()
    try:
        [x.store(s.kid, s.kid, s.p, s.runs, K.rho, K.t, K.me, K.point) for x, K in old]
    except Refused:
        return False
    return s.attempts(SEVEN, 2, 1)


def signs(s, D, msg, pos, approve, **more):
    """A signature on msg, tried on each position in turn. approve(coin) gives the words of the caller of signer 2."""
    for x in pos:
        approve(D.coin)
        if play(s, D, msg, [x], approve=False, **more).sig: return True


BOTH = [(0, 0, 0, 0), (0, 1, 0, 1)]


def copied_name(net):
    """A second list of holders, all corrupt, copies kid. The caller approves for its record."""
    s = out(net)
    z = small(net, outside=4, signers=s.sign, cheats=SEVEN)
    z.keygen(4, s.kid)
    D, h = s.pool(S3, *stock(s, ["pp"])), s.sign[2]
    return signs(s, D, b"m", BOTH, lambda i: h.approve(h.tag(h.keys[z.names[s.kid, 2]]), S3, b"m", D.hid, i))


def approved(how):
    def run(net):
        s = small(net)
        kid = s.keygen(4) if how == "key" else s.kid
        D, h = s.pool(S3, *stock(s, ["pp"], kid=kid), kid=kid), s.sign[2]
        if how == "list":
            h.approve(kid, S3, b"m", D.hid, 0)
            return all(0 in play(s, D, b"m", [x], approve=False).z for x in BOTH)
        if how == "mu":
            return signs(s, D, b"m", BOTH, lambda i: h.approve(kid, S3, b"m", D.hid, i), adv=dict(on=b"other"), mu=message_representative(s.secret[kid].pk, b"other"))
        return signs(s, D, b"m", BOTH, lambda i: how != "none" and h.approve(s.kid, (0, 2, 3) if how == "S" else S3, b"m", D.hid, i))
    return run


def again(restart, take=True, salts=False):
    """One attempt in two lists. The first stays open, and a restart of the honest signer, new Salts or a second Take may come between them."""
    def run(net):
        s = out(net)
        D = s.pool(S3, *stock(s, ["pp", "pp"]))
        x = play(s, D, b"a", ONE, end=False)
        restart and s.sign[2].restart()
        salts and s.sign[2].salts(key=s.names[s.kid, 2], coins=8)
        take and s.take(D, [2])
        return key_from(s, x.z.get(0), play(s, D, b"b", [(0, 0, 1, 0)]).z.get(0))
    return run


def salt_back(net):
    """The honest signer restarts between Salts and Take, and again while a list is open. It is then asked to take the same hand-off again."""
    s = out(net)
    D = s.request(S3, *stock(s, ["pp", "pp"]))
    s.sign[2].restart()
    must(s.hand(D))
    first_ = s.take(D)
    x = play(s, D, b"a", ONE, end=False)
    s.sign[2].restart()
    salt_back.taken.append((first_, s.take(D, [2])))
    return key_from(s, x.z.get(0), play(s, D, b"b", [(0, 0, 1, 0)]).z.get(0))


def capped(restart):
    def run(net):
        s = small(net, cap=4)
        s.attempts(SEVEN, 2, 2)
        [h.restart() for h in s.hold if restart]
        return s.attempts(SEVEN, 2, 1)
    return run


def other_key(net):
    """Batches of a second key are handed with s_1 of the first. A response opens under a number that reads the second key."""
    s = small(net)
    y = play(s, s.pool(S3, *stock(s, ["pp"], kid=s.keygen(4))), b"m", ONE)
    T_, _, rho = s.exact(y, 0)
    return 0 in y.z and s.p.W.trace(y.W[0]) != (T_ + rho) % 2 ** 64


def more_slots(net):
    """Batches on one slot are handed on two. The values at the second slot follow from the first and the points of the cheaters, so two Masks read one mask."""
    s = small(net)
    A, B, G, X = stock(s, ["p"], k=1)
    D, p, K = s.pool(S3, A, B, G, X, k=2), s.p, s.secret[s.kid]
    y, wt, W = masks(s, D, b"m", BOTH), wweights(p.W.at([0] + [p.top + c for c in TWO]), p.W.at([1]), p.W.taps)[0], []
    for c in TWO:
        o = Pool(p, D.req, D.hid, None)
        o.share = lambda kind, wire, slot: dict(U=A.items[0].p["U"], G=B.G, rho=B.items[0].p["rho"])[kind][c]
        W.append(p.W.mul(wt[1 + c], o.number(BOTH[1], y.picks[1], False)))
    W = p.W.mul(winv(wt[0], p.W.taps), sub(y.W[1], add(*W)))
    T_ = [2 ** 47 * int(c[3] @ K.u(A.items[0].x[0])) + G64 * int(c[4] @ K.gam) for c in y.picks.values()]
    return (p.W.trace(y.W[0]) - p.W.trace(W) - T_[0] + T_[1]) % 2 ** 64 == 0


def wire_twice(net):
    """One wire of kits stands at two places. An honest Open shows its screen, which then answers a false number."""
    s = small(net)
    A, B, *_ = stock(s, ["rr"], 2)
    D = s.pool(S3, A, B, [0, 1], [0, 0])
    x = play(s, D, b"a", ONE)
    return opens(false(s, D, pos=[(1, 0, 1, 0)], e=lambda e, y, i: (x.e[0][0], e[1])))


def same_rows(**more):
    """A request with no item, or with a pair twice, is handed twice or once. Gives True if a row comes in two forms, or a refused response opens. A repeat gives the same bytes."""
    def run(net):
        s = small(net)
        A, B, G, X = stock(s, ["rr"])
        if "pairs" in more:
            return opens(false(s, s.pool(S3, A, B, G, X, **more)))
        D = s.request(S3, A, B, [], [])
        a, b = (must(s.hand(D)) and dict(D.rows["s1", 0]) for _ in "12")
        return any((a[x] != b[x]).any() for x in a)
    return run


def told_name(at):
    def run(net):
        s = out(net)
        D = s.pool(S3, *stock(s, ["pp", "pp"]))
        if at == "helper":      # other batches under the old name: differences of masks show
            E = s.request(S3, *stock(s, ["pp", "pp"]))
            E.hid = D.hid
            must(s.hand(E, hid=D.hid))
            rv = [s.batches[x.req["kit"]].items[0].rv[0, 0] for x in (D, E)]
            return (cut(sub(D.o.share("rho", 0, 0)[0], E.o.share("rho", 0, 0)[0]), s.p.n) == cut(sub(*rv), s.p.n)).all()
        x, new = play(s, D, b"a", ONE), s.request(S3, *stock(s, [".."]))      # the old hand-off under new salts
        D.req, D.cms, D.coin, D.told = {**D.req, "salts": new.req["salts"]}, new.cms, 0, dict(hid=D.hid)
        must(s.take(D))
        return key_from(s, x.z.get(0), play(s, D, b"b", [(0, 0, 1, 0)]).z.get(0))
    return run


seven = lambda net, T2: World(net, 7, 2, 3, 5, {(7, 1): (3, T2, 13)}, cheats=TWO)


def full_makers(net):
    """Three honest helpers are told sets of the full size, with one cheater each in R_2 and without themselves in R_1. Their weights do not fit, and the sum of their digits shows x_2."""
    s = seven(net, 4)
    A, B, G, X = stock(s, ["."], k=1)
    D, sets, d = s.request(S3, A, B, G, X), {a: [a % 2, 2, 3, 4] for a in (2, 3, 4)}, 0
    for a, R in sets.items():
        m = must(s.hold[a].hand(req=D.req, makers=([x for x in R if x != a], R)))
        d += ((2 * m["digits"].get((0, 0), np.zeros(1536, I)) + 1) * q >> 14) + qstream(pair_of(s, R[0], ("holder", a)), ("commit", D.hid, 0, 0), 1536)
    full_makers.got.append(likeliest(s, A.items[0], 1, TWO, sets, d, 3 * s.p.widths(D.req)[1], 13))
    return full_makers.got[-1] > 150


def one_maker(net):
    """R_1 is 5, 6 and 0 by the rule. The signers are told 0, 1 and 5, so a release holds the term of 5 alone, which shows x_1."""
    s = seven(net, 7)
    A, B, G, X = stock(s, ["p", "p"], 2, k=1)
    D = s.request(S3, A, B, G, X)
    D.told = dict(makers=([0, 1, 5], list(SEVEN)))
    must(s.hand(D, **D.told))
    D.e[1, 0] = sum(D.out[a]["ys"][1, 0] for a in (0, 1, 5)) % q
    must(s.take(D))
    y = play(s, D, b"m", [(1, 0, 0, 0)])
    must(y.b[0])
    one_maker.got.append(likeliest(s, A.items[1], 0, TWO, {5: [5, 6, 0]}, y.raw[0] - sum(net.noise[D.hid, 1, 0, c][0] for c in TWO), s.p.widths(D.req)[0], 8))
    return one_maker.got[-1] > 150


def own_noise(how):
    """R_1 holds cheaters only, by the size or the rule in the profile, or as the signers are told. One release gives s_1."""
    def run(net):
        s = small(net, **dict(size=dict(panels={(7, 2): (2, 7, 12)}), rule=dict(short="makers"), told={})[how])
        D = s.request(S3, *stock(s, ["pp"]))
        must(s.hand(D))
        D.told, D.e[0, 0] = dict(makers=(TWO, list(SEVEN))), sum(D.out[c]["ys"][0, 0] for c in TWO) % q
        must(s.take(D))
        y = play(s, D, b"m", ONE)
        return y.b.get(0) and is_key(s, y.raw[0] - sum(net.noise[D.hid, 0, 0, c][0] for c in TWO), y.picks[0][3])
    return run


def own_rows(how):
    """All rows but those of s_1 come from cheaters, by the rule of the profile or as the signers are told. They put all values to zero, so that each lock opens."""
    def run(net):
        s = small(net, short="senders" if how == "profile" else None)
        D, p = s.request(S3, *stock(s, ["rr"])), s.p
        must(s.hand(D))
        D.o.told = {k: TWO for k in DEG if k != "s1"}
        D.told = dict(senders=D.o.told)
        for k, x in p.rows(D.req):
            if k != "s1":
                D.rows[k, x] = {c: p.total(p.shape(k)[0], [p.r(net, pair_of(s, c, ("holder", j)), s.kid, D.hid, c, j, k, x) for j in S3], [-1] * 3) for c in TWO}
        must(s.take(D))
        return opens(play(s, D, b"m", ONE))
    return run


def full_senders(net):
    """The rule starts the senders at helper 2. The signers are told sets of the full size that start with the cheaters. Lists go on, with a true and with a false number."""
    s = small(net, turns=True)
    D, p = s.turned(2, S3, *stock(s, ["r", "r"], 2, k=1)), s.p
    must(s.hand(D))
    D.o.told = {k: list(range(p.wanted(D.req, k))) for k in DEG}
    D.told = dict(senders=D.o.told)
    for c in TWO:
        h = s.hold[c]
        for k, x in p.rows(D.req):
            point = h.point(h.keys[s.kid], D.req, h.stock[D.req["att"]], h.stock[D.req["kit"]], k, x)
            D.rows[k, x][c] = p.total(p.shape(k)[0], [point] + [p.r(net, pair_of(s, c, ("holder", j)), s.kid, D.hid, c, j, k, x) for j in S3], [1, -1, -1, -1])
    must(s.take(D))
    y = play(s, D, b"a", ONE, dict(xi=own_xi, sums=own_k))
    assert (p.W.trace(y.W[0]) == sum(s.exact(y, 0)[::2]) % 2 ** 64) == ("senders" in net.drop)      # told sets give the true number
    return opens(y) or opens(false(s, D, pos=[(1, 0, 1, 0)]))


def both_ways(net):
    """Signers 5 and 6 are honest and make the noise. After a pass the response of 5 and its message for y show y_5 + c s_{1,5}, where Release gives the sum over both."""
    s, got = small(net), []
    D = s.pool((0, 5, 6), *stock(s, ["p", "p"], 2, k=1))
    y = play(s, D, b"m", [(1, 0, 0, 0)], dict(sums=lambda v, y, i: got.append(y.out[5]["z"][0] - qstream(v[1][1].tobytes(), ("lock", y.d, 0, 5), 1280)) or v))
    r = lambda a, j: s.p.r(net, pair_of(s, 0, ("holder", 5)), s.kid, D.hid, a, j, "y", (1, 0))
    assert y.b[0]
    return ((D.out[5]["ys"][1, 0] + got[0] - r(0, 5) + r(5, 0) - net.noise[D.hid, 1, 0, 5][0] - times_q(y.picks[0][3], s.sign[5].pools[D.hid].share("s1", 0, 0))) % q == 0).all()


def old_salt(net):
    """The newest salt of the honest signer stands at the place of a cheater, and an old one, whose seed has shown, at its own."""
    s = out(net)
    D = s.pool(S3, *stock(s, [".."]))
    x, E = play(s, D, b"a", ONE), s.request(S3, *stock(s, ["pp"]))
    E.req["salts"] = [E.req["salts"][2], E.req["salts"][1], D.req["salts"][2]]
    E.hid = name_of(E.req)
    must(s.hand(E) and s.take(E))
    return chosen(play(s, E, b"m", ONE, ahead(x.sent[2])))


def salt_of_other_key(net):
    s = small(net)
    kid = s.keygen(4)
    D = s.pool(S3, *stock(s, ["rr"]), salted={(s.kid, j): kid for j in S3})
    return opens(false(s, D)) or chosen(play(s, D, b"m", [(0, 1, 0, 1)], late()))


def untrue_take(how):
    """Take on a list L of the cheaters, or on a short S. No honest helper hands, and the cheaters give their MACs. Gives True if a release reads an honest point."""
    def run(net):
        s = out(net)
        A, B, G, X = stock(s, ["pp"])
        D = s.request(S3, A, B, G, X, L=TWO, k=1) if how == "L" else s.request((0, 2), A, B, G, X)
        assert all(s.hold[a].hand(req=D.req) is None for a in range(2, 7))
        w, mac = {(0, t): np.zeros(1536, I) for t in range(D.req["k"])}, xor([hand_mac(net, pair_of(s, c, ("signer", 2)), D.hid, c, 2) for c in TWO])
        must(s.sign[2].take(req=D.req, w=w, mac=mac))
        untrue_take.taken.append(how)
        share = s.sign[2].pools[D.hid].share("s1", 0, 0)      # the most that a release can show, and it follows from keys of cheaters
        who = s.p.senders(D.req, D.hid, "s1")
        return (share != s.p.weigh(who, 1, "s1", 0, [s.p.r(net, pair_of(s, c, ("signer", 2)), s.kid, D.hid, c, 2, "s1", 0) for c in who])).any()
    return run


def reflected(net):
    """Signers 2 and 3 are honest. The MAC of 2 toward 3 stands for that of 3 toward 2, and 3 does not hand."""
    s = small(net)
    D = s.request((0, 2, 3), *stock(s, ["pp"]))
    must(s.hand(D, [0, 1, 2, 4, 5, 6]))
    mac = D.mac(2) ^ D.out[2]["macs"][3]
    reflected.taken.append(bool(s.sign[2].take(req=D.req, w=D.w, mac=mac)))
    return s.take(D, [3])


def one_row(net):
    """The true commitment as one row of 1,536. The packing of this toy then gives the hash no high bits, and the challenge is known before the request."""
    s = small(net)
    D = s.request(S3, *stock(s, ["pp"]))
    must(s.hand(D))
    D.w = {x: w.reshape(1, 1536) for x, w in D.w.items()}
    must(s.take(D))
    told = lambda m: hashlib.shake_256(message_representative(s.secret[s.kid].pk, m)).digest(48)
    m = next(m for m in (b"m%d" % i for i in count()) if s.secret[s.kid].pick(message_representative(s.secret[s.kid].pk, m), D.w[0, 0], b""))
    y = play(s, D, m, ONE)
    return 0 in y.z and y.picks[0][2] == told(m)


def used(kind):
    """The kit or coin of an open list is listed again, or one kit stands at two positions."""
    def run(net):
        s = small(net)
        D = s.pool(S3, *stock(s, ["pp"], 2))
        if kind == "both":
            y = masks(s, D, b"m", [(0, 0, 0, 0), (1, 0, 0, 0)])
            return twice(y, 0, y, 1)
        x = play(s, D, b"a", ONE, end=False)
        if kind == "kit":
            return twice(x, 0, play(s, D, b"b", [(1, 0, 0, 0)]))
        D.coin = 0
        return chosen(play(s, D, b"b", [(0, 1, 0, 1)], ahead(x.sent[2])))
    return run


def long_list(net):
    s = small(net, chain=False)
    return len(play(s, s.pool(S3, *stock(s, ["pp"])), b"m", BOTH, {"go on": 1}).z) == 2


def no_coin(net):
    """Mask with no reply to List. The challenge follows from the request, so the root picks it."""
    s = small(net)
    root = lambda v, y: next(r for r in iter(lambda: s.rng.bytes(64), 0) for c in [y.pick([], y.first(r), 0)] if c and c[2][0] % 64 == 0)
    return chosen(play(s, s.pool(S3, *stock(s, ["pp"])), b"m", ONE, dict(root=root, seeds=lambda v, y: ([], {}))))


def step_back(net):
    """After a refusal the list steps back to Open. The first reply has shown the screen, which now answers a false number."""
    s = small(net)
    y = Play(s, s.pool(S3, *stock(s, ["rr"])), b"m", ONE, dict(xi=own_xi, sums=own_k))
    y.coin()
    Ws, _ = must(y.round({}, {}, 1))
    true = must(y.round(Ws, {}, 0))[1]
    must(y.round({}, true, 0))
    es = must(y.round({0: lower()(Ws[0], y, 0)}, {}, 0, back=[0]))[1]
    y.round({}, {0: (true[0][0], es[0][1])}, 0)
    return opens(y)


def odd_request(how):
    """An empty request, or a number with a digit above its ring, beside true or false values."""
    def run(net):
        s = small(net)
        D = s.pool(S3, *stock(s, ["rr"]))
        if how == "form":
            return opens(false(s, D, W=lambda W, y, i: add(lower()(W, y, i), limbs([2 ** 110] + [0] * 7)))) or opens(play(s, D, b"m", [(0, 1, 0, 1)], dict(W=lambda W, y, i: add(W, limbs([2 ** 110] + [0] * 7)))))
        y = Play(s, D, b"m", ONE, dict(W=lower(), xi=own_xi, sums=own_k))
        y.coin()
        must(y.round({}, {}, 0))
        y.round({}, must(y.round(must(y.round({}, {}, 1))[0], {}, 0))[1], 0)
        return opens(y)
    return run


def other_slot(net):
    s, D = world(net, ["ppp"])
    return play(s, D, b"a", [(0, 0, 0, 1)], dict(xi=own_xi, sums=own_k)).z


def no_pair(net):
    s = small(net)
    D = s.pool(S3, *stock(s, ["pp", "pp"]), [(0, 0)])
    D.rows["lU", (0, 1)] = D.rows["lU", (0, 0)]      # no helper has sent rows for this pair
    return play(s, D, b"a", [(0, 0, 1, 0)], dict(xi=own_xi, sums=own_k)).z


def toward(s, D, j, d, *label): return s.p.pad(s.net, pair_of(s, 0, ("holder", j)), s.kid, 0, j, d, *label)      # the pad between the cheater 0 and signer j


def two_views(how):
    """Signers 1 and 2 are honest. Signer 2 gets another message, or its build picks another challenge. Gives True if their pads cancel in the sum of Mask.
    The list goes on to Answer with the sums as replies, and keys notes whether a ring key of 1 or 2 shows. On one view it gives True if both show."""
    def run(net):
        s = small(net, cheats=[0])
        s.sign[2].odd = how == "build"
        D, p, x = s.pool(S3, *stock(s, ["pp"])), s.p, ONE[0]
        name, m, root, own = (D.hid, 0), [b"m", b"m", b"n" if how == "message" else b"m"], root_of(D.hid, 0, [x[0] for x in D.cms]), (s.sign[0].pools[D.hid], D.o)
        [s.sign[j].approve(s.kid, S3, m[j], D.hid, 0) for j in S3]
        sent = [s.sign[j].start(hid=D.hid, msg=m[j], coin=0, root=root, pos=ONE) for j in S3]
        must(all([s.sign[j].seeds(name=name, seeds=sent) for j in (1, 2)]))
        st = {j: s.sign[j].lists[name] for j in (1, 2)}
        go = lambda W, e, n: {j: must(s.sign[j].go(name=name, W=W, e=e, n=n, early=False)) for j in st}
        off = lambda *label: [toward(s, D, j, st[j].d, *label) for j in st]      # on the digest of each view
        out = go({}, {}, 1)
        c = st[1].picks[0]
        assert (c[3] != st[2].picks[0][3]).any() == (how != "same")
        W = p.total("n", [y["W"][0] for y in out.values()] + [y[0] for y in off(2, "W", 0, "n", 1)])
        shown = (W == p.total("n", [st[j].o.number(x, st[j].picks[0], False) for j in st])).all()
        W = p.total("n", [W] + [o.number(x, c, False) for o in own])
        out, part = go({0: W}, {}, 0), [o.opened(x, c, W) for o in own]
        e = (p.total("n", [y["e"][0][0] for y in out.values()] + [y[0] for y in off(3, "e", 0, "n", 1)] + [y[0] for y in part]),
             xor([y["e"][0][1] for y in out.values()] + [y[0] for y in off(3, "e2", 0, "K", 1)] + [y[1] for y in part]))
        out = go({}, {0: e}, 0)
        t = sum(ints(y["ring"]) for y in out.values()) + sum(ints(y) for y in off(4, "xi", 0, "n", 3)) + p.tops(p.total("n", [o.ring_terms(ONE, [e[0]]) for o in own]))
        keys = [(-(-(t[j] % 2 ** (p.more + 1 + p.g)) >> p.g) % 2 ** (p.more + 1) == ints(s.sign[j].key(st[j], "xi", st[j].d, 0))).all() for j in st]
        if how == "same": return all(keys)
        if shown: two_views.keys.append(any(keys))
        return shown
    return run


def two_positions(net):
    """Signers 1 and 2 are honest. Two Masks of signer 1 in one step show the difference of its bare shares."""
    s = small(net, cheats=[0])
    D = s.pool(S3, *stock(s, ["pp"]))
    y = masks(s, D, b"m", BOTH)
    got = [add(y.out[1]["W"][i], toward(s, D, 1, y.d, 2, "W", i, "n", 1)[0]) for i in (0, 1)]
    bare = [s.sign[1].pools[D.hid].number(BOTH[i], y.picks[i], False) for i in (0, 1)]
    return (cut(sub(*got), s.p.n) == cut(sub(*bare), s.p.n)).all()


def two_uses(net):
    """The same signers. The two halves of an opened body of signer 1 show the sum of its bare terms."""
    s, got = small(net, cheats=[0]), []
    D = s.pool(S3, *stock(s, ["pp"]))
    def sums(v, y, i):
        h, body = s.sign[1], y.out[1]["bodies"][0]
        half = (body ^ raw(len(body), "body", y.d, 0, 1, y.ch[1]))[:-16].reshape(2, 3, -1) ^ np.array([toward(s, D, 1, y.d, 4, "sigma" + b, 0, "K", 3) for b in "01"])
        bare = np.array([h.pools[D.hid].k_terms(ONE[0], y.es[0][1], b) for b in "01"])
        bare[:, 1] ^= np.array([h.key(h.lists[y.name], "sigma" + b, y.d, 0) for b in "01"])
        got.append((xor(half) == xor(bare)).all())
        return v
    assert play(s, D, b"m", ONE, dict(sums=sums)).b[0]
    return got[0]


def after_close(net):
    """A false showing closes a list, which is then asked to go on, and its items are listed again."""
    s = small(net)
    D = s.pool(S3, *stock(s, ["rp", "pp"]))
    x = Play(s, D, b"a", BOTH)
    x.coin()
    x.round({}, must(x.round(must(x.round({}, {}, 1))[0], {}, 0))[1], 0)
    s.sign[2].show(name=x.name, i=0, key=np.zeros(s.p.nK, B8))
    x.run()
    return opens(x) or key_from(s, x.z.get(1), play(s, D, b"b", [(0, 1, 1, 1)]).z.get(0))


def before_body(net):
    """Respond is asked at a position that is refused, beside the body of the one before, which passes. The keys that show are tried on it."""
    s, D = world(net, ["prr"])
    got = []
    def sums(v, y, i):
        z, c = s.sign[8].respond(name=y.name, i=1), y.picks[1][3]
        rest = sum(times_q(c, o.share("s1", 0, 0)) for o in [s.sign[j].pools[D.hid] for j in C] + [D.o]) + sum(s.sign[j].pools[D.hid].source(a, "y", (0, 1)) for j in C for a in D.o.makers(0, 1)[0]) + D.e[0, 1]
        got.append(z is not None and any((centre((z - qstream(k.tobytes(), ("lock", y.d, 1, 8), 1280) + rest) % q, q) == s.truth(D, y.pos[1], c)).all() for k in v[:, 4]))
        return v
    y = play(s, D, b"m", [(0, 0, 0, 0), (0, 1, 0, 1)], dict(sums=sums), pipe=True)
    assert 0 in y.b and not s.exact(y, 1)[1]
    return got[0]


def early_refused(net):
    """Two positions in one step, with early responses. The accept keys of the second are tried on the refused response of the first."""
    s, D = world(net, ["rpp"])
    got = {}
    y = play(s, D, b"m", BOTH, dict(sums=lambda v, y, i: got.setdefault(i, v)), per=2)
    assert y.b == {0: False, 1: True}
    z = sum(y.out[j]["z"][0] - qstream(got[1][1][r].tobytes(), ("lock", y.d, 0, j), 1280) for r, j in enumerate(S5))
    return (centre((z + times_q(y.picks[0][3], D.o.share("s1", 0, 0)) + D.e[0, 0]) % q, q) == s.truth(D, y.pos[0], y.picks[0][3])).all()


def earlier(net):
    """A true showing at the second position. The refused attempt at the first is listed again."""
    s, D = world(net, ["rpp", "ppp"])
    x, y = play(s, D, b"a", BOTH, per=2), play(s, D, b"b", [(0, 0, 1, 0)])
    assert x.b == {0: False, 1: True}
    return 0 in y.b


def best_of_three(net, roots=False, **told):
    """Under falls. Three honest outside signers get three lists on one attempt and coin, with three messages or with three roots that hold false entries for the others.
    If all seeds show, two fall, and the list with the least challenge goes on."""
    s = out(net, bad=(), form="S")
    D, sent, ys, made = s.pool(S3, *stock(s, ["pp"])), [], [], [[s.rng.bytes(32) for _ in S3] for _ in S3 if roots]
    for j in S3:
        D.coin, D.S, m = 0, (j,), b"m%d" % (j * (not roots))
        s.sign[j].approve(s.names[s.kid, j], S3, m, D.hid, 0)
        adv = roots and dict(root=lambda v, y: root_of(D.hid, 0, [D.cms[l][0] if l == j else commit(s.kid, l, D.req["salts"][l], 0, made[j][l]) for l in S3]))
        ys.append(Play(s, D, m, ONE, adv, approve=False, **told))
        sent.append(ys[-1].sent[j])
    sent = [x.tobytes() for x in xor(sent)]
    must(all(commit(s.kid, j, D.req["salts"][j], 0, sent[j]) == D.cms[j][0] for j in S3))
    seeds = [[made[j][l] if roots and l != j else sent[l] for l in S3] for j in S3]
    c = [y.pick(x, y.d1, 0) for y, x in zip(ys, seeds)]
    best = min(S3, key=lambda j: c[j][2])
    y, D.S = ys[best], S3
    for j in set(S3) - {best}:
        s.sign[j].corrupt = True
        y.who[j], y.sent[j] = s.sign[j], s.sign[j].start(hid=D.hid, msg=y.msg, coin=0, root=y.root, pos=ONE, **told)
    y.who, y.adv = dict(sorted(y.who.items())), dict(seeds=lambda v, y: (seeds[best], {}))
    return 0 in y.run().z and y.picks[0][2] == c[best][2]


def false_entries(net):
    """Under (R) and falls. One list holds made-up commitments at all places. It closes, each signer could go on with its own string beside made-up ones, two fall, and the least of three challenges goes on."""
    s = out(net, bad=(), form="R")
    D, made = s.pool(S3, *stock(s, ["pp"])), [s.rng.bytes(32) for _ in S3]
    y = Play(s, D, b"m", ONE, dict(root=lambda v, y: [commit(s.kid, l, D.req["salts"][l], 0, made[l]) for l in S3]))
    must(y.live)
    shown = [x.tobytes() for x in xor(list(y.sent.values()))]
    seeds = [[shown[l] if l == j else made[l] for l in S3] for j in S3]
    c = [must(y.pick(x, y.d1, 0))[2] for x in seeds]
    best = min(S3, key=lambda j: c[j])
    for j in set(S3) - {best}:
        s.sign[j].corrupt = True
    y.adv = dict(seeds=lambda v, y: (seeds[best], {}))
    return len(set(c)) == 3 and 0 in y.run().z and y.picks[0][2] == c[best]


def guarded(f):
    def run(net):
        try:
            return f(net)
        except Stop:
            return False
    return run


lasting.kits, digits.got, full_makers.got, one_maker.got, untrue_take.taken, reflected.taken, two_views.keys, false_open.keys, false_entry.signed, salt_back.taken = [], [], [], [], [], [], [], [], [], []
on_pass = relist("rpp", claim=lambda i, y: 0)
ROWS = (
    ("inside T", "A1, inside T > f: s_1", few(TWO, T=2)), ("keys apart", "A1, no key in both lists: s_1", few(TWO, T=2, outside=7, twins=True)),
    ("width", "A1, the size of s (0 in place of 40): a refused response opens after 256 calls", narrow), ("panels", "A1, T_1 > f' (at T_1 = f): s_1", own_noise("size")),
    ("admitted", "A4, the run is admitted: s_1", other_run("dealt")), ("line keys", "A4, ends under the keys of the profile: s_1", other_run("stranger")),
    ("line keys, roles", "A4, the same with the roles of the ends: s_1", other_run("holders")),
    ("ahead lapses", "A3, a word ahead serves one key: s_1 of a later key", old_word("key")), ("ahead lapses", "A3, the same at a signer: a false key is stored", old_word("record")),
    ("ahead profile", "A3, it names the profile: s_1", old_word("profile")), ("stored once", "A8, once for a kid: a second record of one key is stored", stored_again(False)),
    ("names stay", "A15, names of erased keys stay: an erased record is stored again", stored_again(True)),
    ("names stay", "A15, the same at holders: they join above the cap", key_again),
    ("holder forms", "A9, rho and t from the store: a false key is stored", false_key("told")), ("all holders", "A10, the MACs of all holders: the same", false_key("macs")),
    ("record profile", "A10, the profile in the MAC: a record is stored under another profile", false_key("profile")),
    ("record name", "A12, an approval names the record: a signature with no approval for its key", copied_name),
    ("pools go", "A14, a restart drops pools, at a restart while a list is open: s_1", again(True, False)),
    ("stock goes", "A14, and groups and wires, at a restart between the send of Hand and the erasure: T'(c) - T'(c') shows", cut_hand), ("count lasts", "A14, the count stays: a holder joins above its cap", capped(True)),
    ("wide form", "B1, the test of form in the whole ring, misfit of lambda: a guess on parities of Gamma is tested", bent_key),
    ("wide form", "B1, the same, misfit of a factor: a screen and lambda of another slot show modulo 2^40", bent_factor),
    ("cap", "B4, the cap: a holder joins above it", capped(False)), ("own pass", "B5, the own pass: a screen and lambda of another slot show", bent_factor),
    ("batch kid", "B7, the kid of the batches: a response opens on a test of another key", other_key), ("batch part", "B7, their L and kappa: T'(c) - T'(c') shows, from two sets of nine among 14", two_sets),
    ("batch part", "B7, kappa alone: the same, from batches on one slot that are handed on two", more_slots),
    ("size of S", "B8, the size of S: s_1", few(TWO)), ("size of S", "B8, distinct members: s_1", few((0, 0, 1))),
    ("distinct items", "B9, distinct wires: a refused response opens", wire_twice), ("once, erasure", "B9, not yet handed, with the erasure: T'(c) - T'(c') shows", once),
    ("hid", "B13, the helper forms hid: a difference of two masks shows", told_name("helper")), ("helper makers", "B13, it forms the makers: x_2 shows, on sets of the full size", full_makers),
    ("sender count", "B13 and B19, the number of senders: a refused response opens", own_rows("profile")),
    ("maker count", "B13 and B19, the number of makers: s_1", own_noise("rule")),
    ("newest salt", "B14, the newest salt stands, at a second Take after new Salts: s_1", again(False, True, True)), ("salt once", "B14, it serves once: s_1", again(False)),
    ("salt place", "B14, at its place: a release under six chosen bits", old_salt),
    ("own hand", "B16, the own hand-off, three helpers: all of Gamma shows", own_hand), ("macs", "B17, the MACs of all of L: T'(c) - T'(c') shows, from helpers split over two hand-offs", split),
    ("form of w", "B18, the form of w: a response on a challenge that is known before the request", one_row),
    ("hid", "B19, the signer forms hid: s_1", told_name("signer")), ("makers", "B19, it forms the makers: x_1 shows, on sets of the full size", one_maker),
    ("makers, maker count", "B19, the same with their number: s_1", own_noise("told")), ("senders, sender count", "B19, it forms the senders, with their number: a refused response opens", own_rows("told")),
    ("approval", "C2, an approval: a signature with none", approved("none")), ("approved key", "C2, for this key: the same", approved("key")), ("approved S", "C2, for this S: the same", approved("S")),
    ("approved list", "C2, for this list: two releases on one approval", approved("list")), ("mu", "C2, the signer forms mu: a signature on another message", approved("mu")),
    ("coin free", "C3, the coin is free, beside an open list: a release under six chosen bits", used("coin")), ("attempt free", "C4, attempts are free, beside an open list: s_1", again(False, False)),
    ("kit free", "C4, kits are free, beside an open list: a difference of two numbers T' shows", used("kit")), ("distinct positions", "C4, distinct items: the same", used("both")),
    ("length", "C4, one position with no chain: two releases on one approval", long_list),
    ("root first", "C5, the root comes before the seed: a release under six chosen bits", pick_by(late)), ("root", "C6, the test of the root: the same", pick_by(late)),
    ("own seed", "C6, the own seed: the same", pick_by(ahead)), ("seed count", "C6, the number of seeds: the same", pick_by(lambda: late(extra=True))), ("coin once", "C6, once: s_1", recoin),
    ("closed ends", "C7, a list ends at Reclaim, beside an open list: T'(c) - T'(c') shows", resumed), ("root passed", "C7, only after the root: a release under six chosen bits", no_coin),
    ("whole", "C8, whole replies: a refused attempt is freed and tested again", relist("prp", order=lambda v, y, es: sorted(es)[-1:] if es else None, **{"go on": 1})),
    ("in order", "C8, each step once: a refused response opens", step_back), ("masked", "C9, the mark on a masked kit: T'(c) - T'(c') shows", masked),
    ("after body, key position", "C11, Respond after a body, with the position in the label of a key: a refused response opens", before_body), ("showing", "C12, the test of a showing: s_1", on_pass),
    ("later only", "C12, it frees later positions only: a refused attempt is freed and tested again", earlier),
    ("key position", "the position in the label of a key: s_1", on_pass), ("key position", "the same: a refused response opens", early_refused),
    ("seed pads", "(S), pads on seeds: after two falls a release under the least of three challenges", best_of_three),
    ("pad digest", "(S), d_1 in the label of a pad: the same", best_of_three),
    ("root in d1", "(S), the root in d_1: the same", lambda net: best_of_three(net, True)),
    ("named form", "(S), the profile names it: the same", lambda net: best_of_three(net, bare=True)),
    ("own commitment", "(R), the own commitment, on one list with false entries at all places: the same", false_entries),
    ("own string", "(S), the own string: a release under six chosen bits", pick_by(at_own, form="S")), ("own string", "(R), the own string: the same", pick_by(at_own, form="R")),
    ("own string, own seed", "(S), the own string, with the own seed in the root, on seeds fixed before the list: the same", pick_by(ahead, form="S")),
    ("each commitment", "(R), each seed gives its commitment: the same", pick_by(late, form="R")),
    ("own commitment, own string", "(R), the own commitment, with the own string, on seeds fixed before the list: the same", pick_by(ahead, form="R")),
    ("ring key", "the ring key in the chain: a refused response opens on a false D", plain()), ("each step", "a ring key in each step: the same in a second step", second),
    ("fresh key", "a new lambda for each kit: its digits are guessed, and a refused response opens", lasting),
    ("screen", "the screen a: a refused response opens", plain(e=lambda e, y, i: (0 * e[0], e[1]))), ("field screen", "the screen a': verdicts on three false numbers show", reads),
    ("ring factors", "a factor in the ring for each signer: a refused response opens", plain(xi=factor)), ("field factors", "a factor in K for each signer: the same", plain(W=lower(0), sums=factor_k)),
    ("two factors", "two factors in K, on a false e'*: lambda' of this kit shows as one of two values", false_open),
    ("lock", "the lock: a refused response opens", plain(W=lower(0))), ("reject key", "the reject key in the chain: s_1", relist("ppp", **{"go on": 1})),
    ("pair group", "the group in the label of a row of a pair: a refused response opens", no_group), ("pair kit", "the wire of kits in this label: u shows", no_kit),
    ("kind", "the kind in the label of a stream: Gamma-hat_1 - rho-hat shows", label(("G", 0), ("rho", 0), lambda s: (s.B.Gv[0], s.B.items[0].rv[0, 0]))),
    ("wire", "the wire in the label: the difference of two rho-hat shows", label(("rho", 0), ("rho", 1), lambda s: (s.B.items[0].rv[0, 0], s.B.items[1].rv[0, 0]))),
    ("ends", "the order and roles of the ends in this label, two honest signers: y_a + c s_{1,a} of one of them shows", both_ways),
    ("pad digest", "the digest in the label of a pad, two honest signers: the sum of Mask shows over two views", two_views("message")),
    ("challenge", "the challenge in d, two honest signers on two builds: the same", two_views("build")),
    ("pad position", "the position in the label of a pad, two honest signers: a difference of two bare shares shows", two_positions), ("pad use", "the use in this label: a sum of two bare terms shows", two_uses),
    ("pads R2", "the pads among R_2, three helpers: x_2 shows", digits))
some = list({id(f): f for _, _, f in ROWS if f not in (digits, lasting, own_hand)}.values())
IDLE = (("roles", "A4, the roles alone", [other_run("holders")] * 2), ("choice kept", "A4, the kept choice", [late_run] * 2),
        ("salts go", "A14, a restart drops the salt", [again(True)] * 2 + [salt_back] * 2), ("some items", "B9, one item or more", [same_rows()] * 2),
        ("once", "B9, not yet handed, alone", [once] * 2), ("erasure", "the erasure after Hand, alone", [once] * 2), ("senders", "B19, it forms the senders, on sets of the full size", [full_senders] * 2),
        ("distinct pairs", "B10, distinct pairs", [same_rows(pairs=[(0, 0), (0, 0)])] * 2), ("salt key", "B14, the key of the salt", [salt_of_other_key] * 2), ("take S", "B15, the test of S at Take", [untrue_take("S")] * 2),
        ("take part, sender count, maker count", "B15, the test of L at Take, with the numbers of senders and makers", [untrue_take("L")] * 2), ("mac ends", "B17, the order of the ends of a MAC", [reflected] * 2),
        ("slot", "C4, one slot of a pair", [other_slot, other_slot, no_pair, no_pair]),
        ("closed ends", "C7, a list ends at a failed test", [after_close] * 2), ("form of replies", "C8, the form of a number", [odd_request("form")] * 2), ("something", "C9, a request asks for something", [odd_request("empty")] * 2),
        ("challenge", "C10, the challenge in d, on one build", [f for f in some if f not in [x for r, _, x in ROWS if r == "challenge"]]), ("after body", "C11, Respond after a body alone", [before_body] * 2),
        ("own commitment", "(R), the own commitment alone, beside one honest signer", [pick_by(ahead, form="R")] * 2 + [false_entry] * 2))
only = [x[2:] for x in sys.argv if x[:2] == "r="]
print("2. Plays: how many work with the rule dropped, and how many under all rules")
s = world(Stage(9), ["..."])[0]
check("true wires pass the test of form in the whole ring", s.fits(s.B, [s.B.G, s.B.items[0].p["lam"]]))
check("on one view the sums of two honest signers give their ring keys", two_views("same")(Stage(9)))
check("the test of the marks fails for signers that free earlier positions", not sign("", World(Stage(3, ["later only"]), 13, 4, 5, 8, {(13, 3): (8, 11, 12)}), S5, ALL, 3, 8, 4, 2, False, True, 5, 3, True))
honest = [lambda net, k=k: sign("", small(net, cheats=(), bad=(), **k), S3, SEVEN, 2, 2, 2 - ("chain" in k), wires=2, quiet=True) for k in ({}, dict(chain=False), dict(outside=4), dict(form="S"), dict(outside=4, form="R"))]
honest.append(lambda net: sign("", small(net, cheats=(), bad=()), (0, 5, 6), range(5), 1, 3, groups=3, wires=3, quiet=True))      # one slot, and two signers outside L
honest.append(lambda net: sign("", small(net, T=1, outside=2, cheats=(), bad=()), (1,), SEVEN, 2, 2, 2, wires=2, quiet=True))      # one outside signer
controls(check, [(r, t, [guarded(f)] * 3) for r, t, f in ROWS if not only or r in only], [(r, t, [guarded(f) for f in fs]) for r, t, fs in IDLE if not only or r in only], honest, Stage)
print("   kits for the digits of a lasting key: %s; places read, of 180: x_2 %s and %s, x_1 %s; lists L of cheaters taken: %d; reflected MACs taken: %s; ring keys that showed after a sum over two views: %d of %d; lists with a false e'* on which an honest key or a response showed: %d of %d; releases on a false own commitment: %s; Takes after a first and a second restart: %s" % (
    lasting.kits[3:6], digits.got, full_makers.got[:6], one_maker.got[:6], len(untrue_take.taken), reflected.taken, sum(two_views.keys), len(two_views.keys), sum(false_open.keys), len(false_open.keys), false_entry.signed, salt_back.taken))

print("3. The valuation of w on a false D")
s = big(Stage(5))
lam = s.rand((2 * 10 ** 6,), s.p.n)
w = cut(s.p.W.by(cells(s, 64 * 3), lam), s.p.n)      # an error in digit 63, against the guess 0
a = ~(w[..., 0] >> U(63)).any(1)
b = a & ~(w[..., 1] & U(1)).any(1)
check("of %d keys %d pass digit 63 and %d digit 64, against %.0f and %.0f" % (len(lam), a.sum(), b.sum(), len(lam) / 2 ** 8, len(lam) / 2 ** 16), abs(a.sum() * 256 / len(lam) - 1) < 0.05 and 10 < b.sum() < 60)


def counted(net):
    """The test behind the lasting key, on messages and under all rules: an error in digit 'at' of D, and a guess of digit t of lambda beside its true lower digits."""
    (s, D), got = world(net, ["rrr", "rrr"], 2), []
    for slot, (t, at) in enumerate(((0, 63), (40, 63), (43, 60))):
        for wrong in (0, 1):
            guess = limbs(ints(s.B.items[wrong].lv[slot, 0]) % 2 ** (t + 1) ^ np.eye(8, dtype=int)[slot].astype(object) * wrong << t)
            xi = lambda x, y: got.append(any(((rise(s, seen(y)[r]) - ints(y.own(l, "xi", 0))) % 2 ** (at + t - 62)).any() for r, l in enumerate(C)) == wrong) or x
            false(s, D, 2 ** (at - 57), [(wrong, slot, wrong, slot)], xi=xi, e=lambda e, y, i: (cut(sub(e[0], s.p.W.mul(guess, cells(s, 2 ** (at - 57)))), s.p.n), e[1]))
    return sum(got)


n = sum(counted(Stage(20 + i)) for i in range(3))
check("on messages the sums of four cheaters tell right guesses of digits 0, 40 and 43 of lambda from wrong ones: %d of 18" % n, n == 18)

print("4. Outside the model: a copy of the honest signer, a salt that repeats and a known own key")


def salted(copy):
    """The signers stand outside. The request of one hand-off is taken twice, by a copy from after Salts or after Salts that give the same bytes again."""
    def run(net, fault):
        s = out(net)
        D, h = s.request(S3, *stock(s, ["pp", "pp"])), s.sign[2]
        keep = h.salt
        must(s.hand(D) and s.take(D))
        x = play(s, D, b"a", ONE)
        if copy and fault: h.salt, h.pools, h.lists, h.ok = keep, {}, {}, set()
        if not copy and fault: h.fresh = lambda size: keep.salt
        if not copy: h.salts(key=keep.K.name, coins=8)
        s.take(D, [2])
        return key_from(s, x.z.get(0), play(s, D, b"b", [(0, 0, 1, 0)]).z.get(0))
    return run


def copied(net, copies):
    s, D = world(net, ["rpp"])
    o, runs = s.sign[8].pools[D.hid], []
    keep = dict(o.mark)
    for adv in ({}, dict(W=lower()), dict(e=lambda e, y, i: (e[0], e[1] ^ runs[0].e[0][1] ^ runs[1].e[0][1]), sums=own_k)):
        o.mark, D.coin = dict(keep) if copies else o.mark, 0
        runs.append(play(s, D, b"m", [(0, 0, 0, 0), (0, 1, 0, 1)], adv))
        if 0 not in runs[-1].e: return False
    return key_from(s, runs[0].z.get(1), play(s, D, b"m2", [(0, 1, 0, 1)]).z.get(0))


def other(net, copies):
    s, D = world(net, ["ppp", "ppp"])
    Play(s, D, b"m", ONE)
    o = s.sign[8].pools[D.hid]
    keep, x = dict(o.mark), play(s, D, b"a", [(0, 1, 0, 1)])
    o.mark = keep if copies else o.mark
    return key_from(s, x.z.get(0), play(s, D, b"b", [(0, 1, 1, 1)]).z.get(0))


def own_key(net, known):
    s = big(net, turns=True)
    D = s.turned(4, S5, s.attempts(ALL, 3, 1), s.kits(ALL, 3, ["..."]), [0], [0])
    key = lambda j: pair_of(s, j, ("holder", 8)) if j != 8 else s.hold[8].keys[s.kid].own if known else bytes(32)
    x = (s.hold[8].hand(req=D.req)["rows"]["s1", 0] + sum(s.p.r(net, key(j), s.kid, D.hid, 8, j, "s1", 0) for j in S5)) % q
    return (centre(qweights([a + 1 for a in C + [8]], [0])[0] @ np.array([s.hold[c].keys[s.kid].point for c in C] + [x]) % q, q) == s.secret[s.kid].s[:1280]).all()


for what, f in (("a copy after Salts, one resumption", salted(True)), ("a salt that repeats", salted(False)), ("a copy after List, another free attempt, one resumption", other),
                ("a copy after List, a list of two positions, two resumptions and a second approval", copied), ("a known own key, one hand-off", own_key)):
    n = [sum(bool(f(Stage(10 + i), x)) for i in range(3)) for x in (False, True)]
    check("%s: s_1 in %d of 3 runs without it and %d with it" % (what, *n), n == [0, 3])
sys.exit(1 if bad else 0)
