"""Frazil with few signers: labels, blinds, approvals, deposits and sources (proofs/frazil-alone.md, sections 2 and 5; security/randomness-seeds.md).

Run:  python3 attacks-frazil-few-signers.py   (about three minutes on four cores)

Plays on the parties of ../variants/_moulin_alone_parties.py, which take messages, at the sizes of ML-DSA-65 on row 3s. Set-ups, the dealer, and the gates and check of a batch are ideal.
Here points of rings lie in GR(2^n, 4), so that nine holders fit, and noise comes from a private seed on 48 bytes and the own key.
Each play stands beside a control, which makes the same move under all rules or without the value that the play is granted. Only functions named judge read the truth, apart from what a line says it grants.
"""
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
PARTIES = importlib.import_module("_moulin_alone_parties")      # it sets row 3s, so it comes first
globals().update({k: v for k, v in vars(PARTIES).items() if not k.startswith("_")})
import _frazil_values as V      # noqa: E402

bad, GAP, KEY = [], PP // 3, KEYS[0]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def gmul4(a, b, n):
    """Products in GR(2^n, 4), modulo x^4 + x + 1."""
    p = [sum(a[..., i] * b[..., k - i] for i in range(4) if 0 <= k - i < 4) % 2 ** n for k in range(7)]
    return np.stack([p[0] - p[4], p[1] - p[4] - p[5], p[2] - p[5] - p[6], p[3] - p[6]], -1) % 2 ** n


gpoint4 = lambda j: np.array([j >> i & 1 for i in range(4)])


@lru_cache(None)
def gweight4(j, among, n):
    r = gpoint4(1)
    for u in set(among) - {j}:
        d, e, inv = (gpoint4(u) - gpoint4(j)) % 2 ** n, 15 * 16 ** (n - 1) - 1, gpoint4(1)
        while e:
            inv, d, e = gmul4(inv, d, n) if e & 1 else inv, gmul4(d, d, n), e >> 1
        r = gmul4(r, gmul4(gpoint4(u), inv, n), n)
    return r


PARTIES.gmul, PARTIES.gweight = gmul4, gweight4


class Holder4(Member):
    def term(s, L, use, i, wire, count=0, m=0):
        one = use == "seed" and isinstance(wire, tuple) and not s.forms("the bit in a label")
        return super().term(L, use, i, wire[0] if one else wire, count, m)

    def rhat(s, k): return super().rhat(k) + s.off

    def source(s, size):
        """Fresh bytes. A known source shows them, and one that repeats starts again at a restart."""
        s.drawn.append(s.tape.bytes(size) if s.tape else s.net.rng.bytes(size))
        return s.drawn[-1]

    def fresh(s, size=32): return s.source(size)

    def commit(s, attempt):
        if s.held(attempt) and s.items[attempt]["state"] == "held":
            s.used[attempt] = s.source(48)
            s.rng = noise(s.used[attempt], s.own_key, s.j, attempt)
            s.kept[attempt] = dict(s.items[attempt]) if s.corrupt else None
        return super().commit(attempt=attempt)


def noise(fresh, own, j, attempt): return np.random.default_rng(list(H("private", fresh, own, j, attempt)))


class Group(World):
    """chosen may name the nonce of an attempt, for a play that waits for a draw."""

    def __init__(W, net, M, f, T, four, corrupt, panels=None):
        super().__init__(net, M, f, T, four, set(corrupt), 10 ** 6)
        W.C, W.chosen, W.moved = Consts(3, f, *panels, comb(M, f)) if panels else W.C, None, 0      # moved is the amount by which a fault moves the sum of Mask
        for p in W.p.values():
            p.__class__, p.drawn, p.used, p.tape, p.kept, p.off = Holder4, [], {}, None, {}, 0
            first = p.source(32)
            p.own_key = H("own", first, [x.tolist() for x in p.keys[W.kid]["lanes"]] if p.forms("the share in the own key") else 0)

    def outputs(W, run):
        rid, C = run["rid"], W.C
        if rid not in W.made:
            out = super().outputs(dict(run, counts=(0,) + tuple(run["counts"][1:])))
            rng, val = np.random.default_rng(list(H(W.secret, rid, "nonces"))), Seeds(W.setups[run["su"]][0], None)
            for a in range(run["counts"][0]):
                lab = rid, "attempt", a
                x = W.truth[lab] = W.chosen(lab) if W.chosen else C.nonce(rng)
                e = (KEY.u(x) - val.src((lab, "r"), 256, 2 ** C.n)) % 2 ** C.n
                for j in W.all:
                    out[j]["attempt", a] = dict(eu=e)
                for part, m, v in (("x1", C.n, x[:1280]), ("x2", C.n2, x[1280:])):
                    r = [rng.integers(0, 2 ** m, (len(v), 4)) for _ in range(W.f)]
                    for j in W.all:
                        y = reduce(lambda t, c: gmul4(t + c, gpoint4(j), m), r, np.zeros((len(v), 4), np.int64))
                        y[:, 0] += v
                        out[j]["attempt", a][part] = y % 2 ** m
        return W.made[rid]


def group(seed, drop, four, M, f, T, corrupt, panels=None):
    W = Group(Net(seed, drop), M, f, T, four, corrupt, panels)
    return W, Desk(W)


class Stock:
    """Items for one signer set under one blind."""

    def __init__(s, c, S, size=(4, 4, 4), **how): s.c, s.S, s.size, s.how, s.blind, s.left, s.n = c, S, size, how, None, [[], [], []], 0

    def get(s, kind):
        if not s.left[kind]:
            got = s.c.batch(s.S, s.size, s.blind, **s.how)
            s.blind = got[0]
            [x.extend(y) for x, y in zip(s.left, got[1:])]
        return s.left[kind].pop(0)

    def run(s, lies=(), n=1, **more):
        """One list with all its positions in one step, up to their bodies, with a lie for each step. Gives the run, or None at a refusal."""
        s.n += 1
        pos, coin = more.pop("pos", None) or [(s.get(0), s.get(1)) for _ in range(n)], more.pop("coin", None) or s.get(2)
        R = s.c.start(more.pop("msg", b"m%d" % s.n), coin, pos, **more)
        for t, lie in enumerate((list(lies) + [None] * 3)[:2 + R["four"]] if R else ()):
            if t == 1:
                R["sum"] = dict(R["next"]["D"])
            if not s.c.step(R, len(pos) * (t == 0), lie and (lambda reply: lie(R, reply))):
                return None
        return R


def first(c, R): return next((i for i in sorted(R["bodies"]) if c.open(R, i)), None)
def judge_refused(c, R): return not c.W.truth[c.rec[R["pos"][0][1]]["lab"]][c.W.C.first((R["sum"][0] - c.W.moved) % PP)]
def judge_opened(c, R): return R["z"].get(0) is not None and abs(R["z"][0] - c.W.C.d1 * c.W.truth[c.rec[R["pos"][0][0]]["lab"]][:1280]).max() < 24 * c.W.C.d1
def judge_value(W, c, x, slot, m=0): return (lambda v: v.src((c.rec[x]["lab"], slot), 6, m) if m else v.ksrc((c.rec[x]["lab"], slot)))(Seeds(W.setups[W.su][0], None))


def refusals(st, lies, count=16):
    """Of the refused responses in so many lists, those that opened."""
    runs = [R for R in (st.run(lies) for _ in range(count)) if R and judge_refused(st.c, R)]
    return sum(bool(st.c.open(R, 0)) and judge_opened(st.c, R) for R in runs), len(runs)


def false_number(st, lam):
    def move(R, reply):
        reply["D"][0] = (reply["D"][0] - GAP) % PP
        R["four"] or mend(R, reply)

    def mend(R, reply): reply["e"][0] = ints((np.array(reply["e"][0], object) - lam * GAP) % PP)
    return refusals(st, [None, move, mend])


def swapped(st, lam): return refusals(st, [None, None, lambda R, reply: reply["ek"].update({0: reply["ek"][0] ^ lam})])


def picked_coin(st, lam, count=12):
    """The coordinator reports the coin (1, 7). Counts signatures on the challenge that this coin gives."""
    c, hits = st.c, 0
    for _ in range(count):
        def pick(R, reply):
            R["gap"], reply["kappa"] = [reply["kappa"][0] ^ 1, reply["kappa"][1] ^ 7], [1, 7]
            R["four"] or mend(R, reply)

        def mend(R, reply): reply["e2"] ^= kmul(lam[0], R["gap"][0]) ^ kmul(lam[1], R["gap"][1])
        R = st.run([pick, None, mend])
        if R and c.open(R, 0):
            sig = c.finish(R, 0)
            hits += bool(sig) and sig[:48] == KEY.pick(R["mu"], c.held[R["pos"][0][0]]["w"], H([1, 7], R["d1"], 0))[2]
    return hits


# 1. One label for both seeds
def roots(a, b, c):
    """The roots of a x^2 + b x + c in GF(2^256), for a and b not zero, by linear algebra over GF(2)."""
    want, rows = kmul(kmul(a, c), kinv(kmul(b, b))), {}
    for i in range(256):
        v, tag = kmul(1 << i, 1 << i) ^ 1 << i, 1 << i
        while v and v.bit_length() in rows:
            v, tag = v ^ rows[v.bit_length()][0], tag ^ rows[v.bit_length()][1]
        rows.update({v.bit_length(): (v, tag)} if v else {})
    y = 0
    while want and want.bit_length() in rows:
        want, y = want ^ rows[want.bit_length()][0], y ^ rows[want.bit_length()][1]
    return set() if want else {kmul(t, kmul(b, kinv(a))) for t in (y, y ^ 1)}


def echelon(rows):
    """Reduced rows over GF(2^256), by the column of their pivot. The last entry is the right side."""
    out = {}
    for r in rows:
        for col, p in out.items():
            r = [x ^ kmul(r[col], y) for x, y in zip(r, p)]
        col = next((i for i, x in enumerate(r[:-1]) if x), None)
        if col is not None:
            r = [kmul(kinv(r[col]), x) for x in r]
            out = {k: [x ^ kmul(p[col], y) for x, y in zip(p, r)] for k, p in out.items()} | {col: r}
    return out


def candidates(W, c, R, b):
    """Values of the blind that fit the sums of the two terms of each honest signer. The unknowns for an owner are the sum of its seeds, both factors, a factor times the blind, and the blind."""
    S, k, among = R["S"], R["pos"][0][1], W.bad + (0,)
    item, O, e, found = lambda p: p.items[k], c.rec[k]["O"], R["ek"], []
    part = lambda fn, j: reduce(int.__xor__, (kmul(klag(u, among, j), fn(W.p[u])) for u in W.bad))
    for n, l in enumerate(S):
        rows = []
        for j in set(S) - set(W.bad):
            t, phi, L, LO = R["opened"][0][j][0], klag(0, among, j), klag(j, S), klag(j, O)
            gap = t[n] ^ t[len(S) + n]
            for u, bit in ((u, bit) for u in W.bad for bit in (0, 1)):
                if u in S:      # pads among signers, which cancel only between honest ones
                    p = W.p[u]
                    wire = l if "the bit in a label" in W.net.drop else (l, bit)
                    gap ^= kval(p.layer(W.kid, W.su, j), (("seed", R["bodies"][0]["d"], 0, wire), W.kid, min(u, j), max(u, j)))
                else:           # hand pads
                    gap ^= kval(W.p[u].layer(W.kid, W.su, j), ("hand", W.kid) + k + (("b", l, bit), u, j))
            seeds = part(lambda p: p.kk(item(p), ("s", l, 0), l) ^ p.kk(item(p), ("s", l, 1), l), j)
            near, far = (part(lambda p: p.betak(item(p), l, x), j) for x in (b, 1 - b))
            lam = part(lambda p: p.kk(p.blind(item(p)), 2), j)
            a = part(lambda p: p.ak(item(p)) ^ p.kk(p.blind(item(p)), 2) * b, j) ^ kmul(phi, e)      # the point of a' + b lambda', whose value is the reply
            right = gap ^ kmul(L, seeds ^ kmul(e, near ^ far)) ^ kmul(LO, kmul(near, a) ^ kmul(far, a ^ lam))
            rows.append([kmul(L, phi), kmul(phi, kmul(L, e) ^ kmul(LO, a)), kmul(phi, kmul(L, e) ^ kmul(LO, a ^ lam)), kmul(LO, kmul(phi, phi)), kmul(LO, kmul(phi, far)), right])
        if l in W.bad:
            rows.append([1, 0, 0, 0, 0, reduce(int.__xor__, W.p[l].seeds(item(W.p[l]), True))])
        got = echelon(rows)
        if 4 in got:
            found.append({got[4][5]})
        elif set(got) == {0, 1, 2, 3}:      # one free value: the product of the factor and the blind gives a quadratic
            (g, x), (h, y) = got[2][4:], got[3][4:]
            found.append(roots(g, x ^ h, y))
    return found


def one_label(a):
    """Two true lists, and then lists on swapped seeds. Gives the values of the blind that fit after each list, whether the one that is left is true, and the refused responses that opened. With no such value the play swaps by a guess."""
    (M, f, S, corrupt), drop = a
    W, c = group(M + len(S), drop, 1, M, f, len(S), corrupt)
    st, found, sizes = Stock(c, S, (4, 4, 4)), [], []
    for _ in range(2):
        R = st.run([None, None, lambda R, reply: R.update(ek=reply["ek"][0])])
        found += candidates(W, c, R, c.open(R, 0))
        left = set.intersection(*found) if found else set()
        sizes.append(len(left) if found else "all")
    guess = left.pop() if left else next((x for some in found for x in some), 1)
    return guess == judge_value(W, c, st.blind, 2), swapped(st, guess), sizes


# 2. A wire on two blinds
def wait_for_zero(W, c, coin, k, seed):
    """The ideal batch draws messages and nonces until <c, u-hat> is zero, for the challenge that the true coin will give on the commitment zero."""
    def choose(lab):
        C, a, w, val = W.C, (H("last", lab[0]),) + lab[1:], np.zeros(1536, np.int64), Seeds(W.setups[W.su][0], None)
        r, fixed = val.src((lab, "r"), 256, 2 ** C.n), val.src((lab, "r"), 256, 2 ** C.n, to=PP, mod=PP, coin=False)
        s, x, tab, kappa = V.state("zero", seed), np.zeros(2816, np.int16), V.tables(C), [judge_value(W, c, coin, i) for i in (0, 1)]
        for t in range(999):
            W.msg = b"m%d" % t
            mu = message_representative(KEY.pk, W.msg)
            ch = KEY.pick(mu, w, H(kappa, H("list", W.kid, c.rec[k]["S"], mu, coin, [(H(a, w.tolist()), k)]), 0))[3]
            W.draws += until_zero(s, tab[0], tab[1], x, times(ch, KEY.s).astype(np.int16), 2 ** C.n)
            e = (KEY.u(x.astype(np.int64)) - r) % 2 ** C.n
            if int(ch.astype(object) @ (fixed + scaled(e, 2 ** C.n, PP, 2 ** (C.n - 1) + 0 * e))) % PP == 0:
                return x.astype(np.int64)
    return choose


@V.njit
def until_zero(s, keep, to, x, nu, m):
    n = 1
    V.nonce(s, keep, to, x)
    while V.number(x, nu) % m:
        n += 1
        V.nonce(s, keep, to, x)
    return n


def two_blinds(a):
    """An attempt under one blind, and kit and coin under another or the same. A cheater among the signers sees whether its own key shows."""
    four, M, seed, drop, apart, wait = a
    f = M // 2
    S = tuple(range(1, f + 2))
    W, c = group(seed, drop, four, M, f, f + 1, S[:f])
    c.tell_w = lambda x, tell=c.tell_w: (c.held[x].update(w=np.zeros(1536, np.int64)), tell(x))
    blind, _, (k,), (coin,) = c.batch(S, (0, 1, 1))
    W.msg, W.draws, W.chosen = b"m", 0, wait_for_zero(W, c, coin, k, a) if wait else None
    x = c.batch(S, (1, 0, 0), None if apart else blind)[1][0]
    R = Stock(c, S).run(pos=[(x, k)], coin=coin, msg=W.msg)
    return "refused" if R is None else int(ints(R["xp"][1]) == ints(W.p[1].pp(W.p[1].items[k], ("x", 1), 1, True))), W.draws


def chance_of_zero(M):
    """The chance that <c, u> is zero, from the characteristic functions of the tables, times that for the sum of the roundings."""
    C, s, out = consts(M // 2, M), V.state("chance"), []
    at, sign, auto, k = np.zeros(49, np.int64), np.zeros(49, np.int32), np.zeros(128, np.int64), np.arange(2 ** 11) * 2 * np.pi / 2 ** C.n
    for _ in range(16):
        V.admitted(s, at, sign, auto)
        ch = np.zeros(256, np.int64)
        ch[at] = sign
        nu, phi = times(ch, KEY.s), np.ones(len(k))
        for t, w, part in ((C.tab[0], 1, nu[:1280]), (C.tab[1], 2, nu[1280:])):
            for v, n in zip(*np.unique(abs(part), return_counts=True)):
                phi *= (np.cos(np.outer(k * w * v, t.xs)) @ t.p) ** n
        out.append((2 * phi.sum() - 1) / 2 ** C.n)
    return np.mean(out) / sqrt(2 * np.pi * 49 * (comb(M, M // 2) + 1) / 12)


def guess_of_gamma():
    """The share of keys and admitted challenges on which <cc*, Gamma> takes the best single value, from a window around it, and the same for the difference under two keys."""
    rng, s, all_, apart, last = np.random.default_rng(9), V.state("guess"), [], [], KEY.gam
    at, sign, auto = np.zeros(49, np.int64), np.zeros(49, np.int32), np.zeros(128, np.int64)
    while len(all_) < 2 ** 18:
        key = rng.integers(-4, 5, 2816)
        gam = (star(key[:1280], key[:1280]) + WG * star(key[1280:], key[1280:]))[:128]
        for _ in range(64 if gam[0] <= CAPS[0] and (gam[1:] ** 2).sum() <= CAPS[1] else 0):
            V.admitted(s, at, sign, auto)
            all_.append(49 * gam[0] + 2 * auto[1:] @ gam[1:])
            apart.append(all_[-1] - 49 * last[0] - 2 * auto[1:] @ last[1:])
        last = gam if gam[0] <= CAPS[0] and (gam[1:] ** 2).sum() <= CAPS[1] else last
    return [(abs(np.array(x) - np.median(x)) < 2 ** 15).mean() / 2 ** 16 for x in (all_, apart)], len(np.unique(np.array(all_) % 16))


# 3. Approvals
def sets(a):
    """Each honest host approves one list for the message. The cheaters sign with fresh honest holders each time. Gives distinct valid signatures, releases, and whether one more list starts."""
    four, M, f, T, named = a
    W, c = group(M + T, (), four, M, f, T, range(1, f + 1))
    good, sigs, releases = W.all[f:], set(), 0
    of = lambda some: (W.bad + tuple(some), (W.bad + tuple(some) + tuple(j for j in good if j not in some))[:2 * f + 1])
    all_ = [of(good[i:i + T - f]) for i in range(0, len(good) - T + f + 1, T - f)]
    [W.p[j].approve(W.kid, b"m", all_[0][0] if named else None) for j in good]
    for S, O in all_ + [of(good[-(T - f):] if len(good) % (T - f) else good[:T - f])]:
        R = Stock(c, S, (7, 7, 1), O=tuple(sorted(O))).run(n=7, msg=b"m", approve=False)
        if R:
            i = first(c, R)
            releases += i is not None
            sigs.add(i is not None and c.finish(R, i))
    return len(sigs - {None, False}), releases, R is not None


# 4. Blinds that show
def slips(a):
    """The move with the true part of the blind, with a guess of it, or with the true part of a blind that lists no longer read."""
    four, which, how = a
    W, c = group(40 + four, (), four, 5, 2, 3, (4, 5))
    st = Stock(c, (1, 2, 3), (10, 10, 10))
    st.left[0].insert(0, st.get(0))
    value = lambda: dict(number=lambda: judge_value(W, c, st.blind, "a", PP), bits=lambda: judge_value(W, c, st.blind, 2), coin=lambda: [judge_value(W, c, st.blind, i) for i in (0, 1)])[which]()
    lam = value()
    if how == "guess":
        lam = dict(number=np.arange(1, 7).astype(object), bits=5, coin=[5, 6])[which]
    if how == "new":
        st = Stock(c, (1, 2, 3), (10, 10, 10))
    return dict(number=false_number, bits=swapped, coin=picked_coin)[which](st, lam)


def after_a_drop(a):
    """The callers of the honest holders drop the blind, or keep it. Gives whether a list on the old items starts, and whether a batch on the old blind passes."""
    four, drop = a
    W, c = group(43 + four, (), four, 5, 2, 3, (4, 5))
    st = Stock(c, (1, 2, 3))
    st.left[0].insert(0, st.get(0))
    [W.p[j].spend(item=st.blind) for j in (1, 2, 3) if drop]
    return st.run() is not None, c.batch((1, 2, 3), (1, 1, 1), st.blind) is not None


def unequal(a):
    """One honest signer rounds the mask of each kit one lower than the others, and the play knows which one. This adds a multiple of the blind to e, which follows from the places of this signer and the cheaters.
    The keys then show on a number that is false by this multiple. Gives it as a share of the circle, and the refused responses that open."""
    four, j, corrupt, off, count = a
    W, c = group(45 + four, (), four, 5, 2, 3, corrupt)
    st, L, LO, among = Stock(c, (1, 2, 3), (10, 10, 10)), lagrange(j, (1, 2, 3), PP), lagrange(j, W.all, PP), (0,) + corrupt
    W.p[j].off, W.moved, by = -off, -off * L, LO * lagrange(0, among, PP, j) % PP

    def move(R, reply):
        reply["D"][0] = (reply["D"][0] + L - by) % PP
        R["four"] or mend(R, reply)

    def mend(R, reply):
        known = sum(lagrange(u, among, PP, j) * W.p[u].pp(W.p[u].items[st.blind], "a") for u in corrupt)
        reply["e"][0] = ints((np.array(reply["e"][0], object) + LO * known) % PP)
    return by / PP, refusals(st, [None, move, mend], count)


# 5. Deposits
def spoiled(a):
    """Lists of one position on true replies. Helper 5 has moved one entry of its deposit for the blind, or the coordinator lists with no deposit from it, or signer 1 moves its share of e.
    Counts the lists in which the keys of the signers show, as the key of signer 1 tells, the refusals, and the lists whose attempt a second list can take."""
    four, how = a
    W, c = group(50 + four, (), four, 5, 2, 3, (1, 5))
    st, parts, opened, shown = Stock(c, (1, 2, 3), (10, 10, 10)), W.p[5].parts, W.p[1].opened, 0
    moved = lambda v: (v + (np.arange(128) == how)[:, None]) % PP
    W.p[5].parts = lambda x, kind, *more: {n: moved(v) if kind == "blind" else v for n, v in parts(x, kind, *more).items()}
    W.p[1].opened = lambda *x: (opened(*x) + (how == "signer")) % PP
    c.helpers = (4,) if how == "missing" else None
    for _ in range(30):
        R = st.run()
        shown += ints(R["xp"][1]) == ints(W.p[1].pp(W.p[1].items[R["pos"][0][1]], ("x", 1), 1, True))
    refused = len(W.net.refused)
    return shown, refused, int(st.run(pos=[(R["pos"][0][0], st.get(1))]) is not None)


def new_desk(a):
    """A coordinator that has taken all deposits starts again with its records of batches and commitments, and with no deposit. Counts the lists that start."""
    four, drop = a
    W, c = group(60 + four, drop, four, 5, 2, 3, ())
    blind, *items = c.batch((1, 2, 3), (4, 4, 4))
    [c.each(x, i) for x in [blind] + sum(items, []) for i in (4, 5)]
    new = Desk(W)
    new.held, new.rec = c.held, c.rec
    return sum(new.start(b"m%d" % i, coin, [(x, k)]) is not None for i, (x, k, coin) in enumerate(zip(*items)))


# 6. Sources and disks
def known_source(a):
    """All bytes that holder 3 draws after the set-up and the deal are known. It fills panels of Commit with the two cheaters. Gives the releases after which s1 signs, or None after 12."""
    four, S, drop = a
    W, c = group(70 + four, drop, four, 5, 2, 3, (1, 2), (3, 5))
    st, C, hit, rows, right = Stock(c, S, (5, 5, 5)), W.C, W.p[3], [[] for _ in range(5)], [[] for _ in range(5)]
    count = lambda start, n: len(range(start, n, 5))
    for releases in range(1, 13):
        R = next(R for R in iter(st.run, 0) if R and c.open(R, 0))
        x, (public, _, _, ch, _) = R["pos"][0][0], c.pick(R, 0)
        start = -x[2] % 5      # the panel of these places is 1, 2, 3
        draws = lambda j, rng: [rng.normal(0, C.V1 ** .5, count(t, 1280)) for t in range(start + 1) if (j - 1 - x[2] - t) % 5 < 3][-1]
        known, terms = 0, 0
        for j in W.bad:
            p = W.p[j]
            term = gmul4(p.kept[x]["x1"][start::5] * C.k1 % 2 ** C.n, gweight4(j, (1, 2, 3), C.n), C.n)[:, 0]
            known, terms = known + np.rint(Q * term / 2 ** C.n + draws(j, noise(p.used[x], p.own_key, j, x))).astype(np.int64), terms + term
        e = draws(3, noise(hit.used[x], H("own", hit.drawn[0], 0), 3, x))
        left = np.array([centre((R["z"][0] - public)[start::5] - known - np.rint(Q * ((C.k1 * v - terms) % 2 ** C.n) / 2 ** C.n + e).astype(np.int64), Q) for v in range(-15, 16)])
        best = left[abs(left).argmin(0), np.arange(left.shape[1])]
        for i, v in zip(range(start, 1280, 5), best):
            rows[i // 256].append(rotations(ch)[i % 256])
            right[i // 256].append(v)
        if min(map(len, rows)) >= 256:
            got = [np.linalg.lstsq(np.array(m, float), np.array(v, float), rcond=None)[0] for m, v in zip(rows, right)]
            if V.signs(KEY, np.rint(np.concatenate(got)).astype(np.int64)):
                return releases


def restored(a):
    """After a release holder 3 starts on its disk from before the batch, and is handed the recorded request, replies and list, with a new approval of the message. Gives whether it joins and whether it takes the list."""
    four, repeats = a
    W, c = group(80 + four, (), four, 5, 2, 3, (1, 2))
    W.p[3].tape = np.random.default_rng(1)
    st, p = Stock(c, (1, 2, 3), (10, 10, 10)), W.p[3]
    R = next(R for R in iter(st.run, 0) if R and c.open(R, 0))
    p.restart()
    p.tape, x = np.random.default_rng(1 if repeats else 2), R["pos"][0][0]
    p.salt(kid=W.kid, su=W.su)
    joins = bool(p.join(**c.req))
    if joins:
        p.passed(c.run["rid"], W.outputs(c.run)[3])
        p.commit(attempt=x), p.take(attempt=x, w=c.held[x]["w"])
    p.approve(W.kid, R["msg"])
    return joins, p.start(kid=W.kid, S=R["S"], message=R["msg"], coin=R["coin"], pos=R["pos"]) is not None


def both(task, jobs): return V.spread(task, jobs)


until_zero(V.state(0), *V.tables(consts(1, 3)), np.zeros(2816, np.int16), np.zeros(2816, np.int16), 2)
print("1. Four rounds, one label for the pads of both seeds, all helpers corrupt: values of lambda' that fit after one and two true lists; lambda' shows; refused responses that then open | with the bit in the label")
rows = [(3, 1, (1, 2), (3,)), (5, 2, (1, 2, 3), (4, 5)), (7, 3, (1, 2, 3, 4), (5, 6, 7)), (9, 4, (1, 2, 3, 4, 5), (6, 7, 8, 9)), (5, 2, (1, 2, 3, 4), (1, 5)), (7, 3, (1, 2, 3, 4, 5), (1, 6, 7)), (7, 3, (1, 2, 3, 4), (1, 6, 7))]
got = both(one_label, [(r, d) for r in rows for d in (("the bit in a label",), ())])
for (M, f, S, corrupt), a, b, want in zip(rows, got[::2], got[1::2], (0, 0, 1, 1, 1, 1, 0)):
    more = "" if set(range(1, M + 1)) - set(S) <= set(corrupt) else ", but one helper is honest"
    check(f"{len(S)} of {M}, f = {f}{more}: {a[2][0]}, {a[2][1]}; {a[0]}; {a[1][0]} of {a[1][1]} | {b[0]}; {b[1][0]} of {b[1][1]}", a[0] == want and a[1][0] == want * a[1][1] and a[1][1] > 0 and not b[0] and b[1][0] == 0 < b[1][1])
print("2. An attempt and its kit on two blinds: lists in which the key of a cheater shows, if <c, u-hat> is zero (the play waits for such a draw) and on other draws")
for four, M in ((1, 3), (0, 3), (1, 5), (0, 5)):
    jobs = [(four, M, i, drop, apart, wait) for drop, apart, wait in ((("one blind",), 1, 1), (("one blind",), 1, 0), ((), 1, 1), ((), 0, 0)) for i in range(4)]
    got = both(two_blinds, jobs)
    zero, other, rule, same = ([x[0] for x in got[i:i + 4]] for i in range(0, 16, 4))
    draws = sum(x[1] for x in got[:4] + got[8:12]) / 8
    check(f"{('three', 'four')[four]} rounds among {M}: {sum(zero)} of 4 and {sum(other)} of 4 | under the rule {rule.count('refused')} of 4 refused at List; on one blind it shows in {sum(same)} of 4; "
          f"one draw in 2^{log2(draws):.1f} was zero, against 2^{-log2(chance_of_zero(M)):.1f} computed", zero == same == [1] * 4 and other == [0] * 4 and rule == ["refused"] * 4 and abs(log2(draws * chance_of_zero(M))) < 1)
(share, apart), classes = guess_of_gamma()
check(f"a guess of <cc*, Gamma> is right once in 2^{-log2(share):.1f}, and one of its difference under two keys once in 2^{-log2(apart):.1f}, over 4,096 keys and 64 admitted challenges for each; over all keys {classes} residues modulo 16 occur, and under each key one parity",
      19 < -log2(share) < 19.5 < -log2(apart) < 20 and classes == 16)
print("3. Each honest host approves one list for a message: signatures; releases in all; whether a further list starts | if the approval names the signers")
rows = [(1, 5, 2, 3), (0, 5, 2, 3), (1, 6, 2, 4), (1, 7, 2, 4), (1, 7, 3, 4)]
got = both(sets, [r + (named,) for r in rows for named in (0, 1)])
for (four, M, f, T), a, b in zip(rows, got[::2], got[1::2]):
    check(f"{('three', 'four')[four]} rounds, {T} of {M}, f = {f}, where (M - f)/(T - f) is {(M - f) / (T - f):.1f}: {a[0]}; {a[1]}; {a[2]} | {b[0]}; {b[1]}; {b[2]}", a[1] == (M - f) // (T - f) >= a[0] > 1 and b[1] == 1 and not a[2] and not b[2])
print("4. The play is granted a part of the blind, at 3 of 5 with honest signers: what opens | with a guess in its place | on items of another blind")
rows = [(1, "number"), (0, "number"), (1, "bits"), (1, "coin"), (0, "coin")]
got = both(slips, [r + (how,) for r in rows for how in ("true", "guess", "new")])
for (four, which), a, b, d in zip(rows, got[::3], got[1::3], got[2::3]):
    form = ("three", "four")[four]
    if which == "coin":
        check(f"{form} rounds, lambda'': signatures on the coin that the coordinator picked, in 12 lists: {a} | {b} | {d}", a > 1 and b == d == 0)
    else:
        check(f"{form} rounds, {dict(number='lambda', bits='lambda' + chr(39))[which]}: refused responses that open: {a[0]} of {a[1]} | {b[0]} of {b[1]} | {d[0]} of {d[1]}", a[0] > a[1] / 2 and b[0] == d[0] == 0 < min(b[1], d[1]))
got = both(after_a_drop, [(four, drop) for four in (1, 0) for drop in (0, 1)])
for four, a, b in zip((1, 0), got[::2], got[1::2]):
    check(f"{('three', 'four')[four]} rounds, a list on items of this blind starts, and a batch on it passes: {a[0]}, {a[1]} | after the signers have dropped it: {b[0]}, {b[1]}", a == (True, True) and b == (False, False))
print("   No blind is granted, but one honest signer of 1, 2 and 3 rounds a mask one lower, which the play knows: the share of the circle by which the number is false; refused responses that open | all round alike")
rows = [(four, j, corrupt) for j, corrupt in ((3, (2, 4)), (1, (2, 4)), (3, (4, 5))) for four in (1, 0)]
got = both(unequal, [r + (off, 24) for r in rows for off in (1, 0)])
for (four, j, corrupt), (by, a), (_, b) in zip(rows, got[::2], got[1::2]):
    check(f"{('three', 'four')[four]} rounds, signer {j}, cheaters {corrupt[0]} and {corrupt[1]}: {by:.3f}; {a[0]} of {a[1]} | {b[0]} of {b[1]}", (a[0] > 0) == (2 in corrupt) and b[0] == 0 < min(a[1], b[1]))
rows = [(j, corrupt) for corrupt in combinations(range(1, 6), 2) for j in (1, 2, 3) if j not in corrupt]
works = [(j, corrupt) for (j, corrupt), (_, a) in zip(rows, both(unequal, [(1,) + r + (1, 16) for r in rows])) if a[0]]
check(f"four rounds, of all {len(rows)} places of this signer and two cheaters, refused responses open at {len(works)}, each with a cheater among the signers", 0 < len(works) < 9 and all(min(c) < 4 for _, c in works))
print("5. Deposits, at 3 of 5 with all holders on the panel")
got = both(spoiled, [(four, how) for four in (1, 0) for how in (0, 5, "missing", "signer", None)])
for four, part in zip((1, 0), (got[:5], got[5:])):
    (a, b, d, e, g), refused, again = (x[0] for x in part), sum(x[1] for x in part), sum(x[2] for x in part)
    check(f"{('three', 'four')[four]} rounds, lists of 30 whose keys show after one false entry in a deposit for the blind, at the place 0 and at 5: {a} and {b}; if the coordinator lists with no deposit from one helper: {d}; "
          f"after a false share of a signer: {e}; refusals {refused}; attempts that a second list takes: {again} | true values: {g}", a == d == e == refused == again == 0 and b < 10 and g == 30)
got = both(new_desk, [(four, drop) for four in (1, 0) for drop in ((), ("erasure",))])
for four, a, b in zip((1, 0), got[::2], got[1::2]):
    check(f"{('three', 'four')[four]} rounds, lists of 4 that start after a restart of the coordinator: {a} | if helpers kept their points: {b}", a == 0 and b == 4)
print("6. Sources and disks, at 3 of 5 with panels of three for the part that masks c s1")
got = both(known_source, [(four, S, drop) for four in (1, 0) for S in ((1, 2, 3), (3, 4, 5), (1, 4, 5)) for drop in (("the share in the own key",), ())])
for four, part in zip((1, 0), (got[:6], got[6:])):
    check(f"{('three', 'four')[four]} rounds, a known source at holder 3 and an own key of 32 drawn bytes: releases until s1 signs, on the signers 123, 345 and 145: {part[::2]} | own key on the share too: {part[1::2]}", all(x and x <= 7 for x in part[::2]) and not any(part[1::2]))
got = both(restored, [(four, repeats) for four in (1, 0) for repeats in (0, 1)])
for four, a, b in zip((1, 0), got[::2], got[1::2]):
    check(f"{('three', 'four')[four]} rounds, a restored disk with a sound source joins the old batch: {a[0]}, and takes the old list on a new approval: {a[1]} | with a source that repeats: {b[0]}, {b[1]}", a == (False, False) and b == (True, True))
sys.exit(1 if bad else 0)
