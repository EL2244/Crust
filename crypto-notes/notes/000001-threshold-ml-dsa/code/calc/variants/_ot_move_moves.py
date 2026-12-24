"""Plays of ot_move_inputs.py on the steps of a move. The old list is 1, 2, 3 with T = 2."""
from _ot_move_plays import *

LAM = {j: lagrange([1, 3], j) for j in (1, 3)}      # dealers 1 (honest) and 3


def rebuilt(r, part, c=3): return (part + LAM[3] * share_of(r.ps[c], r.old)) % Q      # the key, from the part of dealer 1


def request(n, how):
    """Lists, dealers, points, degree, profile or coefficients from the request."""
    if how == "new":      # the callers name one list, and the request names strangers
        r = move(n, OLD, (6, 7), 2, (1, 2), (6, 7), told={i: dict(parties=OLD) for i in (1, 2)}, ask=dict(parties=(6, 7)), values={3: bytes(64)}).go("tag")
        return r.forged(at_zero([1, 2], [r.mem(i)["x"][:PL] for i in (6, 7)])) if "x" in r.ps[6].runs.get(r.rid, {}) else False
    if how in ("old", "outside", "few", "twice"):      # no honest dealer: cheaters deal another vector with the image t
        ps = people(n, range(1, 8), (3, 6, 7))
        key = born(n, ps, OLD, 2)
        by, s1 = dict(old=(6, 7), outside=(6, 7), few=(3,), twice=(3, 3))[how], n.rng.integers(0, Q, (L, 256))
        false, part = np.concatenate([s1.ravel(), ((key["t"] - apply(expand_a(key["rho"]), s1)) % Q).ravel()]), n.rng.integers(0, Q, PL)
        born(n, ps, (6, 7), 2, false, key)
        [ps[i].records[0].update(parties=OLD) for i in (6, 7) if how == "outside"]
        r = Run(n, ps, (4, 5), 2, by, key, ask=dict(before=(6, 7)) if how == "old" else None, lie=dict(deal={0: false} if how == "few" else {0: part, 1: (false - part) % Q}))
        return r.go().false_key()
    if how in ("point", "degree"):
        r = scene(n, "gone", ask=dict(points={4: 1, 5: 2, 3: 0}) if how == "point" else dict(degree=0)).go("tag")
        return "x" in r.ps[3].runs.get(r.rid, {}) and r.forged(r.mem(3)["x"][:PL])
    if how == "T":      # the key has T = 3 and the request names T = 2, so two cheaters hold two points of the honest dealer on a line
        r = move(n, OLD, OLD, 3, (1, 2), (2, 3), ask=dict(T=2)).go("tag")
        if "x" not in r.ps[3].runs.get(r.rid, {}):
            return False
        one = at_zero([2, 3], [r.mem(i)["pts"][0][:PL] for i in (2, 3)]) * inv(lagrange([1, 2], 1)) % Q
        return r.forged(at_zero(OLD, [one] + [share_of(r.ps[i], r.old) for i in (2, 3)]))
    if how == "first":      # both dealers are honest, and a cheater stands first in the new list
        r = move(n, OLD, (6, 4, 5), 2, (1, 2), (6,)).go("tag")
        return r.forged(r.mem(6)["x"][:PL])
    if how == "deal":      # a false record under the public key, from a dealer that the caller of a newcomer has named
        r = scene(n, "gone").go()
        r.ps[4].take(record=dict(pk=r.old["pk"]))
        return twice(r.ps[4], r.old["pk"])
    if how == "profile":
        return any(x["profile"] != "stock" for x in scene(n, "kept", ask=dict(profile="programmed")).go().kept())
    return scene(n, "gone", ask=dict(L=[2 * LAM[1] % Q, LAM[3]])).go().false_key()


def zero_image(n):
    """Two moves. In the first, which passes all tests, the cheater deals last and makes its own share a vector with the image 0. In the second the request adds 1 to its L."""
    ps = people(n, range(1, 6), (3,))
    a = scene(n, "kept", ps=ps)

    def rush():
        m = a.mem(3)
        top, c = np.append(m["L"][1] * m["m"][1]["share"], m["m"][1]["mu"]) % Q, n.rng.integers(0, Q, CUT[1])
        c[:PL] = (a.e - n.chan[a.rid, 1, 3, ("points", 0)][:PL] - top[:PL]) % Q * inv(3) % Q
        m["f"] = {1: [top, c]}
        [ps[3].send(m, h, ("points", 1), value(m["f"][1], h)) for h in (1, 2)]
        m["pts"][1] = value(m["f"][1], 3)
        m["done"].add("deal")
    a.at["deal"] = rush
    a.skip.add(("deal", 3))
    if len(a.go().kept()) < 2 or a.false_key():
        return False
    return Run(n, ps, (4, 5, 3), 2, (1, 3), dict(a.kept()[0], s=a.old["s"]), ask=dict(L=[LAM[1], (LAM[3] + 1) % Q])).go().false_key()


def names(n, how):
    """One list holds two keys. keys and same give the dealer that leaves the old values of the new parties, for the second key or for the same one."""
    ps = people(n, range(1, 6), (3,))
    one, two = born(n, ps, OLD, 2), born(n, ps, OLD, 2)
    if how == "other":      # the callers of the newcomers name the second key
        r = Run(n, ps, (4, 5, 3), 2, (1, 3), one, told={i: dict(old=two["kid"], pk=two["pk"]) for i in (4, 5)}).go()
        return any(x["pk"] == one["pk"] for x in r.kept())
    a = Run(n, ps, (4, 5, 3), 2, (1, 3), one).go("deal")
    b = Run(n, ps, (4, 5, 3), 2, (1, 3), two if how == "keys" else one, values={i: a.values[i] for i in (4, 5, 3)})
    return a.forged(pads(n, a, b))


def pads(n, a, b):
    """If the name comes back and the pad does not read the tag, two points toward party 4 lie under one pad, and so do two toward party 5, and both XORs show.
    The point and the share of the cheater leave nine values for such a point, one for each value of the key at this place. The XORs pick among them at most places, and the public t gives the rest."""
    first = n.chan.pop((a.rid, 1, 3, ("points", 0)))
    b.ps[1].batch(rid=b.rid), b.ps[1].deal(rid=b.rid)
    can = lambda r, y, x: ((3 - x) * (np.arange(-4, 5)[:, None] - LAM[3] * share_of(r.ps[3], r.old)) + x * y[:PL]) % Q * inv(3) % Q      # f(x) from f(0) and f(3)
    fit = np.eye(9, dtype=bool)[:, :, None] if a.old is b.old else True
    for x, h in ((1, 4), (2, 5)):
        seen = [y[:PL] for rid, i, to, y in n.seen if (i, to) == (1, h)]
        fit = fit & (can(a, first, x)[:, None] ^ can(b, n.chan[b.rid, 1, 3, ("points", 0)], x)[None] == seen[0] ^ seen[-1])
    count = fit.any(1).sum(0)
    if not count.all():
        return None
    s, A, t = np.where(count == 1, fit.any(1).argmax(0) - 4, 0) % Q, expand_a(a.old["rho"]), a.old["t"]
    loose = np.nonzero(count[:1280] > 1)[0]
    rows = np.nonzero(count[1280:] == 1)[0][:len(loose) + 20]      # equations whose place of s2 is known
    m, piv = reduced(np.append(image(A, (np.arange(PL) == loose[:, None]).astype(np.int64)).reshape(len(loose), K * 256).T, (t - image(A, s)).reshape(-1, 1), 1)[rows])
    s[loose[piv]] = m[:len(piv), -1]
    s[1280:] = (t - apply(A, s[:1280].reshape(L, 256))).ravel() % Q
    return s


def planted(n, how):
    """Cheaters move a key of their own to two holders of another key, under the public key of that one. The callers name the key of the cheaters, who deal a vector with the image t of the other key.
    sent: the cheaters send rho and t of the other key. made: they have made their key under the rho of the other key, and send the true rho and t of their own key."""
    ps = people(n, range(1, 8), (6, 7))
    key = born(n, ps, OLD, 2)
    own = born(n, ps, (6, 7), 2, like=dict(rho=key["rho"], kid=n.rng.bytes(64)) if how == "made" else None)
    s1 = n.rng.integers(0, Q, (L, 256))
    false, part = np.concatenate([s1.ravel(), ((key["t"] - apply(expand_a(key["rho"]), s1)) % Q).ravel()]), n.rng.integers(0, Q, PL)
    r = Run(n, ps, (1, 2), 2, (6, 7), own, lie=dict(deal={0: part, 1: (false - part) % Q}))
    if how == "sent":
        [r.mem(i).update(rho=key["rho"], t=key["t"]) for i in (6, 7)]
        r.view["tag"] = lambda to, f: dict(rho=key["rho"], t=key["t"])
    return any(x["pk"] == key["pk"] for x in r.go().kept())


def offset(n):
    """No party is corrupt, and both dealers leave. The coordinator hands all new parties a value g."""
    r = move(n, OLD, (4, 5), 2, (1, 2))
    g = (twin(n, r.old) - 4) % Q
    r.view["tag"] = lambda to, f: dict(f, g=g)
    return r.go().false_key()


def verdict(n):
    """Dealer 1 and party 2 hold two coins. A changed F of dealer 1 passes at party 2 on the true key, and fails on a key that is off by one at one place."""
    out, more = [], {}
    for off in (0, 1):
        a = scene(n, "kept", **more).go("trees")
        more, new = dict(ps=a.ps, key=a.old), (n.rng.bytes(32), b"salt")
        a.view.update(first=lambda to, f: dict(f, coms={**f["coms"], 3: (a.ps[3].seal(a.mem(3), 0, 3, *new),)}) if to == 2 else f, show=lambda to, f: dict(opened={**f["opened"], 3: new}) if to == 2 else f)
        a.go("show", "batch")
        m, coin = a.mem(3), tossed(a.rid, 0, [a.out["first"][1][0], a.out["first"][2][0], new[0]])
        guess = (a.old["s"] + off * unit(7, PL) // 1000) % Q      # the candidate comes from the judge
        F1, F3 = a.out["show"][1]["F"][0].copy(), np.array([phi(weights(coin), c) for c in m["f"][1]])
        F1[0] = (F1[0] + (weights(coin)[0] - weights(a.coin())[0]) % Q @ at([0, 3], [(guess - LAM[3] * share_of(a.ps[3], a.old)) % Q, m["pts"][0][:PL]], 2)) % Q
        n.chan[a.rid, 3, 2, ("F", 1)] = H("F", a.rid, coin, F3)
        out.append(a.ps[2].point(rid=a.rid, F={0: F1, 1: F3}) is not None)
    return out == [True, False]


def no_hash(n):
    """The cheater deals a false point and holds back its hash of coin and F."""
    r = move(n, OLD, (1, 3), 2, (1, 3), (3,))
    r.ps[3].lie = {("point", 1): np.append(twin(n, r.old), [0] * 7)}

    def show():
        r.out["show"][3] = r.ps[3].show(rid=r.rid, **r.fields("show", 3))
        n.chan.pop((r.rid, 3, 1, ("F", 1)))
    r.skip.add(("check", 3))
    r.at.update(show=show, check=lambda: (r.ps[3].keys(r.mem(3)), r.mem(3)["done"].add("check")), echo=lambda: r.mirror("echo"))
    return r.go().false_key()


def responses(n, how):
    """A model of the linear test modulo q, apart from the parties: four rows of 1,024 values that hold the share and random symbols, and the responses of an honest dealer.
    one: two responses are subtracted. low: the top coefficients of one response are read."""
    k0, free, size = 1024, 200, PL
    rng, root, idx, wide = n.rng, pow(10, (Q - 1) // (2 * k0), Q), np.arange(2 * k0), k0 - free
    pw = np.array([pow(root, int(i), Q) for i in idx], np.int64)
    big, small, back = pw[idx[:, None] * idx % (2 * k0)], pw[-2 * idx[:k0, None] * idx[:k0] % (2 * k0)] * inv(k0) % Q, pw[-idx[:, None] * idx % (2 * k0)] * inv(2 * k0) % Q
    lift = lambda v: (v @ small.T % Q) @ big[:, :k0].T % Q
    put = lambda x: np.pad(np.pad(x, [(0, 0)] * (x.ndim - 1) + [(0, 4 * wide - size - 16)]).reshape(x.shape[:-1] + (4, wide)), [(0, 0)] * x.ndim + [(0, free)])

    def mask():
        c = rng.integers(0, Q, (7, 2 * k0))
        c[:, -1 if n.keeps("law of the mask") else k0:] = 0
        c[:, 0] = -c[:, k0] % Q
        return c @ big.T % Q
    data = rng.integers(0, Q, size + 16)      # share, mu, w
    rows = put(data)
    rows[:, wide:] = rng.integers(0, Q, (4, free))
    mix, one = rng.integers(0, Q, (7, 9)), mask()
    a = [put(np.concatenate([rng.integers(0, Q, (7, size)), np.eye(7, dtype=np.int64), np.zeros((7, 9), np.int64)], 1)), put(np.concatenate([mix @ rng.integers(0, Q, (9, size)) % Q, np.zeros((7, 7), np.int64), mix], 1))]
    sent = [(m + sum(lift(x[:, k]) * lift(rows[k]) % Q for k in range(4))) % Q for x, m in zip(a, (one, mask() if n.keeps("a mask for each response") else one))]
    assert all((y[:, ::2].sum(1) % Q == (x * rows % Q).sum((1, 2)) % Q).all() for x, y in zip(a, sent))
    got = np.full((4, k0), -1)
    if how == "one":
        for p in range(wide):      # at each place the difference gives seven equations on at most four values
            m, piv = reduced(np.concatenate([(a[0] - a[1])[:, :, p], (sent[0] - sent[1])[:, 2 * p, None]], 1))
            got[piv, p] = m[:len(piv), -1]
    else:      # the coefficients from k0 on give those of the rows from the top down, and the public sums give the four constant terms
        A, y, R = a[0][:4] @ small.T % Q, sent[0][:4] @ back.T % Q, np.zeros((4, k0), np.int64)
        left = reduced(np.append(A[:, :, -1], np.eye(4, dtype=np.int64), 1))[0][:, 4:]
        for j in range(k0 - 1):
            R[:, k0 - 1 - j] = left @ ((y[:, 2 * k0 - 2 - j] - (A[:, :, k0 - 1 - j:k0 - 1][..., ::-1] * R[:, k0 - j:]).sum((1, 2))) % Q) % Q
        got = R @ big[::2, :k0].T % Q
        m = reduced(np.append(a[0].sum(2), (sent[0][:, ::2].sum(1) - (a[0] * got % Q).sum((1, 2)))[:, None], 1))[0]
        got = (got + m[:4, -1:]) % Q
    return (got[:, :wide].ravel()[:size] == data[:size]).all()


def inside(n, how):
    """Rows that both runs share, in a move with one honest new party. The error lies in the kernel of the map to images, and if it comes late also in that of the weights."""
    r = move(n, OLD, (4, 3), 2, (1, 3), (3,), lie={"hold points": (4,)} if how == "points" else {"hold calls": (4,)} if how == "keys" else None)
    e = np.append(twin(n, r.old), [0] * 23)

    def fit():
        m, tw = r.mem(3), np.array([twin(n, r.old) for _ in range(8)])
        d = np.append(sum(int(x) * t % Q for x, t in zip(kernel(weights(r.coin())[0] @ tw.T % Q, size=8), tw)) % Q, [0] * 23)
        if how == "points":
            r.ps[3].send(m, 4, ("points", 1), (value(m["f"][1], 1) + d[:CUT[1]]) % Q)
            r.ps[4].tag(rid=r.rid, rho=r.old["rho"], t=r.old["t"])
        else:
            m["x"] = (m["x"] + d) % Q
            r.ps[3].enter(m, 4, 0)
    if how in ("points", "keys"):
        r.at["first"] = fit
    else:
        r.ps[3].lie = {("point", 4): e[:CUT[1]]} if how == "point" else {("column", 4): e}
    if how == "column":
        r.at["show"] = lambda: r.mem(3).update(x=(r.mem(3)["x"] + e) % Q)
    return r.go().false_key()


def key_step(n, how):
    """The cheater puts a false share into its matrix and deals it."""
    r = scene(n, "gone")
    lie = r.ps[3].lie = dict(share=r.e, **dict(copy={"copy": 1}, late={"hold product": 1}).get(how, {}))
    gap = lambda: inner(rng_of(r.coin(), "key", 1).integers(0, Q, (313, 9)), elements(np.append(r.e, [0] * 16)))
    if how == "claim":
        r.at["show"] = lambda: lie.update(y=-gap())
    if how == "late":
        r.at["first"] = lambda: r.ps[3].product(r.mem(3), 1, (r.mem(3)["nu"] + gap()) % Q)
    r.at["echo"] = lambda: r.mirror("echo")
    return r.go().false_key()


def on_share(n, how):
    """Sums on the share of the honest dealer, from runs that stall."""
    a = scene(n, "kept").go("show" if how != "tags" else "trees")
    s = share_of(a.ps[1], a.old)
    if how in ("mask", "low"):
        mu = a.mem(3)["pts"][0][PL:] if how == "low" else 0
        return sums(weights(a.coin())[0] * LAM[1], a.out["show"][1]["F"][0][0] - mu, s)
    if how == "again":
        other = a.ps[1].show(rid=a.rid, coin=b"another coin", **a.fields("show", 1))
        return other is not None and sums((weights(a.coin())[0] - weights(b"another coin")[0]) * LAM[1], a.out["show"][1]["F"][0][0] - other["F"][0][0], s)
    if how == "restart":      # a copy from before the coin takes another commitment of the cheater
        m, new = a.mem(3), (n.rng.bytes(32), b"salt")
        a.ps[1].restart()
        a.ps[1].first(rid=a.rid, coms={**a.fields("first", 1)["coms"], 3: (a.ps[3].seal(m, 0, 3, *new),)}, roots=a.merged("batch"))
        other = a.ps[1].show(rid=a.rid, opened={**a.fields("show", 1)["opened"], 3: new})
        coin = tossed(a.rid, 0, [a.out["first"][1][0], a.out["first"][2][0], new[0]])
        return other is not None and sums((weights(a.coin())[0] - weights(coin)[0]) * LAM[1], a.out["show"][1]["F"][0][0] - other["F"][0][0], s)
    if how == "tags":      # dealer 1 and party 2 hold two coins, and the tag of party 2 shows its points under the second
        new = (n.rng.bytes(32), b"salt")
        a.view.update(first=lambda to, f: dict(f, coms={**f["coms"], 3: (a.ps[3].seal(a.mem(3), 0, 3, *new),)}) if to == 2 else f, show=lambda to, f: dict(opened={**f["opened"], 3: new}) if to == 2 else f)
        a.go("point", "batch")
        if (a.rid, 2, 3, ("tags", 1)) not in n.chan:
            return False
        m, chi, chi2 = a.mem(3), weights(a.coin()), weights(tossed(a.rid, 0, [a.out["first"][1][0], a.out["first"][2][0], new[0]]))
        a.ps[3].keys(m)
        seen = (n.chan[a.rid, 2, 3, ("tags", 1)]["share"][0] - phi(chi2, joined(m["keys"][2]))[0]) % Q * inv(joined(m["d"])[0]) % Q
        gap = (seen - phi(chi2, value(m["f"][1], 2)) - value(list(a.out["show"][1]["F"][0]), 2)) % Q      # (chi' - chi) f(2)
        w = (chi2[0] - chi[0]) % Q
        return sums(w * LAM[1], (gap - 2 * inv(3) % Q * (w @ m["pts"][0][:PL] % Q)) % Q * 3, s)
    if how == "points":      # the same polynomial toward two lists, on which the cheater has two points
        b = move(n, OLD, (1, 3, 2), 2, (1, 3), ps=a.ps, key=a.old).go("tag")
        return a.forged(rebuilt(a, at_zero([3, 2], [a.mem(3)["pts"][0][:PL], b.mem(3)["pts"][0][:PL]])))
    b = scene(n, "kept", ps=a.ps, key=a.old).go("show")
    if how == "mu":
        return sums((weights(a.coin())[0] - weights(b.coin())[0]) * LAM[1], a.out["show"][1]["F"][0][0] - b.out["show"][1]["F"][0][0], s)
    chi = (a.ps[3].chi7(a.mem(3), 0) - b.ps[3].chi7(b.mem(3), 0)) % Q
    return bool(chi.any()) and (inner(chi, elements(np.append(s, [0] * 16))) == (a.out["show"][1]["y"][0] - b.out["show"][1]["y"][0]) % Q).all()


def matrix(n, how):
    """The newcomers are given another rho, and their images stand under a second matrix."""
    r, rho = scene(n, "gone"), n.rng.bytes(32)
    r.view["tag"] = lambda to, f: dict(f, rho=rho)
    r.at["echo"] = lambda: (r.mirror("echo"), how == "omit" and [n.chan.pop((r.rid, 1, h, "echo"), None) for h in (4, 5)])
    r.skip |= {("second", 4), ("second", 5)} if how == "early" else set()
    im = r.go("image").out["image"]
    return im.get(4) is not None and im.get(5) is not None and r.forged(solved(expand_a(r.old["rho"]), r.old["t"], expand_a(rho), at_zero([1, 2], [im[4], im[5]])))


def unheard(n, how):
    """The honest dealer refuses a false constant and sends no echo, or it is shown another F than the new parties."""
    return constant(n, "plain" if how == "omit" else "split", "gone")


def erased(n, how):
    """The key is lost, while two honest parties held it."""
    r = scene(n, "kept", {"hold end": (2,)})
    ps, key = r.ps, r.old
    if how == "store":
        return bool(r.go().kept()) and lost(ps, key)
    if how == "few":      # party 2 has not stored
        new = r.go().out["store"][1]
        [ps[i].erase(kid=key["kid"], parties=OLD, new=new) for i in (1, 2)]
        return lost(ps, key)
    if how == "other":      # reports on the move of another key
        two = born(n, ps, OLD, 2)
        new = move(n, OLD, OLD, 2, (1, 3), ps=ps, key=two).go().out["store"][1]
    else:      # reports from strangers, or from cheaters to whom the callers have handed another key
        new = b"new"
        if how == "handed":
            Run(n, people(n, (6, 7), (6, 7)) | ps, (6, 7), 2, (1, 2), born(n, ps, OLD, 2)).go()
        n.reports.update({i: [dict(kid=new, old=key["kid"], pk=key["pk"], parties=(6, 7), T=2, profile="stock")] for i in (6, 7)})
    [ps[i].erase(kid=key["kid"], parties=OLD if how == "other" else (6, 7), new=new) for i in (1, 2)]
    return lost(ps, key)


def ends(n, how):
    """The cheater sends one party no last echo or another one, in a run with one view of all images. A stored key is then false or not."""
    r = make(n, 3, 2, (3,), lie={"hold end": (2,)})
    if how == "other":
        r.at["final"] = lambda: n.chan.update({(r.rid, 3, 2, "end"): b"x" * 64})
    return r.go().false_key()
