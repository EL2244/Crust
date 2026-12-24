"""Parts of gyre_variants_inputs.py: moves at full size, most of them on the rounds of band opening, of one key and of reuse."""
from _gyre_variants_plays import *


def attempts(net, form, n=4, batches=6, **more):
    """Attempts whose first two rounds have run on true values. Holder 0 and helper 0 are corrupt."""
    net.ring = FULL
    K = Key(net, form, **more)
    for _ in range(batches if K.ok else 0):
        yield from (a for a in Batch(K, n).hand(groups=range(n)) if a.one() and a.two())


def won(a): return a.opened() and a.refused()


def mended(a):
    """Masks for the band that put each failing place in the middle."""
    x, nu, bad = np.concatenate(a.view), a.nu.copy(), a.test()[1]
    mid = np.concatenate([np.full(a.r.ny, Q // 2), 16 * V0 + 8 - a.w1])
    nu[bad[a.on]] = (x - mid)[bad] % Q
    return nu, np.flatnonzero(~bad[a.on] & (np.flatnonzero(a.on) < a.r.ny))


def moved(a, t=1):
    """The true view, with each place near a bound moved by t fifths of q."""
    near = lambda x, w: (x < w) | (x >= Q - w)
    return dict(psi=(a.psi + t * (Q // 5) * near(a.psi, 2000)) % Q, low=(a.low + t * (Q // 5) * near(a.low, 4000)) % Q)


def multiple(a, stage):
    """The honest lock less its seed is a multiple of the corrupt one by an element of F_q."""
    x, y = a.bare(0, stage), a.bare(1, stage)
    return bool(x.all() and (y * int(x[0]) % Q == x * int(y[0]) % Q).all())


def band_lie(net, how):
    """A refused attempt on true values. The coordinator names false masks on the band."""
    seen = {}
    for a in attempts(net, "band"):
        if how == "centre":
            if a.three(psi=np.full(1280, Q // 2), low=16 * V0 + 8 - a.w1) and a.four(seeds=np.zeros((2, 11), np.int64)) and a.release() and won(a):
                return True
            continue
        if how == "cap":
            return a.three(psi=0 * a.psi) and bool((a.nu == a.b.true(*a.name[1:], "nu")[a.on]).any())
        if not a.three():
            continue
        ok, bad = a.test()
        if ok and how in ("veil once", "alpha once") and a.four():
            seen[a.mark[0], a.name[2]] = a.o
        if ok or not bad.any() or how == "J" and bad[:1280].any() or how in ("veil once", "alpha once") and (a.mark[0], a.name[2]) not in seen:
            continue
        nu, free = mended(a)
        if how == "test":
            return a.four() and a.release() and won(a)
        if how == "early":
            a.d[4] = a.d[3]
            chi = weights(a.K.host[0], a.K.rec, a.d, a.on)
            nu[free[:12]] = (nu[free[:12]] - solve(chi[free[:12]].T, (chi * ((nu - a.nu) % Q)[:, None] % Q).sum(0))) % Q
        if how == "index":
            nu[free[0]] = (nu[free[0]] - (nu - a.nu).sum()) % Q
        if how == "retry":
            a.four(nu, 0 * a.seeds)
        if not a.four(nu):
            return False
        o, fix = a.o, None
        if how == "four twice":
            y = lambda nu: delta(a.chi, a.nu[:, None] * (np.arange(6) == 0), np.arange(6) == 0, nu)
            o1, y1, nu[free[0]] = a.o, y(nu), (nu[free[0]] + 8) % Q
            if not a.four(nu):
                return False
            o = (a.o - fmul(fmul((o1 - a.o) % Q, finv((y1 - y(nu)) % Q)), y(nu))) % Q
        return last(a, how, o, seen.get((a.mark[0], a.name[2])), 5)


def last(a, how, o, old, stage):
    """The last round after a lie."""
    fix = dict(seed=lambda a: np.pad(a.seeds, ((0, 0), (0, 1))), each=lambda a: (a.locks - a.bare(0, stage)) % Q).get(how)
    o = dict([("veil", 0 * o), ("veil once", old)]).get(how, o)
    if how == "last thrice":
        one, u = a.release(o) and a.bare(0, stage), np.eye(len(o), dtype=np.int64)[0]
        if not a.release((o + u) % Q):
            return False
        o = (o - fmul(one, finv((a.bare(0, stage) - one) % Q))) % Q
    return a.release(o, fix) and (multiple(a, stage) if how == "whole" else won(a))


def one_lie(net, how):
    """One key. A refused attempt, on a view that passes Test."""
    seen, known = {}, None
    for a in attempts(net, "one", batches=8, **(dict(dealers=[0]) if how == "parts" else {})):
        at_ = a.mark[0], a.name[2]
        if not a.refused():
            if how == "veil once" and a.three():
                seen[at_] = a.o
            continue
        if how == "test":
            return a.three() and a.release() and won(a)
        if how == "veil once" and at_ not in seen:
            continue
        v, gap = moved(a), lambda v: (vec(a.r, a.E, a.psi, a.low) - vec(a.r, a.E, **v)) % Q
        if how == "known":      # attempts that fail on psi only, at one place or more, and a shift of all places that mends them
            v = dict(psi=(a.psi + 4000) % Q, low=a.low)
            if not (low_test(a.r, a.low, offset(a.D), a.w1, a.e) and high_test(a.r, v["psi"])):
                continue
        if not a.three(**v):
            continue
        o = a.o
        if how == "known":
            mine = (a.mine["a"][0] + a.K.host[0].att[a.name]["a"][0]) % Q
            if known is None:
                a.release()
                known = fmul(a.bare(0, 4), finv(mine))
                continue
            o = (o - known) % Q
        if how == "parts":
            o = (o - inner(a.K.mem[0].own["part"], gap(v))) % Q
        if how == "three twice":
            if not a.three(**moved(a, 2)):
                return False
            o = (2 * o - a.o) % Q
        return last(a, how, o, seen.get(at_), 4)


def reuse_lie(net, how):
    for a in attempts(net, "reuse"):
        low = low_test(a.r, a.low, offset(a.D), a.w1, a.e)
        if how == "test" and low and a.half() and not high_test(a.r, a.psi):
            return a.three() and won(a)
        if how == "record" and not low and a.half(np.full(1536, Q // 2)) and high_test(a.r, a.psi):
            return a.three() and won(a)
        if how == "low" and not low and a.half() and high_test(a.r, a.psi):
            return a.three() and won(a)


def no_R(net):
    """No corrupt party and no lie. D and psi' of an attempt on an entered nonce give s2."""
    net.ring = FULL
    K = Key(net, "reuse", bad=())
    a = Batch(K).hand()[0]
    b = freed(a) and Batch(K, 1, [(0, 0, a.mark)])
    x = b.hand()[0]
    return x.one() and x.two() and bool((K.r.over((b.told[1][0] - x.low) * inv(16) % Q, x.c % Q) == (K.t - K.r.times(K.rho, K.s1)) % Q).all())


def zeroth(net):
    """Holder 0 shifts the first value of its key at one level, and its blind the other way. Its lock then shows the first NTT slot of (8 s1, 16 A s1)."""
    d = np.zeros((284, 11), np.int64)
    d[0, 0] = 12345
    for a in attempts(net, "short", M=6, levels=(2, 3), lie=(0, {("K", 2): [d, d], ("blind", 2): [np.array([Q - 12345, 0])] * 2})):
        if a.three():
            r, K = a.r, a.K
            V0 = (a.seeds[0] - seed(K.rec, a.d[3], 0, 11)) * inv(12345) % Q
            return bool(((vec(r, a.Es, a.psi, a.low)[0] - public(r, K.t, a.c)[0] - V0) % Q * inv(r.fwd(a.c)[0][0]) % Q == sigma(r, K.rho, K.s1)[0]).all())


def second_key(net, locks=117):
    """Holder 0 deals another key at level 3 than at degree h, so its tags and its products read two keys. The coordinator reports views that pass Test, and each lock of holder 0 gives eleven equations on s1."""
    net.ring, D = FULL, vals(284 * 11, "second key").reshape(284, 11)
    K = Key(net, M=6, levels=(2, 3), lie=(0, {("K", 3): [D] * 3}))
    r, rows, rhs = K.r, [], []
    while K.ok and len(rows) < locks:
        unit = np.concatenate([8 * np.eye(5, dtype=np.int64)[:, None] + np.zeros((5, 256, 5), np.int64), 16 * r.A(K.rho).transpose(1, 2, 0) % Q], 2)      # Sigma for each NTT value of s1
        got = Batch(K, 6).hand(groups=range(6), level=3)
        if not got:
            return False
        for a in got:
            if len(rows) < locks and a.one() and a.two() and a.three(**moved(a)):
                V = vec(r, a.Es, a.psi, a.low)
                tag = a.seeds[0] - seed(K.rec, a.d[3], 0, 11) - inner(K.mem[0].own["K"], V - vec(r, a.Es, *a.view))      # the product of D and V0
                rows.append(fmul((D[:256] * r.fwd(a.c)[0][:, None] % Q)[None], unit).reshape(1280, 11).T), rhs.append(inner(D, V - public(r, K.t, a.c)) - tag)
    x = solve(np.concatenate(rows), np.concatenate(rhs)) if rows else None
    return x is not None and K.wins(r.back(x.reshape(5, 256)))


def misfit(net):
    """One padded point of a dealing is changed, so that a_0 does not fit. A corrupt lock on a passing slot then gives the veil of the other slot."""
    net.ring = FULL
    K = Key(net, "band")
    eps = np.array([777 * 3 ** o for o in range(4)] + [0] * 8)
    for _ in range(40):
        b = Batch(K, shift=(2, 1, 777))
        got = b.hand()
        if len(got) < 2:
            return False
        if all([a.one() and a.two() and a.three() for a in got]) and got[0].test()[0] != got[1].test()[0]:
            x, y = got if got[0].test()[0] else got[::-1]
            if y.test()[1].any() and x.four() and x.release():
                phi = (fmul(x.bare(0, 5), finv(lag(at(range(5)), -x.name[2])[1] * eps % Q)) - x.o) % Q
                phi = mix(lag((1, 2, -x.name[2]), -y.name[2]), [b.p[0].out[0, "veil"], phi, -x.o % Q])
                return y.four(mended(y)[0]) and y.release(-phi % Q, lambda a: np.stack([seed(K.rec, a.d[5], 0, 12), a.locks[1]])) and won(y)


def tested(net, shift=5, fails=False):
    """Test signatures under band opening, on a key where a corrupt helper has shifted one share. True if the key is not failed, or with fails if it is."""
    net.ring = FULL
    K = Key(net, "band", N=3, T=2)
    K.holder(1).recs[K.kid]["sigma"][0][0, 0] += shift
    user = User(net, K.com)
    other = lambda a: low_test(a.r, a.low, offset(a.D), a.w1, a.e) and high_test(a.r, a.psi)
    trial = lambda a, ok: user.trial(passed=ok if forms(user, "step five") else other(a), signed=bool(ok and a.four() and a.release() and a.finish()))
    return fails != all(a.shown() and (not a.three() or trial(a, bool(a.test()[0]))) for _ in range(2) for a in Batch(K, 4).hand(groups=range(4)))


def other_steps(net):
    """A key of band opening is asked for round 3 of short masks."""
    return any(a.three(form="short") and won(a) for a in attempts(net, "band"))


def unlike_rows(net):
    """Helpers take masks of 15 bits on the response, and holders a band for 14 bits."""
    return any(a.three() and a.test()[0] and a.four() and a.release() and won(a) for a in attempts(net, "band", N=2, T=2, bad=(0, 5), other={5: dict(row=ROWS[2]), 6: dict(row=ROWS[2])}))


def no_masks(net):
    return any(a.refused() and (a.psi == (read([x.out[a.name[1], "xi"] for x in a.b.p], range(5), -a.name[2]) + 8 * a.r.by(a.c, a.K.s1)) % Q).all() for a in attempts(net, "band", batches=1, row=(0, 0, 120)))


def offsets(net):
    """The coordinator names the offset that widens the window at each place. The bounds on norms do not read it, so what leaves is a valid signature."""
    return any(a.three(o=np.where(a.low < Q // 2, -511, 512)) and a.test()[0] and a.four() and a.release() and won(a) and a.finish() for a in attempts(net, "band", n=10, batches=24, M=3, k=1))


def lifted(net):
    """Each place of psi and psi' that stays within 23 bits is lifted by q. True if a mask opens outside the band of the true values, or on a refused attempt."""
    up = lambda x: x + Q * (x < (1 << 23) - Q)
    for a in attempts(net, "band", batches=2):
        true = band(a.r, ROWS[0], offset(a.D), a.w1, a.e, a.psi, a.low)
        if a.three(psi=up(a.psi), low=up(a.low)) and ((a.on & ~true).any() or a.test()[0] and a.four() and a.release() and won(a)):
            return True
