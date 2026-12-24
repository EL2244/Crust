"""Honest runs at full size for glaze_menu_join_toy.py: steering, comb, reserve, grid and host of a row together, in floating point and with no messages.
Rests are drawn at the variance of the row, and all keys take the seed of the matrix for which a file is at hand."""
from _grid_draws import LN2, ML, Q, coef, leaf_sum, matrix, np, roots, theta, tries, words
from _counted_world import ST as STOCK
import _glaze_menu_steer_rule as steering
from _glaze_menu_steer_rule import RHO, Wide, ball, njit, stored

slow = steering.choose


@njit(cache=False)
def quick(streams, tau, spread, lo, near, moves, tp, r1, first):
    """choose() of _sized_steer.py on a table of the turns of t0."""
    n = len(lo)
    turns, base, y, u = np.empty((256, n), np.int32), (lo >> 6).astype(np.int32), np.empty(n, np.int32), np.empty(256, np.int64)
    for e in range(256):
        for p in range(0, n, 256):
            for j in range(256):
                turns[e, p + j] = tp[p + j - e] if j >= e else -tp[p + 256 - e + j]
    best, at = -1, -1
    for i in range(len(streams)):
        c = ball(streams[i], tau)
        on = np.flatnonzero(c)
        u[:] = 0
        for a in on:
            for b in on:
                u[(a - b) & 255] += c[a] * c[b] * (1 if a >= b else -1)
        if 10 ** 4 * (np.sum(u * u) - tau * tau) > spread * spread:
            continue
        y[:] = base
        for j in range(len(near)):
            y[near[j]] -= 8184 * moves[i, j]
        for e in on:
            if c[e] > 0:
                y += turns[e]
            else:
                y -= turns[e]
        score = 0
        for p in range(n):
            g = 4092 - abs(y[p])
            a = max(r1 - abs(g), 0)
            score += a * a if g >= 0 else 2 * r1 * r1 - a * a
        if at < 0 or score < best:
            best, at = score, i
        if first:
            break
    return best, at


def same_picks(count=3):
    """The quick program gives the picks of the rule."""
    g, out = np.random.default_rng(3), []
    for name in (65, 87):
        ps = ML.SETS[name]
        rule = Wide(ps, g.integers(-4095, 4097, ps.n2), 30000, 17, stored()[:4], counts=(2, 12, 64))
        for x in g.integers(0, 2048, (count, ps.n2)) * (np.arange(ps.n2) > (np.arange(count) == 0)[:, None] - 1):
            picks = []
            for f in (slow, quick):
                steering.choose = f
                picks.append(rule.steer(bytes(64), x)[:2])
            out.append(picks[0] == picks[1])
    return all(out)


steering.choose = quick


class Sum:
    """An opened sum on a grid, in the place of the cells that the rule reads."""
    def __init__(a, w, first): a.w, a.first = w, first
    def __rmul__(a, _): return a
    def __add__(a, _): return a.w
    def __getitem__(a, _): return a.first


def plain(x):
    """A row of _glaze_menu_join.py as numbers."""
    import _glaze_menu_join as J
    r, cells = x
    hosted = isinstance(r, J.host.Hosted)
    (_, offsets, moves, _), rate = r.opt.rule, r.rate
    return dict(name="%s, %d sign" % (r.fmt.name, r.signers), fmt=int(r.fmt.name), size=r.signers, var=[float(v) for v in r.variances], omega=float(r.omega2), t=r.wide, B=r.big_b, D0=r.d0 / 1e4, rest=r.rest, rho=[w / 1000 for w in r.rho],
                dev2=r.dev2, level=r.level / 1000, chain=r.chain, comb=np.array(J.COMBS[r.comb]) * J.UNIT, K=r.k, counts=tuple(cells), shape=(*J.steer.SHAPES[offsets], moves), spread=r.fmt.spread, rate=rate[0] * float(np.prod(rate[2])),
                host=hosted and dict(share=r.share, b=r.leaves, M=r.big, band=J.host.BAND, keep=r.keep, tried=r.tried))


def stock(r, wanted, seed=1, trials=0):
    """Runs until wanted signatures stand, or for trials attempts that stop at their first pick. The format is counted on the first pick of each attempt."""
    ps, g = ML.SETS[r["fmt"]], np.random.default_rng(seed)
    l, k, T, K, counts, host = ps.l, ps.k, r["size"], r["K"], r["counts"], r["host"]
    var, rho = np.repeat(r["var"], [l, k - 1, 1])[:, None], np.repeat(r["rho"], [l, k])[:, None]      # in the order of drawing: row 0 of the image is last
    grid = dict(n=256, l=l, k=k, t=r["t"], signers=1, dev=tuple(np.sqrt(np.array(r["var"]) + 256)), counts=counts)
    bound, rests, sums = lambda v: ps.tau * v.mean() + r["spread"] * v.std(), [], []
    while len(rests) < T:
        x = np.rint(2520 * r["rest"]**.5 * rho * g.standard_normal((l + k, 256))) / 2520
        gamma = (abs(roots(x))**2 / var).sum(0)
        kappa = np.rint(coef(np.sqrt((1 + r["t"]) * gamma / (1 - r["omega"]))) * 2**44).astype(np.int64)
        ka = roots(kappa / 2**44).real
        sums += [leaf_sum(x, kappa, grid)] if counts else []
        if bound(ka**2) <= r["B"]**2 and (1 + r["t"]) * bound(gamma) <= r["B"]**2 - r["D0"]**2 and (not counts or sums[-1] <= LN2):
            rests.append(dict(x=roots(x), gamma=gamma, kappa=ka, words=counts and words(x, kappa, grid)))
    key, ahat = np.rint(10 * rho * g.standard_normal((l + k, 256))).astype(np.int64), ML.expand_a(ps, RHO)
    image = lambda y: np.roll(ML.mat_vec(ahat, y.ravel() % Q, ML.ZETAS).reshape(k, 256), -1, 0)
    t1, t0 = ML.power2round((ML.mat_vec(ahat, key[:l].ravel() % Q, ML.ZETAS) + key[l:].ravel()) % Q)
    pk, rule = ML.pk_encode(RHO, t1), Wide(ps, t0, r["dev2"], T, stored()[:r["shape"][1]], counts=(r["shape"][0], r["shape"][2], 256))
    mod = np.array(counts or [2048] * k)[:, None]
    if counts:
        walked = np.ascontiguousarray(np.roll(np.array([np.hstack([matrix(ML.intt(ahat[i, j], ML.ZETAS)) for j in range(l)]) % Q for i in range(k)]), -1, 0))

    def remote(u, lat):
        """First parts and indices of the nonces of a block."""
        if counts:
            w = u["words"]
            o = tries(np.ascontiguousarray(lat[:, :-1]), walked, w["sig"], w["U"], w["pull"], w["phi"], w["walk"], w["order"], w["v"], w["m"], np.array(counts), w["lift"],
                      g.standard_normal((6 * K + 60, l, 256)), g.random((6 * K + 60, k, 256)), 256, True, True, True, True, True, False)
            return o[1][:, :l], o[2], o[4]
        n0 = g.standard_normal((K, l + k, 256)) * np.sqrt(var)
        pull = (1 + r["t"]) * roots(lat[:, :256]) / u["kappa"] - (1 - r["omega"]**.5) / u["gamma"] * (u["x"].conj() * roots(n0) / var).sum(1)
        y = np.rint(n0 + coef(u["x"] * pull[:, None]) + 16 * g.standard_normal(n0.shape)).astype(np.int64)
        return y[:, :l], np.array([(image(v[:l]) + v[l:]) % Q // 4092 % 2048 for v in y]), np.ones(K, int)

    def leaf(own):
        """A nonce of the host: no latent, the centre 0, and on a grid each place on its own."""
        for count in range(1, 257):
            y = np.rint(g.standard_normal((l + k, 256)) * np.sqrt(own)).astype(np.int64)
            b = image(y[:l])
            if not counts:
                return y, (b + y[l:]) % Q // 4092 % 2048, count
            d, v = (Q // mod)[..., None], own[l:, :, None]
            i = np.rint(b / d[..., 0]).astype(np.int64)[..., None] + np.arange(-20, 21)
            at = i % mod[..., None] * d + i // mod[..., None] * Q - b[..., None]
            w = np.cumsum(d / np.sqrt(2 * np.pi * v) * np.exp(-at**2 / (2 * v)) / (1 + theta(v / d**2)) / (9 / 8) ** (1 / (256 * k)), -1)
            pick = (w <= g.random((k, 256, 1))).sum(-1)
            if pick.max() < 41:
                y[l:] = np.take_along_axis(at, pick[..., None], -1)[..., 0]
                return y, np.take_along_axis(i, pick[..., None], -1)[..., 0] % mod, count

    def steer(mu, s):
        if not counts:
            return rule.steer(mu, np.roll(s, 1, 0).ravel())
        return rule.steer(mu, Sum(np.roll((s * (Q // mod) - Q % mod * (T - 1) // 2) % Q, 1, 0).ravel(), s[-1, 0]))

    def coin():
        ones = g.geometric(0.5) - 1
        return ones * LN2 + g.choice(r["comb"]) if ones < r["chain"] else 99.0

    def signature(pick, y):
        c = ML.sample_in_ball(ps, pick[1])
        return STOCK.combine(ps, ahat, t1, pick[3], pick[1], c, (y.ravel() + ML.times(c, key[:l].ravel()) + pick[2]) % Q)

    const, n = 128.5 * np.log1p(r["t"]) - r["B"]**2 / (2 * (1 + r["t"])), dict(attempts=0, void=0, passes=0, calls=0, picks=0, fit=0, leaves=0, draws=0, nonces=0, own=0, owns=0, box=0)
    signed = []
    while len(signed) < wanted or n["attempts"] < trials:
        msg, h = b"m%d" % len(signed), len(signed) % T if host else -1
        mu, others = ML.message_hash(pk, b"", msg), [u for i, u in enumerate(rests) if i != h]
        lat = g.standard_normal((len(others), K, 257))
        out, found = [remote(u, x) for u, x in zip(others, lat)], []
        n["draws"], n["nonces"] = n["draws"] + sum(o[2].sum() for o in out), n["nonces"] + K * len(out)
        for a in range(K):
            y, s, pick = sum(o[0][a] for o in out), sum(o[1][a] for o in out) % mod, None
            if host:
                own, x = var / host["share"] + 256, rests[h]["x"]
                first = leaf(own)
                v, seen = (s + first[1])[-1, 1] % mod[-1, 0], set()
                for j in range(v + 1 if v < host["b"] - 1 else 0, host["b"]):
                    z, cells, count = leaf(own) if j else first
                    p = steer(mu, (s + cells) % mod)
                    n["own"], n["owns"], n["leaves"] = n["own"] + count, n["owns"] + 1, n["leaves"] + 1
                    if p is None or p[3].tobytes() in seen:
                        break
                    seen.add(p[3].tobytes())
                    if len(seen) == 1:
                        n["picks"], n["fit"] = n["picks"] + 1, n["fit"] + bool(signature(p, y + z[:l]))
                        n["box"] += abs(ML.centred((y + z[:l]).ravel() + p[2])).max() >= 2 ** 19 - 4 * ps.tau
                    if trials:
                        break
                    c = ML.sample_in_ball(ps, p[1])
                    u, nu2 = c @ coef((x.conj() * roots(z) / own).sum(0)), (abs(x * roots(c))**2 / own).sum() / 256
                    t = -u - nu2 / 2 - np.log(host["M"]) + g.exponential()
                    if t + host["band"] >= 0:
                        pick, y = p if t >= 0 and abs(u) <= 6 else None, y + z[:l]
                        break
            else:
                pick = steer(mu, s)
                n["picks"], n["fit"] = n["picks"] + 1, n["fit"] + bool(pick and signature(pick, y))
            if pick is None:
                n["void"] += 1
                continue
            c = roots(ML.sample_in_ball(ps, pick[1]))
            v = coin() + sum(const - w @ e[:256] - np.sqrt(r["B"]**2 - w @ w) * e[256] - r["t"] / 2 * e @ e for u, e in zip(others, lat[:, a]) for w in [coef(u["kappa"] * c)])
            found += [(pick, y)] if r["level"] <= v < r["level"] + 3.5 else []
        n["attempts"], n["passes"] = n["attempts"] + K, n["passes"] + len(found)
        if found:
            pick, y = min(found, key=lambda f: f[0][0])
            sig, n["calls"] = signature(pick, y), n["calls"] + 1
            signed += [ML.stock_verify(ps, pk, b"", msg, sig) and not ML.stock_verify(ps, pk, b"", msg + b"x", sig)] if sig else []
    return dict(n, signed=signed, due=n["attempts"] * (host["keep"] if host else 1) * np.exp(-r["level"]) * (1 - np.exp(-3.5)), sums=sums)
