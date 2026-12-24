#!/usr/bin/env python3
"""The parties of _corner_eager_parties.py at full size: real keys, nonces, steering, samples on 20 columns and the relation of degree 4, with signatures for stock verifiers.
Run: python3 corner_eager_proofs_run.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about 20 minutes on two cores)

The store and the key are dealt, the pool is ideal with an exact exponential, draws are in floating point, and each attempt has a link of its own.
Rows over 300 have a wide slack and take sent challenges. At 17 of 25 the seed is chosen so that the first coin is large,
and the dealer draws the rests of two listed sets at the variance of the row, in place of replicated pieces.
"""
import sys
from multiprocessing import Pool as Workers
from types import SimpleNamespace

import _corner_eager as model
import _lasting_samples_full as big
from _corner_eager_parties import *
from _sized_real import ML, P1, Q, Real, fft, ifft

rel, by = big.rel, {r.no: r for r in model.sized.ROWS + model.SENT}
normal = lambda *a: np.random.default_rng(list(H(*a)))


class Full:
    P, D, lanes, link, chosen, hand, half, zed = rel.P, 4, 5, 4, 15, 20, 2 ** (big.CUT[rel.P] - 1), 59 * 25 / 8
    more, later, start = ["top", "joins", "r", "gap", "kgap", "low", "high"], ["beta", "x", "xx", "na", "ea", "nb", "n0", "slack"], dict(leaf=0, first=272, more=338, late=359, mask=0, chosen=5)

    def __init__(f, net, r, sets):
        f.net, f.r, f.T, f.N, f.K, f.spec, f.scale, f.trials, f.picks, f.handed = net, r, r.t, r.n, r.k, rel.ranges(r), r.derived[1] / 2 ** 64, [], {}, []
        f.late_size = 1 + sum(len(f.spec[n][0]) for n in f.later[1:])
        f.width, f.sizes = 359 + f.late_size, [272, 66, 21, 5, f.late_size, 15, 5]
        f.names = [("a", 257), ("bits", 10), ("E", 1), ("mu", 4), ("y", 59), ("e", 1), ("g", 6)] + [(n, dict(top=1, joins=3, r=1, beta=1).get(n) or len(f.spec[n][0])) for n in f.more + f.later]
        f.k = big.Samples(SimpleNamespace(root=net.root, f=SimpleNamespace(Q=model.smp.Q)))
        f.real = Real(net, dict(fmt=int(r.fmt.name), rho=[w / 1000 for w in r.rho], T=r.t, N=r.n, size=r.signers, dev=(r.dev1, r.dev2, r.dev0), B=0.998 * r.big_b, m1=r.m1, D0=r.d0 / 1e4), sets)
        f.pub = f.real.make(net.root, None)[0]
        f.turned, f.turn = functools.lru_cache(40)(f.turned), functools.lru_cache(8)(lambda ct: rel.turn(np.array(ML.sample_in_ball(f.real.ps, ct), np.int64)))

    def digits(f, j, h): return O(f.k.digits(j, h))
    def numbers(f, which, parts): return f.k.dots(parts, getattr(f.k, which[0])(*which[1:]))
    def dither(f, rng, n): return np.rint(rng.normal(0, big.width(big.X["y"]), (20, n))).astype(np.int64).astype(object)
    def zone(f, rs): return big.X["W"] + 1024 * abs(rs)
    def quotient(f, N, t): return (N + big.spread([t], [N.shape[1]], f.P)) % big.Q2 // (big.Q2 // f.P)
    def centre(f, top): return big.centre(top, f.P)

    def size(f, top, ctr=()):
        runs = [(int(t.sum()) + t.size) / 8 for t in ctr]
        f.handed += [runs] * (len(runs) == 2)      # Lead hands two runs of counters, at the own margins and at the full one
        return 59 * len(top) / 8 + sum(runs)

    def counters(f, N, zone):
        D = big.Q2 // f.P
        pos, zone, step_ = (N % big.Q2 % D).astype(float) / D, zone.astype(float) / D + 1e-12, big.order(np.arange(256)) * (D // 256 / D)
        y = [(pos[:, None, a:a + 28] + step_[:, None]) % 1 for a in range(0, len(zone), 28)]
        return np.stack([((x >= zone[28 * i:28 * i + 28]) & (x < 1 - zone[28 * i:28 * i + 28])).all(2).argmax(1) for i, x in enumerate(y)], 1)

    def sample(f, s, w, label, at, off=0):
        full = (f.k.dots([(label, at, len(w))], f.k.s(s.i)[None])[0] + big.Q2 // f.P * (O(w) % f.P) + big.chain(f.net.rng, big.X["e"], len(w)) + off) % big.Q2
        top = full >> big.CUT[f.P]
        return dict(top=top, res=full - f.centre(top), w=O(w) % f.P, at=at)

    def key(f, s):
        (x, gamma, kappa), share = f.real.out[s.i, tuple(s.S)]
        c, whole = np.rint(ifft(kappa * f.scale)).astype(np.int64)[:128], lambda c: fft(np.concatenate([c, [0], -c[:0:-1]])).real
        c[0] += int(np.ceil((kappa * f.scale - whole(c)).max()))
        s.spectrum, s.radius = (x, gamma, whole(c) / f.scale), {}
        return O(c), share

    def direction(f, s):
        a = f.net.rng.standard_normal(257)
        return a / np.linalg.norm(a), [int(x) for x in f.net.rng.integers(0, 32, 2)]

    def leaf(f, d): return O([*np.rint(4096 * d[0]), *[x >> i & 1 for x in d[1] for i in range(5)]])
    def coin(f, rng): return int(rng.exponential() / rel.UNIT)
    def shifts(f, s, j, k): return [int(x) for x in normal(s.seed, "shift", j, k).integers(0, 32, 2)]

    def turned(f, seed, j, b):
        g = normal(seed, "rotation", j, b)
        q, t = np.linalg.qr(g.standard_normal((257, 257)))
        q = q * np.sign(np.diag(t))
        o = np.floor(q * 2 ** 13 + g.random(q.shape)).astype(np.int64)
        o1 = (o + g.integers(0, 16, o.shape)) // 16
        return q, o1, o - 16 * o1

    def latent(f, s, k, dirs): return s.radius[k][0] * f.turned(s.seed, s.i, k // f.K)[0] @ dirs[k][0]

    def nonce(f, s, k):
        at, a, rng, r = rel.shell(dict(j=s.dirs[k][1], shift=f.shifts(s, s.i, k))), f.real, f.net.rng, []
        while not len(r):
            r = np.sqrt(rng.chisquare(257, 4096))
            r = r[(rel.LO[at] <= np.rint(1024 * r)) & (np.rint(1024 * r) <= rel.HI[at])]
        s.radius[k] = r[0], int(np.rint(1024 * r[0]))
        (x, gamma, kappa), n0 = s.spectrum, rng.standard_normal(s.spectrum[0].shape) * np.sqrt(a.var)
        pull = (1 + a.t) * fft(f.latent(s, k, s.dirs)[:256]) / kappa - (1 - np.sqrt(1 - (1 + a.t) * gamma / kappa ** 2)) / gamma * (x.conj() * fft(n0) / a.var).sum(0)
        y = np.rint(n0 + ifft(x * pull) + 16 * rng.standard_normal(n0.shape)).astype(np.int64).ravel()
        return y[:a.n1], (ML.mat_vec(a.rule.ahat, y[:a.n1] % Q, ML.ZETAS) + y[a.n1:]) % Q // 4092 % 2048

    def pad(f, *label): return np.frombuffer(flow(2 * f.real.size, "pad", label), np.uint16).astype(np.int64) % 2048
    def digest(f, msg): return f.real.digest(f.pub, msg)
    def fit(f, ct): return f.real.fit(None, ct)

    def steer(f, mu, x):
        pick = f.real.steer(f.pub, None, mu, x)
        if pick:
            f.picks[pick[1]] = pick
        return pick and pick[1]

    def exact(f, s, k, ct, dirs, kap):
        g, u, t, b = f.latent(s, k, dirs), f.turn(ct) @ np.array(kap, np.int64) / f.scale, f.r.wide, f.r.big_b
        return int(np.rint((rel.constant(b, t) - u @ g[:256] - np.sqrt(b * b - u @ u) * g[256] - t / 2 * g @ g) / rel.UNIT))

    def score(f, s, k, ct): return f.exact(s, k, ct, s.dirs, s.kap)
    def inside(f, v): return (v - round(f.r.level / 1000 / rel.UNIT)) % f.P < round(3.5 / rel.UNIT)
    def near(f, v, total): return abs((v - total + f.P // 2) % f.P - f.P // 2) <= f.r.signers * f.r.slack
    def short(f, z): return len(z) == 59 and rel.short(z)
    def rows_of(f, seed): return big.projections(seed)

    def respond(f, s, k, ct, label):
        masks = sum(f.real.pad(f.net.pair(*sorted((s.i, j))), label) * (1 if s.i < j else -1) for j in s.S if j != s.i)
        return f.real.respond(s.x[k // f.K]["y"][k][0], ct, s.share, masks)

    def common(f, s, j, k):
        _, o1, o2 = f.turned(s.seed, j, k // f.K)
        return dict(row=f.r, spec=f.spec, o1=o1, o2=o2, shift=f.shifts(s, j, k), c_t=round(rel.constant(f.r.big_b, f.r.wide) / rel.UNIT), lam=[int(x) for x in s.lam[k]])

    def own(f, s, k): return dict(a=np.rint(4096 * s.dirs[k][0]).astype(np.int64), kappa=s.kap, j=s.dirs[k][1]), dict(E=[int(s.e[k])], mu=[int(x) for x in s.mu[k]], r=s.radius[k][1])

    def early(f, s, k, matrix):
        (st, given) = f.own(s, k)
        st.update(f.common(s, s.i, k), turn=np.zeros((256, 128), np.int64))
        w, info = rel.witness(st, s.draws(k), o=0, matrix=lambda y, w: f.rows_of(matrix(O([*y, *w["e"], *w["g"]]))), **given)
        f.trials.append(info["trials"])
        return {n: O(w[n]) for n in ["kappa", "a", "bits", "E", "mu", "y", "e", "g"] + f.more}, O(st["z"])

    def public(f, s, j, k, o, link, pub):
        return dict(f.common(s, j, k), turn=f.turn(s.x[k // f.K]["ct"][k]), o=int(o), l=[int(x) for x in link], G=f.rows_of(s.matrix(j, k, pub[0], pub[3])), z=list(pub[4]))

    def late(f, s, k, st, **lie):
        mine, given = f.own(s, k)
        w, _ = rel.witness(dict(st, **mine), f.net.rng, o=st["o"], matrix=lambda y, w: st["G"].copy(), cheat=True, **given, **lie)
        return {n: O(w[n]) for n in f.later}

    def meets(f, w, st): return all(0 <= d <= 3 for n in f.spec for d in w[n])

    def named(f, key, early, late):
        t, out, at = big.joined(cat([early, late], 1)), dict(kappa=big.joined(key)), 0
        for n, size in f.names:
            out[n], at = t[at:at + size], at + size
        return out

    def lifted(f, t): return big.lifted(big.joined(t))
    def chi(f, pd): return big.obj(big.small(2000, pd)).reshape(400, 5)
    def coefficients(f, w, tags, st, pd): return rel.prove(w, tags, st, f.chi(pd), np.zeros((3, 5), object), np.zeros((3, 5), object))

    def value(f, keys, st, pd, digits, masks, extra):
        left = rel.weigh(keys, big.joined(digits[:, None])[0], st, f.chi(pd), ())
        return (left - sum(rel.kmul(masks[e], rel.Term.power[e]) for e in range(3))) % f.P


def signs(job):
    """Stages of j blocks whose first n attempts are led ahead and proved with their scores."""
    no, sets, j, n, goal, seed = job
    net = World(seed, (), lambda net: Full(net, by[no], sets))
    net.sent = no > 300
    f, out = net.form, dict(signed=0, rounds=0, stages=0, eager=0, lazy=0, proofs=0)
    while out["signed"] < goal:
        msg, S, done = net.rng.bytes(16), sets[out["signed"] % len(sets)], False
        while not done:
            r = Run(net, S, B=j)
            eager = [k for k in range(n)]
            for b in range(j):
                mine = [k for k in eager if k // f.K == b]
                r.bind(b, msg, mine, mine)
            out["stages"], out["rounds"], out["proofs"] = out["stages"] + 1, out["rounds"] + 2, out["proofs"] + sum(j_ == S[0] for y in r.y.values() for j_, _ in y["late"])
            best = [min((k >= n, f.picks[r.y[b]["pick"][k]][0], b, k) for k in ks) for b in range(j) if (ks := r.passing(b))]
            for late_, _, b, k in sorted(best):
                z = r.call(b, k)
                out["rounds"], out["lazy" if late_ else "eager"], out["proofs"] = out["rounds"] + 1 + late_, out["lazy" if late_ else "eager"] + 1, out["proofs"] + late_
                if done := bool(z) and f.real.combine(f.pub, None, f.picks[r.y[b]["pick"][k]], list(z.values()), msg):
                    break
        out["signed"] += 1
    led = sum(q.sent["listed after"] for q in net.ps if q.sent) / (59 * f.late_size / 8 + 24)
    total = lambda name: sum(q.sent.get(name, 0) for q in net.ps)
    seen = [total("listed ahead") / led, total("listed after") / led, total("handed ahead") / led / (f.T - 1), total("handed after") / led / (f.T - 1)]
    good = all(f.real.taken) and len(f.real.taken) == goal and not net.refused and not net.seen.false and not any(q.marks for q in net.ps) and all(abs(a / b - 1) < 0.02 for a, b in zip(seen, model.proof(by[no], 1)))
    x, due = np.array(f.handed), np.array([model.chunks(sum(f.sizes[:4]), model.FIT[0]), model.chunks(f.late_size + f.chosen, model.FIT[1])])
    assert abs(model.smp.sample("P", f.lanes) + due.sum() - model.proof(by[no], 1)[2]) < 1e-9
    return good, x / due.sum(), "row %d, %s: %d signatures that the stock verifier takes, in %d rounds and %d stages; %d answers on eager attempts and %d on others, %d proofs by a party, %.2f trials; bytes of a proof %s, by the count %s; counters toward one verifier, over %d hands, %.2f + %.2f = %.2f +- %.2f, by the count %.2f + %.2f = %.2f" % (
        no, by[no].name, len(f.real.taken), out["rounds"], out["stages"], out["eager"], out["lazy"], out["proofs"], np.mean(f.trials), ", ".join("%.0f" % x for x in seen), ", ".join("%.0f" % x for x in model.proof(by[no], 1)),
        len(x), *x.mean(0), x.sum(1).mean(), x.sum(1).std() / np.sqrt(len(x)), *due, due.sum())


def lucky(no):
    """The first seed whose first coin lies 0.8 to 2.5 nats over the level, so that the one eager attempt is likely to pass."""
    def first(seed):
        g = np.random.default_rng(seed)
        g.bytes(32), g.bytes(16), g.bytes(16)
        return g.exponential() - by[no].level / 1000
    return next(s for s in range(no, 10 ** 4) if 0.8 < first(s) < 2.5)


def lies(seed):
    """One cheater at 7 of 10, on an attempt in the window. Each lie must be refused at the named test, and mark the cheater or nobody."""
    S, out = tuple(range(7)), []
    net = World(seed, (), lambda net: Full(net, by[61], [S]))
    f = net.form

    def redo(move=0, **lie):
        def score(r, out):
            p = r.p[6]
            out[6][0][0] = p.x[0]["o"][0] = (p.x[0]["o"][0] + move) % f.P
            out[6][1][0] = dict(p.late(0, **lie), early=out[6][1][0]["early"])
        return dict(score=score)

    def bent(tagged, *path):
        def score(r, out):
            p = r.p[6 if tagged else 1]
            for h, (x, _) in out[p.i][1][0]["hand"].items():
                y = dict(after=x, ahead=out[p.i][1][0]["early"][1][h])
                for k in path[:-1]:
                    y = y[k]
                y[path[-1]] = y[path[-1]] + 1
                if tagged:
                    out[6][1][0]["hand"][h] = x, p.tag(6, h, "proof", p.led[0]["kept"][h][1], p.led[0]["pub"], p.led[0]["hand"][h], x)
        return dict(score=score)
    for text, hook, rule, marks in (("no lie", {}, None, set()), ("a score past the slack", redo(2 * by[61].slack), "digit test", {6}), ("a false high part of the cut", redo(n1=lambda t: t + 1), "digit test", {6}),
                                    ("a moved chosen sample under a valid tag", bent(True, "after", 0, 3), "digit test", {6}), ("a moved sum of an honest prover", bent(False, "after", 1, 2), "tag on the proof", set()),
                                    ("a changed early counter of an honest prover", bent(False, "ahead", 1, 0, (3, 2)), "tag on the proof", set())):
        net.ps, net.refused = None, []
        while True:
            r = Run(net, S, bad=(6,), coin=round((by[61].level / 1000 + 1.7) / rel.UNIT), **hook)
            if r.bind(0, b"message", [0])["o"][0][0] is not None:
                break
        got = r.call(0, 0)
        ok = bool(got) == (rule is None) and {x[2] for x in net.refused} == ({rule} if rule else set()) and all(p.marks == marks for p in net.ps[2:6]) and not net.seen.false
        out.append((ok, "control, %s: %s" % (text, "refused at " + rule if rule else "all answer")))
    return out


if __name__ == "__main__":
    two = lambda t, n: [tuple(range(t)), tuple(range(n - t, n))]
    jobs = [(64, two(17, 25), 2, 1, 1, lucky(64)), (364, two(17, 25), 2, 1, 1, lucky(364)), (341, two(7, 10), 2, 3, 3, 2), (61, two(7, 10), 2, 2, 4, 1)]
    jobs = [x for x in jobs if not sys.argv[1:] or str(x[0]) in sys.argv[1:]]
    with Workers(2) as workers:
        a, b = workers.map_async(signs, jobs, 1), workers.apply_async(lies, (3,))
        runs, share = a.get(), np.concatenate([x[1] for x in a.get()]).sum(1)
        lines = [(x[0], x[2]) for x in runs] + [(abs(share.mean() - 1) < 0.02, "counters on all rows, over %d hands: %.2f +- %.2f%% under the count" % (len(share), 100 * (1 - share.mean()), 100 * share.std() / np.sqrt(len(share))))] + b.get()
    for ok, text in lines:
        print("ok  " if ok else "FAIL", text)
    print("all checks and controls hold" if all(x[0] for x in lines) else "FAILED")
    sys.exit(0 if all(x[0] for x in lines) else 1)
