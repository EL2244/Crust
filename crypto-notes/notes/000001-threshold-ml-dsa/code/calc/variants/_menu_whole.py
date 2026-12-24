"""Keys, nonces, scores and signatures at full size for glaze_menu_toy.py, in floating point, under the seed 01 ... 01 of the matrix."""
import hashlib
from math import exp, log

import _glaze_menu as rows
from _counted_world import ST
from _menu_parties import *
from _sized_real import P1, SPREAD, UNIT, fft, ifft
from _sized_steer import ML, Q, RHO, Rule, admissible

GOAL = {"65": 2, "87": 3}      # signatures on each row


class Whole:
    q, big, keep = P1, Q, False

    def __init__(a, name):
        a.rows = {r.no: r for r in rows.MENU if r.fmt.name == name and (r.h, r.tune) == (6, "17")}
        a.ps, a.menus, a.rules, a.picks, a.taken = ML.SETS[int(name)], {1: tuple(sorted(a.rows))}, {}, {}, []
        a.n1, a.n2, a.ahat, one = a.ps.n1, a.ps.n2, ML.expand_a(a.ps, RHO), next(iter(a.rows.values()))
        a.rho, a.one = np.repeat([w / 1000 for w in one.rho], [a.n1, a.n2]), one.key
        a.code = {no: dict(cls=(17, 25, 6), size=r.signers, level=round(r.level / 1000 * UNIT), width=round(3.5 * UNIT), K=r.k, columns=repr(tuple(r[:22]))) for no, r in a.rows.items()}
        a.var = {no: np.repeat([float(r.variances[x]) for x in (0, 2, 1)], [a.ps.l, 1, a.ps.k - 1])[:, None] for no, r in a.rows.items()}

    def key(a, cls): return a.one
    def uniform(a, net, key, count): return rng_of(key).integers(0, P1, count)
    def wide(a, net, key, count): return rng_of(key).integers(0, Q, count)
    def copy(a, net, key, alpha): return np.rint(np.random.default_rng(list(key)).standard_normal(len(a.rho)) * a.rho * (sqrt(alpha) * 32)).astype(np.int64)
    def part(a, net, key, copy, m, noise): return (copy + np.rint(rng_of(key).standard_normal(len(copy)) * 32 * m * sqrt(8)).astype(np.int64) + 16 * m) // (32 * m)
    def matrix(a, rho): return a.ahat
    def image(a, A, x): return (ML.mat_vec(A, x[:a.n1] % Q, ML.ZETAS) + x[a.n1:]) % Q
    def pack(a, x, over=0): return x
    def sized(a, p, count): return isinstance(p, np.ndarray) and len(p) == count
    def below(a, p): return bool((p < Q).all())
    def unpack(a, p): return p
    rest = Vectors.rest

    def tested(a, rest, row):
        r, x = a.rows[row], fft(rest.reshape(-1, 256) / 2520)
        gamma = (abs(x) ** 2 / a.var[row]).sum(0)
        return dict(row=row, x=x, gamma=gamma, kappa=np.sqrt((1 + r.wide) * gamma / (1 - float(r.omega2))))

    def passes(a, net, at, rest):
        r, t = a.rows[at[3]], a.tested(rest, at[3])
        bound = lambda v: a.ps.tau * v.mean() + SPREAD[a.ps.name] * v.std()
        floor = all(((x / 2520 / w) ** 2).mean() >= r.rest / 2 for x, w in zip(np.split(rest, [a.n1]), np.split(a.rho, [a.n1])))
        return floor and bound(t["kappa"] ** 2) <= r.big_b ** 2 and (1 + r.wide) * bound(t["gamma"]) <= r.big_b ** 2 - (r.d0 / 1e4) ** 2

    def coin(a, x): return int(-UNIT * log((x % 2**53 + 1) / 2**53))
    def latent(a, at): return rng_of("latent", at).standard_normal(257)
    def fit(a, ct): return len(ct) == a.ps.ctilde and admissible(a.ps, ML.sample_in_ball(a.ps, ct))
    def public(a, rec): return ML.pk_encode(RHO, ML.power2round(rec["t"])[0])
    def digest(a, rec, msg): return ML.message_hash(a.public(rec), b"", msg)

    def score(a, t, at, ct):
        r, g, k = a.rows[t["row"]], a.latent(at), ifft(t["kappa"] * fft(ML.sample_in_ball(a.ps, ct)))
        const = 128.5 * log(1 + r.wide) - r.big_b ** 2 / (2 * (1 + r.wide))
        return int(np.rint(UNIT * (const - k @ g[:256] - np.sqrt(r.big_b ** 2 - k @ k) * g[256] - r.wide / 2 * g @ g)))

    def nonce(a, net, A, t, at, key):
        r, var, x = a.rows[t["row"]], a.var[t["row"]], t["x"]
        rng = rng_of(key)
        n0 = rng.standard_normal(x.shape) * np.sqrt(var)
        pull = (1 + r.wide) * fft(a.latent(at)[:256]) / t["kappa"] - (1 - np.sqrt(float(r.omega2))) / t["gamma"] * (x.conj() * fft(n0) / var).sum(0)
        y = np.rint(n0 + ifft(x * pull) + 16 * rng.standard_normal(n0.shape)).astype(np.int64).ravel()
        return y[:a.n1], a.image(A, y) // 4092 % 2048

    def steer(a, rec, row, mu, x):
        at = H("pick", row, mu, x)      # the rule reads public values, so one run of it serves all parties of the toy
        if at not in a.picks:
            if row not in a.rules:
                a.rules[row] = Rule(a.ps, ML.power2round(rec["t"])[1], a.rows[row].dev2, a.rows[row].signers)
            a.picks[at] = a.rules[row].steer(mu, x)
        return a.picks[at]

    def respond(a, y, ct, share, masks): return y + ML.times(ML.sample_in_ball(a.ps, ct), share) + masks

    def combine(a, rec, row, pick, z, msg):
        _, ct, shift, w1 = pick
        z = (sum(z) + shift + P1 // 2) % P1 - P1 // 2
        sig = ST.combine(a.ps, a.ahat, ML.power2round(rec["t"])[0], w1, ct, ML.sample_in_ball(a.ps, ct), z % Q)
        if sig:
            a.taken.append(ML.stock_verify(a.ps, a.public(rec), b"", msg, sig) and not ML.stock_verify(a.ps, a.public(rec), b"", msg + b"x", sig))
        return bool(sig)


class Quiet(Land):
    """No view is kept."""

    def rule(n, parents, child): pass
    def tell(n, *keys): pass
    def show(n, x): return x
    def F(n, key, *label, size=32): return hashlib.shake_256(key + repr(label).encode()).digest(size)
    def G(n, parents, *label): return hashlib.shake_256(b"".join(parents) + repr(label).encode()).digest(32)


def whole(name):
    """One key by the five rounds among 25 parties. The sizes take turns, on a new set for each signature, with one restart of all parties. The check reads these sets only."""
    n = Quiet(int(name), alg=Whole(name))
    a, out = n.alg, []
    todo = sorted((t, no, tuple(sorted(n.rng.permutation(25)[:r.signers].tolist()))) for no, r in a.rows.items() for t in range(GOAL[name]))
    n.sample, g, count = [S for *_, S in todo], Team(n, 1), {no: np.zeros(5, int) for no in a.rows}
    ok = g.make()
    seeds = max(len(p.disk["string", g.kid, i]["string"]["body"]["seeds"]) for i, p in enumerate(g.p))
    for at, (_, no, S) in enumerate(todo):
        if at == len(todo) // 2:
            [p.restart() for p in g.p]
            ok = ok and g.load()
        was = list(g.count.values())
        ok = ok and g.sign(no, S, b"message %d" % at, 400, a.rows[no].side)
        count[no] += [*(x - y for x, y in zip(g.count.values(), was)), 1]
    for no, (tried, passed, calls, _, made) in count.items():
        r = a.rows[no]
        if made:
            out.append("     row %d, %d sign: %d signatures; attempts %d, in the window %d (by the level %.1f), calls %d" % (no, r.signers, made, tried, passed, tried * (1 - exp(-3.5)) / exp(r.level / 1000), calls))
    due, got = sum(c[0] * (1 - exp(-3.5)) / exp(a.rows[no].level / 1000) for no, c in count.items()), sum(c[1] for c in count.values())
    half, over = sum(c[0] / exp(a.rows[no].level / 2000) for no, c in count.items()), sum(c[3] for c in count.values())
    ok = ok and abs(over - half) < 3 * half ** 0.5 and all(a.taken) and len(a.taken) == len(todo) and not n.bad and not n.refused and abs(got - due) < 3.5 * due ** 0.5 + 1
    _, no, S = next(x for x in todo if len(x[2]) == 21)      # a control: one member of 21 raises its score
    g.p[S[0]].lie["score"] = UNIT
    ended, marks = g.sign(no, S, b"a false score", 400, a.rows[no].side) is None, [i for i in S if S[0] in g.p[i].disk["store", g.kid]["marks"]]
    out.append(("ok   " if ended and marks == list(S[1:17]) else "FAIL ") + "a false score in a set of 21 ends the call, and %d members mark its sender" % len(marks))
    return [("ok   " if ok else "FAIL ") + "ML-DSA-%s, 17 of 25 on groups of six, with no dealer and at most %d stored seeds, a menu of %d rows: the stock verifier took %d of %d; in the window %d, by the levels %.1f; over half the level %d, by the levels %.0f"
            % (name, seeds, len(a.rows), sum(a.taken), len(todo), got, due, over, half)] + out
