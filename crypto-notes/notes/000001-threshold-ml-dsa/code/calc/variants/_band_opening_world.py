"""The coordinator, the adversary's readers and the judges for the toy on band opening.

A reader takes opened values only. A judge compares its output with the values in the box.
"""
import itertools

from _band_opening_parties import *

SIGNED = []
HALFWAY = np.full(N1 + N2, Q // 2)


class World(Net):
    kind = Member

    def seat(n, N=4, f=1, bad=(4,), T=None, S=None):
        n.N, n.f, n.T, n.bad, n.boxes, n.count, n.hidden = N, f, T or N - f, bad, {}, itertools.count(), n.rng.bytes(32)
        n.S, n.rho = list(range(1, N + 1)), n.rng.bytes(32)
        n.good, n.A = [j for j in n.S if j not in bad], matrix(n.rho)
        n.s1, n.s2 = n.rng.integers(-4, 5, N1), n.rng.integers(-4, 5, N2)
        n.t = (times(n.A, n.s1) + n.s2) % Q
        k = {(i, j): n.rng.bytes(32) for i in n.S for j in n.S if i < j}
        n.pairs = {i: {j: k[min(i, j), max(i, j)] for j in n.S if j != i} for i in n.S}
        n.p, sh = {j: n.kind(n, j, j in bad) for j in n.S}, n.share(n.s1)
        for j in n.S:
            n.p[j].disk["key"] = dict(rho=n.rho, t=n.t, s1=sh[j], setting=WIDE, N=N, T=n.T, f=f)
        n.S = S or n.S
        return n

    def share(n, x):
        co = [x % Q] + [n.rng.integers(0, Q, x.shape) for _ in range(n.f)]
        return {j: sum(c * pow(j, i, Q) % Q for i, c in enumerate(co)) % Q for j in n.S}

    def each(n, name, who=None, per=None, **msg):
        out = {j: getattr(n.p[j], name)(**dict(msg, **(per or {}).get(j, {}))) for j in who or n.S}
        return None if any(v is None for v in out.values()) else out

    def batch(n, task={}, again=False, **told):
        n.nonces = n.nonces if again else {j: v["nonce"] for j, v in n.each("hello").items()}
        out = n.each("join", task=dict(setting="wide", S=n.S, T=n.T, f=n.f) | task, nonces=n.nonces, **told)
        if out:
            n.sid = out[1]["sid"]
            n.boxes[n.sid] = n.box = Box(n, n.sid, n.share, n.p[n.good[0]].keeps)
        return out

    def prepare(n, roots=lambda r: r, d=lambda v: v, later=None, plant=None, a=None, who=None):
        a = next(n.count) if a is None else a
        r, v = n.box.draw(a, n.A, plant)
        n.each("prepare", sid=n.sid, a=a, roots=roots(r), d=d(v))
        [n.p[j].check(sid=n.sid, a=a, **({"d": later(v)} if later else {})) for j in (n.S if who is None else who)]
        return a

    def approve(n, msg, who=None): [n.p[j].approved.add(msg) for j in who or n.S]
    def tags(n, out, who): return {j: dict(tags={i: v["tags"].get(j) for i, v in out.items()}) for j in who}

    def value(n, out):
        """What f + 1 shares give."""
        base = list(out)[:n.f + 1]
        return sum(w * out[j]["vec"] % Q for w, j in zip(lagrange(base, 0), base)) % Q

    def opening(n, out, who, false=None):
        """The message that opens a vector to each party. A false value moves the vector of a corrupt party."""
        per = n.tags(out, who)
        for j in who:
            base = [i for i in reversed(list(out)) if i != j][:n.f]
            per[j]["vecs"] = {i: out[i]["vec"] for i in base}
            if false is not None:
                c, own = n.bad[0] if j in n.good else n.good[0], out[j]["vec"]
                per[j]["vecs"] = {c: (own + (false - own) * ((c - j) * pow(-j, -1, Q) % Q)) % Q}
        return per

    def finish(n, a, msg, who=None, upto=6, lie=None):
        """Steps 3 to 6. lie holds false values and copies by step. It gives what the coordinator saw."""
        lie, who, v = lie or {}, who or n.S, dict(a=a, msg=msg)
        go = lambda name, per, k: n.each(name, who, per, sid=n.sid, a=a, **lie.get(k, {}))
        at = lambda k: lie[k](v) if k in lie else None
        if not (out := n.each("request", who, sid=n.sid, a=a, msg=msg, **lie.get(2, {}))) or not (out := go("step3", n.tags(out, who), 3)):
            return v
        v["digits"] = n.value(out)
        if "ct" in lie:
            lie[4] = dict(ct=lie["ct"](v))
        if upto < 4 or not (out := go("step4", n.opening(out, who, at("w1")), 4)):
            return v
        v["out"], v["psi"] = out, n.value(out)
        v.update(w1=high(at("w1") if "w1" in lie else v["digits"], n.told(a)), t=lie.get("t", n.t))
        v["ct"] = lie.get(4, {}).get("ct") or challenge(lie.get(2, {}).get("mu") or mu_of(n.rho, n.t, msg), v["w1"])
        v["c"] = sample_in_ball(v["ct"])
        if "told" in lie:
            lie[5] = dict(told=lie["told"](v))
        if upto < 5 or not (out := go("step5", n.opening(out, who, at("psi")), 5)):
            return v
        v["band"] = n.value(out)
        if upto < 6 or not (out := go("step6", n.opening(out, who, at("masks")), 6)) or out[who[0]]["vec"] is None:
            return v
        out = {j: x for j, x in out.items() if x["vec"] is not None}
        v["last"], v["m"] = out, n.value(out)
        return v

    def own(n, a): return n.p[n.bad[0]].runs[n.sid]["att"][a]
    def answer(n, a, ct): return dict(vec=n.p[n.bad[0]].responses(n.p[n.bad[0]].runs[n.sid], n.own(a) | dict(c=sample_in_ball(ct)), None))
    def told(n, a): return n.p[n.bad[0] if n.bad else 1].runs[n.sid]["att"][a]["d"]
    def view(n, v): return v["psi"], offset(n.told(v["a"])), v["w1"], low(v["c"], v["t"])

    def truth(n, v):
        """The response, and whether a true value wraps or fails a norm test. Hints are not read."""
        at, cs1, cs2 = n.box.att[v["a"]], centre(by(v["c"], n.s1)), centre(by(v["c"], n.s2))
        o = offset(at["D"])
        X = o + (at["x"] - o) % Q
        return at["y"] + cs1, not (inside(at["xi"] + 8 * cs1).all() and judge(X - 16 * cs2, o, (at["u"] - X) % 16, 0).all())

    def refused_z(n, v, z):
        """The judge: z is the response of such an attempt."""
        true, fails = n.truth(v)
        return z is not None and fails and np.array_equal(z, true)

    def key(n, s): return s is not None and np.array_equal(centre(s), n.s1)
    def image(n, v, z): return (times(n.A, z) - by(v["c"], n.t)) % Q

    def from_m(n, v, m, shift=0, width=16 * WIDE["W2"]):
        """z from psi and all of m, by trial of the wraps."""
        b = (v["psi"][:N1] - 8 * m) % Q
        near = np.flatnonzero(~inside(b))
        for g in itertools.product((0, 1), repeat=len(near)) if len(near) < 9 else ():
            z = b.copy()
            z[near] += np.array(g, np.int64) * np.where(b[near] < HALF, Q, -Q)
            z = z // 8 - Y0
            if ((v["psi"][N1:] - 16 * (n.image(v, z) + V0) - shift) % Q < width).mean() > 0.9:
                return z

    def rows(n, v, m2, at):
        """A z at the places at, from m' there, and the places where the low part may have wrapped."""
        b = (v["psi"][N1:][at] - 16 * m2) % Q
        u = (b + v["w1"][at]) % 16
        return ((b - u) * pow(16, -1, Q) - V0 + by(v["c"], n.t)[at]) % Q, (b < 16 * BETA) | (b >= Q - 16 * BETA - 256), np.where(b < HALF, -1, 1)

    def from_m2(n, v, m2):
        """z from all of m', slot by slot on five rows of A."""
        az, near, sign = n.rows(v, m2, np.arange(N2))
        near = np.flatnonzero(near)
        for g in itertools.product((0, 1), repeat=len(near)) if len(near) < 7 else ():
            b = az.copy()
            u = (v["psi"][N1:][near] - 16 * m2[near]) % Q + v["w1"][near]
            g = np.array(g, np.int64) * sign[near]
            b[near] = (b[near] + (u % 16 - (u - g) % 16) * pow(16, -1, Q)) % Q
            z = centre(back(solve(n.A[:5].transpose(2, 0, 1), fwd(b).reshape(6, 256)[:5].T).T.ravel()))
            if np.abs(z).max() < G1 + BETA:
                return z

    def from_parts(n, v, places, masks):
        """z from masks at some places of both parts, by elimination."""
        I, J = places[places < N1], places[places >= N1] - N1
        az, near, _ = n.rows(v, masks[len(I):], J)
        U, b = np.setdiff1d(np.arange(N1), I), (v["psi"][I] - 8 * masks[:len(I)]) % Q
        doubt = I[~inside(b)]
        U, keep = np.union1d(U, doubt), inside(b)
        z = zeros(N1)
        z[I[keep]] = b[keep] // 8 - Y0
        J, rhs = J[~near], (az - times(n.A, z)[J])[~near]
        if len(J) < len(U):
            return None
        a, k = back(n.A.ravel()).reshape(6, 5, 256), J[:, None] % 256 - U[None, :] % 256
        M = np.c_[a[J[:, None] // 256, U[None, :] // 256, k % 256] * np.where(k < 0, -1, 1) % Q, rhs % Q][:len(U) + 20]
        for i in range(len(U)):
            p = i + np.flatnonzero(M[i:, i])[:1]
            if not len(p):
                return None
            M[[i, p[0]]] = M[[p[0], i]]
            M[i] = M[i] * pow(int(M[i, i]), -1, Q) % Q
            col = M[:, i].copy()
            col[i] = 0
            M[:, i:] = (M[:, i:] - col[:, None] * M[i, i:]) % Q
        z[U] = centre(M[:len(U), -1])
        return z

    def steps(n, v, rounded, shift=0):
        """From an accepted attempt: the distance of each place from the edge of w1, the step over the edge that the reader names, and the true step. The reader takes D as it was opened."""
        at = n.box.att[v["a"]]
        g = n.image(v, (v["psi"][:N1] - 8 * v["m"]) % Q // 8 - Y0)
        u = (v["psi"][N1:] + shift - 16 * (g + V0)) % Q % 16
        b, edge = (16 * (g + V0) + u - at["D"]) % Q, 256 * ((Q - rounded) >> 8)
        step, a0 = (b - u + n.told(v["a"]) + v["w1"] - (b >= edge) + 8) % 16 - 8, centre(b - edge)
        return a0, step, np.where(np.abs(a0) < 16 * BETA, 1 * (a0 + 16 * centre(by(v["c"], n.s2)) >= 0) - (a0 >= 0), 0)

    def sides(n, v, rounded, shift=0):
        """The places within 70 of the edge, if the reader names the side of c s2 truly at all places."""
        a0, step, true = n.steps(v, rounded, shift)
        return int((np.abs(a0) < 16 * 70).sum()) if np.array_equal(step, true) else 0


def passing(n, v, band):
    """For each member of the band the masks in range under which it passes with no hint."""
    psi, o, w1, e = n.view(v)
    out = []
    for i in band:
        m = np.arange(WIDE["W"] if i < N1 else WIDE["W2"])
        out.append(np.flatnonzero(inside((psi[i] - 8 * m) % Q) if i < N1 else judge((psi[i] - 16 * m) % Q, o[i - N1], w1[i - N1], e[i - N1]) == 1))
    return out


def fitting(n, v, band, true=None):
    """Masks in range that pass. Given the true ones, they also keep the sum."""
    ok = passing(n, v, band)
    if true is None:
        return np.array([p[0] if len(p) else 0 for p in ok], np.int64)
    out = np.array([p[np.abs(p - m).argmin()] if len(p) else m for p, m in zip(ok, true)], np.int64)
    for i, p in enumerate(ok):
        if len(p):
            out[i] = p[np.abs(p - (out[i] + true.sum() - out.sum())).argmin()]
    return out
