"""Parties of the key test (proofs/nunatak-ot-keys.md, Table K). Tags on trees, channels, names of sessions and key generation are ideal. All else is real."""
import numpy as np

from _inputs_kit import Net, Party, flow, step


class Sizes:
    """p: the prime; n, r: the field F_p[X]/(X^n - r); values: residues of a share; sets: sizes of the digits of one coordinate; coords: coordinates of a session key; m, dig: product trees and their digits."""

    def __init__(z, p, n, r, values, sets, coords, m, dig, eta):
        z.p, z.n, z.r, z.values, z.m, z.dig, z.eta = p, n, r, values, m, dig, eta
        z.L, z.sets, z.per = -(-values // n), sets * coords, len(sets)
        z.base = [int(np.prod(sets[:b])) for b in range(len(sets))]

    def mat(z, e):
        """The matrix of the product by e."""
        i, j = np.indices((z.n, z.n))
        return np.where(i >= j, e[(i - j) % z.n], z.r * e[(i - j) % z.n]) % z.p

    def mul(z, e, x): return (z.mat(e) * x[None, :] % z.p).sum(1) % z.p
    def draw(z, rng, *shape): return rng.integers(0, z.p, shape)
    def expand(z, count, *label): return (np.frombuffer(flow(8 * count * z.n, *label), "<u8") % z.p).astype(np.int64).reshape(count, z.n)
    def pack(z, x): return np.concatenate([x, np.zeros(z.L * z.n - z.values, np.int64)]).reshape(z.L, z.n)

    def inner(z, chi, x):
        """The sum of chi_e x_e over rows of elements."""
        return sum(z.mul(c, v) for c, v in zip(chi, x, strict=True)) % z.p

    def phi(z, chi, v): return (z.inner(chi, z.pack(v[:z.values])) + v[z.values:]) % z.p
    def psi(z, ct, v): return (z.mul(ct, v[:z.n]) + v[z.n:]) % z.p
    def weights(z, name, seed): w = z.expand(z.L + 1, "weights", name, seed); return w[:-1], w[-1]
    def gadget(z, name, seed, m): return z.expand(m, "gadget", name, seed)
    def turn(z, g, b): return (g * np.asarray(b)[:, None] % z.p).sum(0) % z.p
    def join(z, rows): return np.array([sum(z.base[b] * rows[a + b] for b in range(z.per)) % z.p for a in range(0, len(z.sets), z.per)])

    def inv(z, e): return solve(z.mat(e), np.eye(z.n, dtype=np.int64)[0], z.p)


def solve(A, b, p, want=None):
    """The first entries of the solution of A x = b modulo p, or None if they are not fixed."""
    A = np.concatenate([np.array(A) % p, (np.array(b) % p)[:, None]], 1)[:, ::1].astype(np.int64)
    cols, want = A.shape[1] - 1, want or A.shape[1] - 1
    order, piv, r = list(range(want, cols)) + list(range(want)), {}, 0
    for c in order:
        hit = np.nonzero(A[r:, c])[0] if r < len(A) else []
        if len(hit):
            A[[r, r + hit[0]]] = A[[r + hit[0], r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
            for i in np.nonzero(A[:, c])[0]:
                if i != r:
                    A[i] = (A[i] - A[i, c] * A[r]) % p
            piv[c], r = r, r + 1
    return np.array([A[piv[c], -1] for c in range(want)]) if all(c in piv for c in range(want)) and not A[r:, -1].any() else None


TINY = Sizes(241, 3, 7, 5, [15, 16], 3, 24, 16, 1)
PAIR = Sizes(257, 2, 3, 5, [16, 16], 2, 24, 16, 1)
SMALL = Sizes(257, 4, 3, 7, [16, 16], 4, 24, 16, 1)
FULL = Sizes(8380417, 9, 2, 2816, [256, 256, 127], 6, 62, 256, 4)


class World(Net):
    """The ideal parts: the dealer, names of sessions and tags on trees."""

    def deal(w, T, corrupt, z=SMALL):
        """T of T. The key is short, shares lie on a polynomial, and each ordered pair has stored MACs."""
        w.z, w.T, w.count, w.digits, w.calls, w.named = z, T, 0, {}, {}, {}
        w.key = w.rng.integers(-z.eta, z.eta + 1, z.values) % z.p
        co = [w.key] + [z.draw(w.rng, z.values) for _ in range(T - 1)]
        w.shares = [sum(c * pow(i + 1, k, z.p) % z.p for k, c in enumerate(co)) % z.p for i in range(T)]
        w.ps = [Signer(w, i, i in corrupt) for i in range(T)]
        rec = [dict(share=w.shares[i], pad=z.draw(w.rng, z.n) * (i in corrupt or w.ps[i].keeps("pad")), Delta=z.draw(w.rng, z.n), M={}, K={}) for i in range(T)]
        for j in range(T):
            for h in set(range(T)) - {j}:
                rec[h]["K"][j] = K = z.draw(w.rng, z.L + 1, z.n)
                rec[j]["M"][h] = np.array([(k + z.mul(rec[h]["Delta"], v)) % z.p for k, v in zip(K, [*z.pack(w.shares[j]), rec[j]["pad"]])])
        for s, r in zip(w.ps, rec):
            s.rec, s.kept = r, {}
        return w.ps

    def session(w):
        w.count += 1
        for s in w.ps:
            s.start(name=w.count)
        return w.count

    def enter(w, name, j, h, use, x, M=None):
        """A call of the prover. A corrupt prover names M, and a corrupt verifier may have named K."""
        d, K = np.array(w.digits[name, j, h, use])[:, None], w.named.get((name, j, h, use))
        M = M if M is not None else (K + d * x) % w.z.p if K is not None else w.z.draw(w.rng, *x.shape)
        w.calls[name, j, h, use] = (M - d * x) % w.z.p
        return M

    def keys(w, name, j, h, use): return w.calls.get((name, j, h, use))


class Signer(Party):
    def draw(s, rule, slot, make):
        """A fresh draw, or with the rule dropped the value that this slot took before."""
        if s.keeps(rule) or s.corrupt or slot not in s.kept:
            s.kept[slot] = make()
        return s.kept[slot]

    def start(s, name):
        z, rng = s.net.z, s.net.rng
        back = not s.keeps("only the record returns") and not s.corrupt and getattr(s, "old", None)
        s.ses, s.ended, s.S = name, False, [i for i in range(s.net.T) if i != s.name]
        s.d = back[2] if back else [int(rng.integers(k)) for k in z.sets]
        s.P, s.V, s.ok = ({h: {k: v for k, v in back[0][h].items() if k in ("nu", "a")} for h in s.S} if back else {h: {} for h in s.S}), {j: {} for j in s.S}, {}
        s.b = dict(back[1]) if back else {}
        s.old = (s.P, s.b, s.d)

    def test(s, rule, holds):
        """A test that reads a key. A failure ends the session."""
        if s.keeps(rule) and not holds:
            s.ended = s.keeps("a failure ends")
            s.need(**{rule: False})

    def at(s, run, stage, rule):
        s.need(a_failure_ends=not s.ended, **{rule: run.get("stage") == stage})

    @step("frm", "sets")
    def probe(s, frm, sets):
        """The test of the ideal tags: one set for each session tree in turn, once for a pair, before its start."""
        s.need(a_failure_ends=not s.ended)
        if s.V[frm]:
            return None
        s.V[frm]["probed"], out = True, []
        for d, I in zip(s.d, sets):
            out.append(d in I)
            if d not in I:
                s.V[frm]["missed"] = True
            if d not in I and s.keeps("a failure ends"):
                s.ended = True
                break
        return dict(hits=out)

    @step("frm", "m?")
    def trees(s, frm, m=None):
        """The start at a verifier. It forms the run, so a second start would give a new run on the digits that the trees hold."""
        z, run = s.net.z, s.V[frm]
        s.at(run, None, "starts once")
        s.need(trees_passed="missed" not in run)
        run.clear()
        m = z.m if s.keeps("count of trees") or m is None else m
        make = lambda: [int(x) for x in s.net.rng.integers(0, z.dig, m)]
        one = s.draw("digits for a session", ("b", frm), make)
        if not s.keeps("digits for a partner") and not s.corrupt:
            one = next(iter(s.b.values()), one)
        s.b.setdefault(frm, one)
        s.net.digits[s.ses, frm, s.name, "session"], s.net.digits[s.ses, frm, s.name, "product"] = s.d, s.b[frm]
        run["stage"] = 2
        if not s.keeps("second seed after the check") and not s.corrupt:
            run["seed2"] = s.fresh()
            return dict(seed2=run["seed2"])
        return {}

    @step("to")
    def bind(s, to):
        z, run, w = s.net.z, s.P[to], s.net
        m = len(w.digits[s.ses, s.name, to, "product"])
        s.need(a_failure_ends=not s.ended, binds_once="stage" not in run, count_at_the_prover=m == z.m)
        for v in ("nu", "a"):
            one = s.draw(v + " for a session", (v, to), lambda: z.draw(w.rng, z.n))
            if not s.keeps(v + " for a partner") and not s.corrupt:
                one = s.kept.setdefault((v, "session", s.ses), one)
            run.setdefault(v, one)
        x, v = np.concatenate([s.rec["share"], (s.rec["pad"] + run["nu"]) % z.p]), np.concatenate([run["nu"], run["a"]])
        run.update(stage=3, x=x, v=v, M=w.enter(s.ses, s.name, to, "session", np.tile(x, (len(z.sets), 1))), Mp=w.enter(s.ses, s.name, to, "product", np.tile(v, (m, 1))))
        return {}

    @step("frm")
    def weights(s, frm):
        run, w = s.V[frm], s.net
        s.at(run, 2, "seed once")
        s.need(waits_for_the_session_call=w.keys(s.ses, frm, s.name, "session") is not None, waits_for_the_product_call=w.keys(s.ses, frm, s.name, "product") is not None)
        run.update(stage=4, held=[w.keys(s.ses, frm, s.name, u) for u in ("session", "product")], seed=s.draw("first seed fresh", ("seed", frm), s.fresh))
        return dict(seed=run["seed"])

    def label(s, j, h): return (s.ses, j, h) if s.keeps("name in the hash") or "name in the hash" not in s.net.drop else ()

    @step("frm", "seed")
    def show(s, frm, seed):
        z, run = s.net.z, s.P[frm]
        s.need(a_failure_ends=not s.ended, shows_once=run.get("stage") == 3 and "shown" not in run)
        run["chi"], ct = z.weights((s.ses, s.name, frm), seed)
        run.update(stage=5, shown=True)
        return dict(y=z.phi(run["chi"], run["x"]), theta=z.psi(ct, run["v"]), tags=np.array([z.phi(run["chi"], M) for M in run["M"]]), ptags=np.array([z.psi(ct, M) for M in run["Mp"]]))

    @step("frm", "y", "theta", "tags", "ptags")
    def turn(s, frm, y, theta, tags, ptags):
        z, run, w = s.net.z, s.V[frm], s.net
        s.at(run, 4, "turns once")
        s.need(turns_once="turned" not in run, count_of_tags=len(tags) == len(z.sets) and len(ptags) == len(s.b[frm]))
        run.update(stage=0, turned=True)
        chi, ct = z.weights((s.ses, frm, s.name), run["seed"])
        K, Kp = [k if k is not None and s.keeps("keys are held") else w.keys(s.ses, frm, s.name, u) for k, u in zip(run["held"], ("session", "product"))]
        b = s.b[frm]
        s.test("session tags", all(((z.phi(chi, k) + d * y - t) % z.p == 0).all() for k, d, t in zip(K, s.d, tags)))
        s.test("product tags", all(((z.psi(ct, k) + d * theta - t) % z.p == 0).all() for k, d, t in zip(Kp, b, ptags)))
        seed = run["seed2"] if not s.keeps("second seed after the check") and "seed2" in run else s.draw("second seed fresh", ("seed2", frm), s.fresh)
        g = z.gadget((s.ses, frm, s.name), seed, len(b))
        run.update(stage=6, chi=chi, y=y, K=K, Knu=z.inner(g, Kp[:, :z.n]))
        return dict(seed=seed, delta=(s.rec["Delta"] - z.turn(g, b)) % z.p)

    @step("frm", "seed", "delta")
    def tag(s, frm, seed, delta):
        z, run = s.net.z, s.P[frm]
        s.need(a_failure_ends=not s.ended, tags_once=run.get("stage") == 5)
        run["stage"] = 7
        g, M = z.gadget((s.ses, s.name, frm), seed, len(run["Mp"])), s.rec["M"][frm]
        tau = (z.inner(run["chi"], M[:-1]) + M[-1] + z.inner(g, run["Mp"][:, :z.n]) + z.mul(delta, run["nu"])) % z.p
        return dict(hash=digest(s.label(s.name, frm), tau)) if s.keeps("the hash and not the tag") or s.corrupt else dict(tau=tau)

    @step("frm", "hash", "y?", "who?")
    def last(s, frm, hash, y=None, who=None):
        z, run = s.net.z, s.V[frm]
        s.at(run, 6, "one try")
        run["stage"] = 0
        y = run["y"] if s.keeps("y from step 4") or y is None else y
        K = s.rec["K"][frm if s.keeps("keys of this partner") or who is None else who]
        tau = (z.inner(run["chi"], K[:-1]) + K[-1] + run["Knu"] + z.mul(s.rec["Delta"], y)) % z.p
        s.test("last hash", hash == digest(s.label(frm, s.name), tau))
        s.ok[frm] = z.join(run["K"][:, :z.values])
        return dict(passed=True)

    @step("frm", "place", "value", "tag")
    def opened(s, frm, place, value, tag):
        """A later test on one value of a share, in place of signing."""
        z = s.net.z
        s.need(a_failure_ends=not s.ended, all_partners=set(s.ok) == set(s.S))
        K = s.ok[frm] if frm in s.ok else z.join(s.net.keys(s.ses, frm, s.name, "session")[:, :z.values])
        s.test("later tags", bool(s.ok) and 0 <= place < z.values and ((K[:, place] + z.join(np.array(s.d)) * value - tag) % z.p == 0).all())
        return dict(passed=True)


def digest(name, tau): return flow(64, "tag", name, tau)


def run(j, h):
    """A run by the book. It gives the messages, or None at a refusal."""
    out = {}
    for f in (lambda: h.trees(frm=j.name), lambda: j.bind(to=h.name), lambda: h.weights(frm=j.name), lambda: j.show(frm=h.name, seed=out["seed"]),
              lambda: h.turn(frm=j.name, **{k: out[k] for k in ("y", "theta", "tags", "ptags")}), lambda: j.tag(frm=h.name, seed=out["seed"], delta=out["delta"]), lambda: h.last(frm=j.name, hash=out.get("hash"))):
        r = f()
        if r is None:
            return None
        out.update(r)
    return out
