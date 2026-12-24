"""Parts for window_inputs_toy.py: two kinds of values, the ideal rounding, and the tests that the game makes on a run (proofs/capped-window.md)."""
import math

from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import BETA, D, G1, G2, OMEGA, Q, centre, challenge, expand_a, high_bits, mat, pk_encode, power2round, sample_in_ball, sig_encode
from _inputs_kit import *
from _ntt_layers import intt, ntt

AT = (np.arange(256)[None, :] - np.arange(256)[:, None])
ROOTS = np.exp(1j * np.pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)


def spectrum(ct, roots): return tuple(int(x) + 1 for x in abs(sample_in_ball(ct) @ ROOTS[:, :roots]) ** 2)
def represent(tr, Mp): return hashlib.shake_256(tr + Mp).digest(64)
def form(ctx, msg): return bytes([0, len(ctx) % 256]) + ctx + msg
def limit(rec): return (rec["N"] - rec["f"]) * rec["row"]["B"] - rec["row"]["P"]


class Real:
    """Vectors of ML-DSA-65. Shares, responses, pads and masks lie modulo 2^20 - 3."""

    p, places, real = 2 ** 20 - 3, (6, 256), True

    def __init__(s, net): s.net, s.A, s.C = net, {}, {}
    def rng(s, *a): return np.random.default_rng(list(flow(16, *a)))
    def gauss(s, r, width, rows): return np.rint(r.normal(0, width, (rows, 256))).astype(np.int64)
    def pad(s, key, *label): return s.rng(key, label).integers(0, s.p, (5, 256))
    def tr(s, rec): return hashlib.shake_256(s.pk(rec)).digest(64)
    def pk(s, rec): return pk_encode(rec["rho"], power2round(rec["t"])[0])

    def image(s, rho, y):
        if rho not in s.A:
            s.A[rho] = expand_a(rho)
        return intt(mat(s.A[rho], ntt(y)))

    def times(s, ct, v):
        if ct not in s.C:
            s.C = {ct: sample_in_ball(ct)[AT % 256] * np.where(AT < 0, -1, 1)}
        return v @ s.C[ct]

    def key(s, seed, row):
        r, rho, a = s.rng(seed, "key"), flow(32, seed, "rho"), row.get("a2")
        s1, s2 = s.gauss(r, 64, 5), r.integers(-4, 5, (6, 256))
        for j in range(6 if a else 0):
            x = np.arange(-int(8 * a), int(8 * a) + 1)
            w = np.exp(-x * x / (2 * a * a))
            while True:
                s2[j] = r.choice(x, 256, p=w / w.sum())
                if abs(s2[j]).max() <= 5 * a and np.cosh(row["lam"] * s2[j]).mean() <= row["chi"]:
                    break
        return rho, s1, s2, (s.image(rho, s1) + s2) % Q

    def piece(s, rec, key, *label):
        r = s.rng(key, label)
        y, y2 = s.gauss(r, rec["row"]["sigma"], 5), s.gauss(r, 600, 6)
        return y, y2, (s.image(rec["rho"], y) + y2) % Q

    def round(s, secret, label, W, U):
        X = (16 * (sum(W) % Q) + s.rng(secret, label).integers(0, 16, s.places) + U + 16 * G2) % (16 * Q)
        return X, None, None

    def low(s, a, ct, s2): return (a["X"] % Q - 16 * s.times(ct, s2)) % Q, None
    def lifted(s, a, ct, s2): return bool((((a["X"] - 16 * s.times(ct, s2)) % (16 * Q)) // Q != a["w1"]).any())

    def sign(s, rec, w1, ct, z):
        z, t1 = centre(z, s.p), power2round(rec["t"])[0]
        h = high_bits(s.image(rec["rho"], z) - s.times(ct, t1 << D)) != w1
        return sig_encode(ct, np.clip(z, 1 - G1, G1), h) if h.sum() <= OMEGA else bytes(3309)

    def verify(s, rec, sig, ctx, msg):
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(s.pk(rec)).verify(sig, msg, ctx)
            return True
        except Exception:
            return False


class Forms:
    """One value for each vector, as a linear form over a small field. Top bits and low part are drawn apart, on four places, and no lift is false."""

    p, places, real, a = PRIME, (4,), False, 5

    def __init__(s, net): s.net = net
    def pad(s, key, *label): return s.net.stream(key, 1, *label)
    def tr(s, rec): return flow(64, "tr", rec["rho"], rec["t"])
    def times(s, ct, v): return v * (int.from_bytes(ct[:8], "little") % (PRIME - 1) + 1)
    def lifted(s, a, ct, s2): return False
    def sign(s, rec, w1, ct, z): return z
    def verify(s, rec, sig, ctx, msg): return True

    def key(s, seed, row):
        k = s.net.secret(2)
        return flow(32, seed, "rho"), k[:1], k[1:], s.net.show(k[:1] * s.a + k[1:])

    def piece(s, rec, key, *label):
        y = s.net.stream(key, 2, *label)
        return y[:1], y[1:], y[:1] * s.a + y[1:]

    def round(s, secret, label, W, U):
        u = s.net.stream(secret, 1, label)
        return np.random.default_rng(list(flow(16, secret, label, W))).integers(0, 16 * Q, s.places), sum(W) * 16 + u, u

    def low(s, a, ct, s2): return a["X"] % Q, a["x"] - s.times(ct, s2) * 16


class Round:
    """The ideal rounding for one key. As on an engine, it leaves to an honest party that it calls once and on its own challenge."""

    def __init__(s, game, rec, s2, reach):
        s.game, s.net, s.alg, s.rec, s.s2, s.secret, s.b = game, game.net, game.alg, rec, s2, game.net.rng.bytes(32), {}
        s.reach = reach                            # kappa+ and kappa- of this engine
        s.cut, s.U, s.stop = (0, 0), 7, set()      # the adversary's rule, dither and aborts

    def enter(s, p, rid, M, S, roles, pieces):
        if p.corrupt and p.i in s.b.get(rid, {}).get("W", ()):
            return
        if rid not in s.b or p.i in s.b[rid]["W"]:
            s.b[rid] = dict(W={}, M={}, signers=set(), att={}, pieces={}, cut=s.cut, roles=roles)
        b = s.b[rid]
        b["W"][p.i], b["M"][p.i], b["pieces"][p.i] = [x[2] for x in pieces], M, pieces
        if p.i in S and not p.corrupt:
            b["signers"].add(p.i)
        s.game.batches[id(b)] = b

    def word(s, i, rid):
        b = s.b.get(rid)
        true = b and all(j in b["W"] for j in b["M"].get(i, ()) if j not in s.game.C) and b["cut"][0] <= s.reach[0] and b["cut"][1] <= s.reach[1]
        return "deliver" if true and (rid, "word") not in s.stop else "abort"

    def top(s, p, rid, k, Mp):
        b = s.b[rid]
        if k not in b["att"]:
            X, x, u = s.alg.round(s.secret, (rid, k), [W[k] for W in b["W"].values() if 0 <= k < len(W)], s.U)
            lift = (X % Q >= Q - b["cut"][1]).astype(np.int64) - (X % Q < b["cut"][0])
            b["att"][k] = dict(X=X, x=x, u=u, w1=(X // Q + lift) % 16, calls={}, open=set(), low={}, out={})
            if not set(b["roles"]) - s.game.C:
                s.net.show(x)
        a = b["att"][k]
        if not p.corrupt:
            a["calls"][p.i] = Mp
            if all(a["calls"].get(j) == Mp for j in b["signers"]) and Mp not in a["open"]:
                a["open"].add(Mp)
                s.game.settled(s.rec, rid, Mp)

    def w1(s, p, rid, k, Mp):
        a = s.b[rid]["att"][k]
        return a["w1"].copy() if Mp in a["open"] and (rid, k, "top") not in s.stop else None

    def low(s, p, rid, k, ct):
        a = s.b[rid]["att"][k]
        if ct not in a["low"] and not p.corrupt:
            a["low"][ct], shown = s.alg.low(a, ct, s.s2)
            s.net.show(shown)
        return a["low"][ct].copy() if ct in a["low"] and (rid, k, "low") not in s.stop else None

    def out(s, p, rid, k, ct):
        b = s.b[rid]
        a = b["att"][k]
        a["out"].setdefault(ct, set()).add(p.i)
        if not p.corrupt and a["out"][ct] >= b["signers"]:
            s.game.complete(s, b, k, ct)


class Game:
    """What the theorems count. It is no party, and no party reads it."""

    def __init__(s, net, real, C):
        s.net, s.alg, s.C, s.F, s.s1, s.batches = net, (Real if real else Forms)(net), set(C), {}, {}, {}
        s.sums, s.count, s.done, s.lifts, s.undealt, s.dealt, s.answered = {}, {}, [], 0, 0, {}, set()

    def settled(s, rec, rid, Mp):
        s.count[rec["rho"]] = s.count.get(rec["rho"], 0) + 1
        s.undealt += not s.dealt.get(rid, set()) >= set(range(1, rec["N"] + 1)) - s.C

    def complete(s, F, b, k, ct):
        rho, e = F.rec["rho"], spectrum(ct, F.rec["row"]["roots"])
        s.sums[rho] = [x + y for x, y in zip(s.sums.get(rho, [0] * len(e)), e)]
        s.lifts += s.alg.lifted(b["att"][k], ct, F.s2)
        s.done.append((rho, b, k, ct))
        s.answered.add(ct)

    def spent(s, rec): return max(s.sums.get(rec["rho"], [0])) > limit(rec)
    def overrun(s, rec): return s.count.get(rec["rho"], 0) > rec["row"]["Qa"]
    def key(s): return s.net.fixes() > len(s.s1)

    def more(s, extra):
        n = len(s.net.forms)
        s.net.show(extra)
        out = s.key()
        del s.net.forms[n:]
        return out

    def noise(s): return [x for rho, b, k, ct in s.done for x in [b["att"][k]["u"]] + [xs[k][1] for xs in b["pieces"].values()]]
    def small(s): return bool(s.done) and not s.key() and s.more(s.noise())      # the key lies under the small noise and the dither of complete attempts only

    def weights(s, extra, pairs):
        """For each pair (y, v), the integer u of size 1 to 8 for which view and extra fix u y + v, or 1 if there is none."""
        n = len(s.net.forms)
        s.net.show(extra)
        known, pivots = s.net.close(), {}
        hidden = {v for (k, _, _), v in s.net.var.items() if k not in known}
        live = hidden | set(s.net.keyvars)

        def rest(x, add=False):
            r, out = {k: v for k, v in x.c.items() if k in live}, {}
            while r:
                lead = max(r, key=lambda k: (k in hidden, k))
                if lead in pivots:
                    r = (Lin(r) - pivots[lead] * r[lead]).c
                elif add:
                    pivots[lead] = Lin(r) * pow(r[lead], -1, PRIME)
                    break
                else:
                    out[lead] = r.pop(lead)
            return Lin(out)
        [rest(x, True) for x in s.net.forms]
        del s.net.forms[n:]
        return [next((u for a in range(1, 9) for u in (a, -a) if y * u + v == 0), 1) for y, v in ((rest(y[0]), rest(v[0])) for y, v in pairs)]

    def thin(s, narrow=False):
        """Give away all pieces but those of one honest holder h, and u times the piece of h plus c s1 in each complete attempt. The key must stay hidden.
        u is the small integer weight that the view puts on this piece, and the weights of an attempt must have no common factor. So a sum with all honest pieces and a factor of size 1 on c s1 is not thin.
        With narrow, u is 1, and the small noise and the dither of complete attempts go too."""
        who = {j for b in s.batches.values() for j in b["M"][next(iter(b["M"]))]} | {j for F in s.F.values() for j in range(1, F.rec["N"] + 1)}
        common = [0] * len(s.done)
        for h in sorted(who - s.C):
            extra = [x[0] for b in s.batches.values() for j, xs in b["pieces"].items() if j != h for x in xs]
            mine = {n: (b["pieces"][h][k][0], s.alg.times(ct, s.s1[rho])) for n, (rho, b, k, ct) in enumerate(s.done) if k < len(b["pieces"].get(h, ()))}
            for (n, (y, v)), u in zip(mine.items(), [1] * len(mine) if narrow else s.weights(extra, mine.values())):
                extra, common[n] = extra + [y * u + v], math.gcd(common[n], u)
            if s.more(extra + (s.noise() if narrow else [])):
                return True
        return any(g > 1 for g in common)
