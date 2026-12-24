"""The attempt of proofs/pingo.md at true sizes, as a layer for the parties on seeds. Floats stand for exact reals, and the coin is ideal."""
from math import ceil, expm1, isqrt, log2, sqrt

from scipy.stats import chi

import _shared_proof as SP
from _helped_parties import *
from _pingo import CUT, ENTRIES, NORM, ROUNDING, STEP, TAILS, WINDOW, margin
from _shared_fixed import four, rest, three

LATE = [n for n in ENTRIES if n not in ("direction", "rank", "parity")] + ["parity"]
ORDER = np.concatenate([np.arange(311)[SP.PLACE[n]] for n in ["direction", "rank"] + LATE])
SIZES = dict(early=[SP.SIZES[j] for j in ORDER[:258]], late=[SP.SIZES[j] for j in ORDER[258:]], kappa=[14] * 128)
CENTRE, UNIT, TURN = obj(SP.CENTRE), 2**14 / STEP, np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TURN.conj())), (lambda x: (np.fft.ifft(x) * TURN).real)
steer.FILTER[65] = 1001


def window(x): return ceil(x["level"] / STEP), ceil((x["level"] + WINDOW) / STEP)


class Seeded:
    bits, nk, early, late, levels, dirs, wide, grid, tail, fair, cells, width, q = 13, 128, 258, 53, 9, 257, 16, 29, 5, 0, 1024, 1280, Q

    def __init__(s, Tp, x, loose=False):
        s.loose = loose  # the control: the bound (R9) on the gap is dropped
        s.x, s.b, s.window, s.keys = x, x["B"] / 1e4, window(x), {}
        s.B, s.var = int(s.b * UNIT), np.repeat([x["dev"][0]**2 // Tp, x["dev"][1]**2 // Tp - ROUNDING], [5, 6])[:, None]
        s.fixed = dict(B=s.B, half=round(SP.SCALE * (s.B / UNIT)**2 / 2 / STEP), tol=int(SP.SCALE * (margin(s.b) - 0.001 * s.b) / STEP))

    def mask(s, y, use): return obj(W * ((v % 2**32).bit_count() - 17) + (v >> 32) % W + (v >> 138) % W + 1 for v, W in zip(y, (2**(m + 43) for m in SIZES[use])))

    def fits(s, v, n, sets, room):
        sizes = next(x for x in SIZES.values() if len(x) == n)
        return len(v) == n and all(type(y) is int and abs(y) < 2**(ceil(log2(2 * (9 * 2.0**(m + 43) * sqrt(8 + 1 / 6) * sqrt(sets) + 2.0**(m + 4)))) - 1) for y, m in zip(v, sizes))

    def shape(s, rest_):
        x = fft(rest_.reshape(11, 256))
        gamma = (abs(x)**2 / s.var).sum(axis=0)
        need = UNIT * np.sqrt(gamma / (1 - max(1200**2 / s.var[-1, 0], 32 * 1183**2 / s.var[0, 0])))
        k = np.rint(ifft(need)[:128]).astype(np.int64)
        spectrum = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
        k[0] += int(np.ceil((need - spectrum()).max())) + 1
        return dict(x=x, gamma=gamma, kappa=k.tolist(), hat=spectrum() / UNIT)

    def coin(s, rng):
        e = int(rng.geometric(1 - 2**(-1 / 256))) - 1
        return e if e < 256 * s.x["chain"] else 256 * round((sum(s.window) / 2 + 4096 - 128) / 256) + e % 256

    def draw(s, rng):
        g = rng.standard_normal(257)
        hat = g / np.linalg.norm(g)
        return dict(hat=hat, x=np.floor(NORM * hat + rng.random(257)).astype(np.int64).tolist() + [int(rng.integers(SP.M)) - SP.M // 2])

    @lru_cache(96)
    def twist(s, *name):
        g = rng_of("twist", *name)
        q, r = np.linalg.qr(g.standard_normal((257, 257)))
        return dict(O=q * np.sign(np.diag(r)), shift=int(g.integers(SP.M)), name=name)

    @lru_cache(12)
    def whole(s, name): return np.rint(s.twist(*name)["O"] * 2**24).astype(np.int64).astype(object)
    def image(s, pk, y): return (M.mat_vec(pk["A"], y[:1280] % Q, M.ZETAS) + y[1280:]) % Q

    def commit(s, pk, aux, st, rot, rng):
        r = (st["x"][257] + SP.M // 2 + rot["shift"]) % SP.M
        l = st["shell"] = max(l for l in range(16) if r <= SP.BOUND[l])
        st["radius"] = chi.isf(CUT + (1 - CUT) * rng.uniform(TAILS[l + 1] if l < 15 else 0, TAILS[l]), 257)
        g, n0 = st["radius"] * rot["O"] @ st["hat"], rng.standard_normal((11, 256)) * np.sqrt(s.var)
        pull = fft(g[:256]) / aux["hat"] - (1 - np.sqrt(1 - aux["gamma"] / aux["hat"]**2)) / aux["gamma"] * (aux["x"].conj() * fft(n0) / s.var).sum(axis=0)
        st["g"], st["y"] = g, np.rint(n0 + ifft(aux["x"] * pull)).astype(np.int64).ravel()
        w = s.image(pk, st["y"])
        return obj((((w + (w >> 10)) >> 13) % 1024).tolist())

    def mu(s, pk, ctx, msg): return M.message_hash(pk["pk"], ctx, msg)

    @lru_cache(96)
    def steered(s, pk, mu, cells, count): return steer.steer(s.keys[pk], mu, ((2 * np.frombuffer(cells, np.int64) + count) * Q >> 11) % Q)

    def pick(s, pk, mu, cells, count):
        if pk["pk"] not in s.keys:
            s.keys[pk["pk"]] = steer.Key(PS, pk["A"], pk["t0"], pk["hidden"], flips=6)
        offset, w1, ct, _ = s.steered(pk["pk"], mu, np.array(ints(cells), np.int64).tobytes(), count)
        return ct, (offset, w1)

    def bound(s, aux, ct):
        kc = SP.ring(obj(aux["kappa"]), M.sample_in_ball(PS, ct))
        return kc, s.B**2 - kc @ kc

    def score(s, aux, st, rot, ct, rng):
        kc, room = s.bound(aux, ct)
        y = (-(kc.astype(float) @ st["g"][:256] + room**0.5 * st["g"][256]) / UNIT - (s.B / UNIT)**2 / 2) / STEP + (rng.random() + rng.random() - 1) / 2**10
        return int(y // 1) + int(rng.random() < expm1(STEP * (y % 1)) / expm1(STEP))

    def entries(s, m, aux, st, rot, ct, n, carry, rng):
        """The later entries but the halves, less their centres. A range that is false gets squares of zero."""
        sq = lambda v, bits: list(three(4 * v + 1, bits)) if 0 <= v < 2**(bits - 2) else [0, 0, 0]
        (kc, room), a, u, l = s.bound(aux, ct), obj(st["x"][:257]), st["x"][257] + SP.M // 2 + rot["shift"], st["shell"]
        rad, pad, r = round(4096 * st["radius"]), isqrt(room), u % SP.M
        f = np.append(kc, pad) @ (s.whole(rot["name"]) @ a)
        gap = SP.SCALE * n + s.fixed["half"] + rad * f
        big_, left = four(4 * r * (SP.BOUND[l] - r) + 1), rest(max(s.fixed["tol"]**2 - gap**2, 0))
        x = dict(wrap=[u // SP.M], shell=[int(j == l) for j in range(1, 16)], radius=[rad], pad=[pad], product=[f], gap=[gap], carry=[carry], norm_squares=sq((NORM + 8)**2 - a @ a, 20),
                 rank_root=big_[:1], rank_squares=big_[1:], radius_squares=sq(rad * (SP.HIGH[l] - rad), 34), pad_squares=sq(room - pad**2, 24) + sq(2 * pad - room + pad**2, 24),
                 gap_root=left[:1], gap_second=left[1:2], gap_rest=left[2:])
        return ints(obj([v for name in LATE[:-1] for v in x[name]]) - CENTRE[ORDER[258:298]])

    def vectors(s, F, x, kappa, bits, pub, h, free=(0, 0)):
        """The claim in 29 rows of 16 places: the direction in the first 17, and the other 179 places after it."""
        y, w, flips = obj([0] * 311), ints(F.coins(37, "weights", h)), obj(pub.get("chi") or [0] * 13)
        y[ORDER], w[7] = x, w[7] * (not s.loose)
        y = y + CENTRE
        c = dict(c=M.sample_in_ball(PS, pub["ct"]), shift=pub["rot"]["shift"], O=s.whole(pub["rot"]["name"]), o=pub["o"], **s.fixed)
        X, Y, Z = SP.vectors(y, kappa, bits, 0, c, w)
        Z = (Z - w[6] * SP.SCALE * (flips * (1 - 2 * (bits - 2 * y[SP.PLACE["parity"]]))) @ obj(1 << l for l in range(13))) % P
        lay = lambda V: np.concatenate([V[:257], obj([0] * 15), V[257:436], obj([0] * 13)]).reshape(1, -1)
        return lay(X), lay(Y), obj([Z]).reshape(1, 1)

    def claim(s, F, x, kappa, bits, x0, pub, h):
        X, Y, Z = s.vectors(F, x, kappa, bits, pub, h)
        return *fill(F, X, Y, x0), Z

    def respond(s, st, ct, share): return obj((st["y"][:1280] + M.times(M.sample_in_ball(PS, ct), share[:1280])).tolist())

    def combine(s, pk, pick, z):
        c = M.sample_in_ball(PS, pick[0])
        return steer.combine(PS, pk["A"], pk["t1"], pick[1][1], pick[0], c, (pick[1][0] + np.array(ints(z)) - M.times(c, pk["shift"])) % Q)

    def verify(s, pk, ctx, msg, sig): return M.stock_verify(PS, pk["pk"], ctx, msg, sig)
