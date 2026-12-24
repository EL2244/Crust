"""What a signer of Pingo computes, as parties that take messages and make the tests of Tables A and B (proofs/pingo-fixed.md).

Run: python3 shared_fixed_inputs.py   (about three minutes)

Five signers hold a dealt key on stock pieces, two are corrupt, and three are active. Masks, leaves, the relation, the folding and the locks have their true sizes.
The toss and steps 1 and 2 are ideal, a pool has one block, tags are tested once for each pool, and pads on cells, gates and pair masks are left out. One honest run takes the integer programs, and all others take floats.
A play with no signature hashes its challenge from the cells, and a rotation in floats is never void.
The tests that the design prints always run, apart from those that a row names. A false score counts if it lies outside the range of Lemma A and the lock of an honest keeper opens.
shared_fixed_lean.py counts many releases on values of another set, and shared_fixed_rest.py goes on from the direction of a rest to the key.
"""
import sys
from math import exp, lgamma, log2, pi

from sympy import isprime, sqrt_mod

from _fixed_inputs import *
from _inputs_kit import controls

bad, HIGH, BOUND, THREE = [], fx.HIGH, sp.BOUND, round(3 / STEP)
inv = lambda x: pow(int(x), -1, P)
assert all(b * (24.02 * (1 + 2**-10) + 0.0236) + STEP + 1e-5 < 3 for _, b, *_ in ROWS.values())  # three nats lie above each score that Lemma A allows


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def inner(s, k, kc=None, a=None):
    """The product of (kappa c, pad) and the turned direction, in nats for each unit of radius."""
    t = s.tries[k]
    kc, a = t["kc"] if kc is None else kc, t["a"] // s.stretch if a is None else a
    return np.append(kc.astype(float), max(s.B**2 - kc @ kc, 0)**0.5) @ twist(False, s.tr, k, s.i)[1] @ a.astype(float) / NORM / UNIT


def forced(s, x, radius): return round((-x * radius - (s.B / UNIT)**2 / 2) / STEP)


def lawful(s, k, n):
    b, end = s.B / UNIT, -inner(s, k) * HIGH[s.tries[k]["l"]] / 4096
    return min(0, end) - STEP - 0.0236 * b - 1e-5 <= n * STEP + b * b / 2 <= max(0, end) + STEP + 0.0236 * b + 1e-5


def witness(s, k, n, pub, a=None, kappa=None, l=None, rad=None, gap=None, rank=None):
    """Entries for a claimed score. A range that is false gets squares of zero."""
    t, x = s.tries[k], np.zeros(311, object)
    a, kc, l = t["a"] if a is None else a, sp.ring(s.key["kappa"] if kappa is None else kappa, pub["c"]), t["l"] if l is None else l
    rad, room, r = t["rho"] + 2**99 >> 100 if rad is None else rad, s.B**2 - kc @ kc, (t["u"] + pub["shift"]) % M if rank is None else rank
    pad, sq = isqrt(room), lambda v, b: fx.three(4 * v + 1, b) if 0 <= v < 2**(b - 2) else [0, 0, 0]
    f = np.append(kc, pad) @ (pub["O"] @ a)
    gap = 2**63 * n + s.half + rad * f if gap is None else gap
    big, left = fx.four(4 * r * (BOUND[l] - r) + 1), fx.rest(max(pub["tol"]**2 - gap**2, 0))
    for name, v in dict(direction=a, rank=t["u"], wrap=(t["u"] + pub["shift"] - r) * inv(M) % P, shell=[int(j == l) for j in range(1, 16)], radius=rad, pad=pad, product=f, gap=gap,
                        parity=s.sums(0, s.i, k) // 2, carry=(pub["o"] + s.rho(k) - n) // 2**13, norm_squares=sq(8200**2 - a @ a, 20), rank_root=big[0], rank_squares=big[1:],
                        radius_squares=sq(rad * (HIGH[l] - rad), 34), pad_squares=sq(room - pad**2, 24) + sq(2 * pad - room + pad**2, 24),
                        gap_root=left[0], gap_second=left[1], gap_rest=left[2]).items():
        x[PLACE[name]] = v
    return x


def lie(claim, make, K=10, pools=8, long=None, **more):
    """Cheater 1 claims a false score. make gives its proof."""
    def play(net):
        lead = Lead(net, **more)
        false = lambda s, k: (lambda n: None if n is None or lawful(s, k, n) else n)(claim(s, k))
        forge = lambda lead, s, k, n, listed: make(lead, s, k, n, s.public(k, 1, s.tries[k]["pick"][2], listed[0]), s.tries[k]["pick"][2])
        for _ in range(pools):
            out = lead.start(K, long) and lead.sign(b"m", false, forge)
            if out or net.refused:
                return bool(out) and out["opened"]
    return play


def three(s, k): return THREE
def nats(x): return lambda s, k: round(x / STEP)
def put(x, **v): return [x.__setitem__(PLACE[name], y) for name, y in v.items()] and x
def one(x, name): return int(x[PLACE[name]][0])
def sends(change=lambda s, k, n, pub, x: x, bend=None, **w): return lambda lead, s, k, n, pub, ct: s.proof(k, change(s, k, n, pub, witness(s, k, n, pub, **w)), s.key["kappa"], pub, ct, bend and bend(s))


def signs(x, tries):
    """The same entries, with other signs on the roots."""
    at = [p for name in ("norm_squares", "rank_root", "rank_squares", "radius_squares", "pad_squares", "gap_root") for p in range(311)[PLACE[name]] if x[p]]
    for m in range(tries):
        y = x.copy()
        y[at] *= np.array([1 - 2 * (m >> e & 1) for e in range(len(at))], object)
        yield y


def zero_weight(lead, s, k, n, pub, ct):
    """Only (R8) is false. The signs change until its weight is zero."""
    x, mask = witness(s, k, n, pub, gap=0), s.masks(0, 1, k)
    hit = lambda y: weights(s.net, first(s.net, (s.pid, 1, s.ct, k), ct, pub["o"], y - sp.CENTRE + mask))[6] == 0
    return s.proof(k, next((y for y in signs(x, 2000) if hit(y)), x), s.key["kappa"], pub, ct)


def cancel(s, k, n, pub, x):
    """The error of (R8) moves into the rest z of (R9)."""
    return put(x, gap_rest=one(x, "gap_rest") - (2**63 * n + s.half + one(x, "radius") * one(x, "product")))


def at_coin(tries):
    """The two values of the first level meet the true polynomial at a coin that the cheater aims at."""
    def bend(s):
        def move(pair, error, h):
            for alpha in range(1, tries + 1):
                t = 7 if tries > 1 else s.net.coins("bits of a coin", 1, level(s.net, 0, h, pair))[0]
                beta = (error - (1 - t) * alpha) * inv(1 - 2 * t) % P
                out = [(pair[0] - t * beta) % P, (pair[1] + (2 - t) * (2 * alpha + beta)) % P]
                if s.net.coins("bits of a coin", 1, level(s.net, 0, h, out))[0] == t:
                    break
            return out
        return move
    return sends(bend=bend)


def at_gamma(guesses):
    """The last value is solved for a gamma that the cheater aims at."""
    def make(lead, s, k, n, pub, ct):
        for y in signs(witness(s, k, n, pub), 12 if guesses else 1):
            p = s.proof(k, y, s.key["kappa"], pub, ct)
            X, Y, Z, h = s.ends
            for g in range(guesses) if guesses else [last(s.net, h, X)]:
                x = (Z - g * X) * inv(Y - g) % P
                if last(s.net, h, x) == g:
                    return p | dict(x=x)
        return p | dict(x=x)
    return make


def zero_slot(lead, s, k, n, pub, ct):
    """The last value changes until the weight of this proof in the view is zero."""
    p, (_, _, listed, proofs) = s.proof(k, witness(s, k, n, pub), s.key["kappa"], pub, ct), lead.call
    return next((q for x in range(2000) for q in [p | dict(x=x)] if lead.view(s.ct, k, ct, listed, [q] + proofs[1:])[1][0] == 0), p)


def search(n, g=random.Random(3)):
    """Three squares for a long n = 1 mod 4, by a search for a prime."""
    while True:
        y = 2 * g.randrange(isqrt(n) // 2)
        if isprime(n - y * y):
            a, b = n - y * y, sqrt_mod(n - y * y - 1, n - y * y)
            while b * b > n - y * y:
                a, b = b, a % b
            return [y, b, isqrt(n - y * y - b * b)]


def beside(n, g=random.Random(4)):
    """Three squares for n = 1 or 2 mod 4, by the same search."""
    while True:
        y = g.randrange(isqrt(n))
        if (n - y * y) % 4 == 1 and isprime(n - y * y):
            a, b = n - y * y, sqrt_mod(n - y * y - 1, n - y * y)
            while b * b > n - y * y:
                a, b = b, a % b
            return [y, b, isqrt(n - y * y - b * b)]


def squares(v): return fx.three(4 * v + 1, 24) if v < 2**22 else search(4 * v + 1)


def carried(lead, s, k, n, pub, ct):
    """True entries, and a carry that takes the shift back as a multiple of 2^-13 modulo P."""
    true = s.tries[k]["n"]
    x = witness(s, k, true, pub)
    return s.proof(k, put(x, carry=(pub["o"] + s.rho(k) - true) * inv(2**13) % P), s.key["kappa"], pub, ct)


def halved(lead, s, k, n, pub, ct):
    """A half that moves by 1/2 modulo P turns bit 10 of the mask over."""
    x, bit = witness(s, k, s.tries[k]["n"], pub), int(s.sums(0, 1, k)[10]) % 2
    x[PLACE["parity"].start + 10] = (x[PLACE["parity"].start + 10] + (2 * bit - 1) * inv(2)) % P
    return s.proof(k, put(x, carry=(pub["o"] + (s.rho(k) ^ 1024) - s.tries[k]["n"]) // 2**13), s.key["kappa"], pub, ct)


def wrapped(j):
    """The carry moves the gap by j 2^76, and the squares of (R9) wrap modulo P."""
    def change(s, k, n, pub, x):
        step_ = j or (isqrt(P) - one(x, "gap")) >> 76
        gap = one(x, "gap") + (step_ << 76)
        left = P + s.theta**2 - gap * gap
        y1 = isqrt(left // 2) if j else isqrt(left)
        y2 = isqrt(left - y1 * y1)
        y2 += left - y1 * y1 - y2 * y2 > y2
        return put(x, carry=one(x, "carry") - step_, gap=gap, gap_root=y1, gap_second=y2, gap_rest=left - y1 * y1 - y2 * y2)
    return sends(change)


def told(field_, value, **w):
    """The proof carries a copy of a public value."""
    def make(lead, s, k, n, pub, ct):
        pub = pub | {field_: value(s, k, pub)}
        return s.proof(k, witness(s, k, n, pub, **w), s.key["kappa"], pub, ct) | {field_: pub[field_]}
    return make


def no_copy(make):
    """The same proof with its copy left out, so the signers check it on their own value."""
    return lambda *a: {x: y for x, y in make(*a).items() if x not in TOLD}


def latent(s, k): return twist(False, s.tr, k, 1)[1] @ s.tries[k]["a"].astype(float)
def radius(s, k): return s.tries[k]["rho"] / 2**112


def best_c(s, k, pub=None):
    pull = ifft(fft(whole(s.key["kappa"]).astype(float)) * fft(latent(s, k)[:256]))
    c, at = np.zeros(256, np.int64), np.argsort(-abs(pull))[:49]
    c[at] = -np.sign(pull[at])
    return c


def best_kappa(s, k):
    c = fft(s.tries[k]["pick"][3])
    at = -(c.conj() * fft(latent(s, k)[:256])).real / np.maximum(abs(c)**2, 10)
    return obj(np.rint(ifft(at * 0.99 * s.B / np.sqrt((at**2 * abs(c)**2).mean()))[:128]))


def late_kappa(lead, s, k, n, pub, ct):
    kappa = best_kappa(s, k)
    return s.proof(k, witness(s, k, n, pub, kappa=kappa), kappa, pub, ct) | dict(kappa=list(kappa + s.value(0, "kappa", s.pid, 1)))


def late_a(s, k):
    kc = s.tries[k]["kc"]
    v = -twist(False, s.tr, k, 1)[1].T @ np.append(kc.astype(float), (s.B**2 - kc @ kc)**0.5)
    return obj(np.rint(NORM * v / np.linalg.norm(v)))


def mirrored(s, k, pub):
    """Another rotation, which turns the direction in the leaf against (kappa c, pad)."""
    a, b = s.tries[k]["a"].astype(float), late_a(s, k).astype(float)
    v = a / np.linalg.norm(a) - b / np.linalg.norm(b)
    return np.array(np.rint(twist(False, s.tr, k, 1)[1] @ (EYE - 2 * np.outer(v, v) / (v @ v)) * 2**24).astype(np.int64).tolist(), object)


def fits(s, kc): return kc @ kc <= s.B**2
def top(s, k): return forced(s, inner(s, k), 24) if inner(s, k) < -0.002 and s.tries[k]["l"] < 8 else None
def aimed(s, k): return forced(s, inner(s, k, a=late_a(s, k)), radius(s, k))
def by_c(s, k): return (lambda kc: forced(s, inner(s, k, kc), radius(s, k)) if fits(s, kc) else None)(sp.ring(s.key["kappa"], best_c(s, k)))
def by_kappa(s, k): return (lambda kc: forced(s, inner(s, k, kc), radius(s, k)) if fits(s, kc) else None)(sp.ring(best_kappa(s, k), s.tries[k]["pick"][3]))


def released(lead, K=8, pools=30, **more): return next((x for _ in range(pools) for x in [lead.start(K) and lead.sign(b"m", **more)] if x or lead.net.refused), None)


def honest(exact):
    def run(net):
        lead = Lead(net, exact=exact, quick=False, corrupt=())
        out = next(x for _ in range(40) for x in [lead.start(4) and lead.sign(b"m")] if x and x.get("signature"))
        return out["opened"] and ml.stock_verify(PS, lead.pk, b"", b"m", out["signature"]) and not ml.stock_verify(PS, lead.pk, b"", b"n", out["signature"]) and not net.refused
    return run


def forged(net, by_mu=False):
    """The coordinator hands the signers the challenges, or the value mu, of a message that nobody approved."""
    lead = Lead(net, quick=False, corrupt=() if by_mu else (1, 2))
    for _ in range(30):
        out = lead.start(6) and lead.sign(b"m", other=b"n", by_mu=by_mu)
        if out and out.get("signature") or net.refused:
            return bool(out and out.get("signature")) and ml.stock_verify(PS, lead.pk, b"", b"n", out["signature"]) and b"n" not in net.approved


def folded(net):
    """A release, the honest proof in it, the parts of its field masks that the cheaters hold, its first digest and its public values."""
    lead = Lead(net)
    out = released(lead)
    h, k, p = lead.who[3], out["k"], out["proofs"][2]
    known = sum(drawn("fold", x, ((lead.ct, k), 3)) for U, x in lead.every.items() if 3 not in U and U != (1, 2)) % P
    known[:18] *= net.formed("field masks")
    known[18] *= net.formed("last mask")
    return lead, h, k, p, known, first(net, (lead.pid, 3, lead.ct, k), out["ctilde"], out["scores"][2], p["v"]), lead.who[1].public(k, 3, out["ctilde"], out["scores"][2])


def guessed(net):
    """The cheaters test a guess of all entries of the honest prover on the last value. A true guess must fit, and one with another kappa must not."""
    lead, h, k, p, known, h0, pub = folded(net)
    fit = lambda kappa: fold(net, *sp.vectors(h.x, kappa, h.sums(0, 3, k), known[18], pub, weights(net, h0)), h0, known, p["sent"])[0] == p["x"]
    return fit(h.key["kappa"]) and not fit(h.key["kappa"] + 1)


def read_first(net):
    """The first value is 4 w1 A + w7 F, with A under 2^27 and F under 2^61. A reduction in two dimensions gives both, and F gives the score."""
    lead, h, k, p, known, h0, _ = folded(net)
    w, dot = weights(net, h0), lambda x, y: x[0] * y[0] + x[1] * y[1]
    u, b1, b2 = (p["sent"][0] + known[0]) * inv(w[5]) % P, (2**34, -(4 * w[0] * inv(w[5]) % P)), (0, P)
    while True:
        b1, b2 = sorted((b1, b2), key=lambda x: dot(x, x))
        q = (2 * dot(b1, b2) + dot(b1, b1)) // (2 * dot(b1, b1))
        if q == 0:
            break
        b2 = b2[0] - q * b1[0], b2[1] - q * b1[1]
    det = b1[0] * b2[1] - b1[1] * b2[0]
    c1, c2 = (-2 * u * b2[0] + det) // (2 * det), (2 * u * b1[0] + det) // (2 * det)
    return abs(-(lead.half + (16 << 12) * (u - c1 * b1[1] - c2 * b2[1])) / 2**63 - h.tries[k]["n"]) <= 5


def read_twenty(net): return sum(read_first(net) for _ in range(20)) >= 16  # a fixed guess falls within 5 units in about 2 releases of 20


def seen(lead, out):
    """The nonce of signer 3 plus c times its rest, as a release shows it beside both cheaters: the first part, and the second up to a cell."""
    known = {U: p for i in lead.bad for U, p in lead.stores[i]["pieces"].items()}
    six = sum(6 // len({1, 2, 3} - set(U)) * p for U, p in known.items() if 3 not in U).ravel()
    a = ml.centred(out["z"][3] - ml.times(out["c"], six[:1280] * pow(6, -1, Q) % Q))
    b = ml.centred(8184 * lead.cells[3][out["k"]] + 4092 - ml.mat_vec(lead.A, a % Q, ml.ZETAS) + ml.times(out["c"], (lead.record["t"] - lead.image(sum(known.values()).ravel())) % Q))
    return np.append(a, b) + ifft(fft(out["c"]) * fft(six.reshape(11, 256) / 6)).ravel()


def aligned(fault, want=True, count=1):
    """One release, or the difference of two, set against the direction of the first part of the rest at each root. Chance gives 1/5."""
    def play(net):
        lead, z = Lead(net, fault=fault), 0
        for _ in range(count):
            out = released(lead)
            if not out or not out["opened"]:
                return False
            z = seen(lead, out)[:1280] - z
        z, x = fft(z.reshape(5, 256)), fft(lead.stores[3]["kept"]["rest", (1, 2, 3)][0][:5])
        return (np.mean(abs((z * x.conj()).sum(axis=0))**2 / (abs(z)**2).sum(axis=0) / (abs(x)**2).sum(axis=0)) > 0.7) == want
    return play


A_, B_, same = (1, 2, 3), (3, 4, 5), lambda kept: kept
other_set = lambda kept: kept | {(x, A_): kept[x, B_] for x in ("rest", "kappa", "inv", "phi")}
other_kind = lambda kept: kept | {("inv", A_): kept["phi", A_], ("phi", A_): kept["inv", A_]}
torn = lambda kept: kept | {("inv", A_): (40 * kept["inv", A_][0], kept["inv", A_][1])}


def stalls(net):
    """Sample fails in one call of four, a rate that only the toy has. Gives True if the loop of an honest signer does not end."""
    lead, net.fail = Lead(net, ideal=True, flat=True), 0.25
    return not all(lead.start(4) for _ in range(40)) and net.refused[-1][2] == "endless loop"


def last_value(net):
    """Sample never fails, and line 5 meets a coefficient q - 1 at its true rate, over 15,000 nonces."""
    lead = Lead(net, ideal=True, flat=True)
    return not all(lead.start(30) for _ in range(500)) and net.refused[-1][2] == "endless loop"


def on_other_set(net):
    lead = Lead(net, fault=other_set)
    out = released(lead)
    return bool(out) and out["opened"] and (lead.who[3].key["rest"] != lead.who[3].derive(A_)["rest"]).any()


def no_room(net):
    """A refusal at Score that reads kappa, over 3,000 challenges."""
    lead = Lead(net, ideal=True, flat=True)
    return any(lead.start(30) and lead.sign(b"m") is None and net.refused for _ in range(100))


def twice(lead, s, k, n, pub, ct):
    """A second string for the last value."""
    p = s.proof(k, witness(s, k, n, pub), s.key["kappa"], pub, ct)
    return p | dict(x=p["x"] + P)


def wide(below):
    """True entries beside a score that the window reads modulo 2^13 and the relation modulo P."""
    def make(lead, s, k, n, pub, ct):
        true, listed = s.tries[k]["n"], lead.call[2]
        o = (true - s.rho(k)) % 2**13
        carry = (o + s.rho(k) - true) // 2**13 - below
        listed[0] = o = o - 2**13 + P if below else next(o + j * P for j in range(2**13) if (o + j * P) % 2**13 == listed[0])
        pub = pub | dict(o=o)
        return s.proof(k, put(witness(s, k, true, pub), carry=carry), s.key["kappa"], pub, ct)
    return lie(lambda s, k: s.tries[k]["n"] + (-19 if below else THREE), make, pools=12)


def over(first_):
    """The squares of (R9) sum to P more, with the long root in the first or the second place."""
    def change(s, k, n, pub, x):
        a, b, c = fx.rest(P + s.theta**2 - one(x, "gap")**2)
        return put(x, gap_root=a if first_ else b, gap_second=b if first_ else a, gap_rest=c)
    return sends(change)


def top_by_roots(first_):
    """The top shell on the true rank, with roots of (R3) modulo P."""
    def make(lead, s, k, n, pub, ct):
        both = s.tries[k]["u"] + pub["shift"]
        x, v = put(witness(s, k, n, pub, l=15, rad=24 << 12, rank=0), wrap=both >> 32), 4 * (both % M) * (BOUND[15] - both % M) + 1
        y = next(y for y in range(isqrt(v + P), 0, -1) if (v + P - y * y) % 4 in (1, 2)) if first_ else 0
        return s.proof(k, put(x, rank_root=y, rank_squares=beside(v + P - y * y) if first_ else search(v + 4 * P)), s.key["kappa"], pub, ct)
    return make


def other_pad(times):
    """A pad of this many times its size, with the roots of the false range modulo P."""
    def claim(s, k):
        kc, O = s.tries[k]["kc"], latent(s, k)
        x = (kc.astype(float) @ O[:256] + times * isqrt(s.B**2 - kc @ kc) * O[256]) / NORM / UNIT
        return forced(s, x, radius(s, k)) if times < 0 or x < -0.02 else None

    def change(s, k, n, pub, x):
        kc = s.tries[k]["kc"]
        room = s.B**2 - kc @ kc
        pad = times * isqrt(room)
        f = np.append(kc, pad) @ (pub["O"] @ s.tries[k]["a"])
        gap = 2**63 * n + s.half + one(x, "radius") * f
        a, b, c = fx.rest(s.theta**2 - gap * gap)
        return put(x, pad=pad, product=f, gap=gap, gap_root=a, gap_second=b, gap_rest=c, pad_squares=squares((room - pad * pad) % P) + squares((2 * pad - room + pad * pad) % P))
    return lie(claim, sends(change), 20)


def planted(a, kappa, event, norm, room, product):
    """Cheater 1 commits to a and kappa before the toss. Its rotation is then drawn given an event on the first column."""
    def play(net):
        lead, g = Lead(net, flat=True, aim=a), np.random.default_rng(5)

        def forge(lead, s, k, n, listed):
            t, x, O = s.tries[k], np.zeros(311, object), None
            while O is None or not event(np.rint(O * 2**24).astype(np.int64), t["pick"][3], None):
                m = g.standard_normal((257, 257))
                m[:, 0] = event(None, t["pick"][3], m[:, 0])
                q, r = np.linalg.qr(m)
                O = q * np.sign(np.diag(r))
            PLANT[s.tr, k, 1] = O
            matrix.cache_clear()
            pub, l = s.public(k, 1, t["pick"][2], listed[0]), t["l"]
            pad, r = isqrt(room(s)), (t["u"] + pub["shift"]) % M
            f = product(pad, pub["O"])
            rad = (-(2**63 * n + s.half) + f // 2) // f
            gap = 2**63 * n + s.half + rad * f
            big, left = fx.four(4 * r * (BOUND[l] - r) + 1), fx.rest(s.theta**2 - gap**2)
            put(x, direction=a, rank=t["u"], wrap=t["u"] + pub["shift"] >> 32, shell=[int(j == l) for j in range(1, 16)], radius=rad, pad=pad, product=f, gap=gap,
                parity=s.sums(0, 1, k) // 2, carry=(pub["o"] + s.rho(k) - n) // 2**13, norm_squares=squares(norm), rank_root=big[0], rank_squares=big[1:],
                radius_squares=squares(rad * (HIGH[l] - rad)), pad_squares=squares(room(s) - pad**2) + squares(2 * pad - room(s) + pad**2), gap_root=left[0], gap_second=left[1], gap_rest=left[2])
            return s.proof(k, x, kappa, pub, t["pick"][2])
        for _ in range(12):
            out = lead.start(10, lambda s: list(kappa + s.value(0, "kappa", s.pid, 1))) and lead.sign(b"m", three, forge)
            if out or net.refused:
                return bool(out) and out["opened"]
    return play


def past_the_prime(net):
    """Cheater 1 commits to kappa = 0 and to a direction in words of 128 bits whose square is P + 8200^2 - 3. Two entries of the last row of its rotation are then set to cancel."""
    tail = search(2**128 + 8200**2 - 23)
    lead, g = Lead(net, flat=True, aim=lambda mask: obj([(1 - 2**127) * (1 if mask[0] > 0 else -1), -2**127 * (1 if mask[1] > 0 else -1)] + tail + [0] * 252)), np.random.default_rng(6)

    def forge(lead, s, k, n, listed):
        t, x, O = s.tries[k], np.zeros(311, object), np.ones((257, 2))
        turn = -1 if t["a"][0] * t["a"][1] > 0 else 1
        while np.rint(O[256, 1] * 2**24) != turn * np.rint(O[256, 0] * 2**24) or O.shape[1] == 2:
            m = g.standard_normal((257, 257))
            m[1, 0] = turn * m[0, 0]
            O = np.roll(np.linalg.qr(m)[0].T, -1, axis=0)
        PLANT[s.tr, k, 1] = O
        matrix.cache_clear()
        pub, l = s.public(k, 1, t["pick"][2], listed[0]), t["l"]
        f, r = s.B * (pub["O"][256] @ t["a"]), (t["u"] + pub["shift"]) % M
        rad, far = next((y, z) for y in range(1, HIGH[l]) for z in [2**62 - s.half - y * f >> 63] if (z - n) % 2**13 == 0)
        gap = 2**63 * far + s.half + rad * f
        big, left = fx.four(4 * r * (BOUND[l] - r) + 1), fx.rest(s.theta**2 - gap**2)
        put(x, direction=t["a"], rank=t["u"], wrap=t["u"] + pub["shift"] >> 32, shell=[int(j == l) for j in range(1, 16)], radius=rad, pad=s.B, product=f, gap=gap,
            parity=s.sums(0, 1, k) // 2, carry=(pub["o"] + s.rho(k) - far) // 2**13, norm_squares=squares(3), rank_root=big[0], rank_squares=big[1:],
            radius_squares=squares(rad * (HIGH[l] - rad)), pad_squares=squares(0) + squares(2 * s.B), gap_root=left[0], gap_second=left[1], gap_rest=left[2])
        return s.proof(k, x, obj([0] * 128), pub, t["pick"][2])
    for _ in range(12):
        out = lead.start(10, lambda s: list(s.value(0, "kappa", s.pid, 1))) and lead.sign(b"m", three, forge)
        if out or net.refused:
            return bool(out) and out["opened"]


def across(O, c, v):
    """The first column is orthogonal to c on 256 places, and its last entry is negative."""
    return v - (v[:256] @ c) * np.append(c, 0) / 49 if O is None else O[:256, 0] @ c == 0 and O[256, 0] < -2**16


def corner(O, c, v):
    """The last row begins with zero and a negative entry."""
    return np.append(v[:256], 0) if O is None else O[256, 0] == 0 and O[256, 1] < -2**16


def no_keeper(net):
    """The request names the two cheaters as the keepers. The honest response then leaves with no lock, beside three nats."""
    lead = Lead(net)
    forge = lambda lead, s, k, n, listed: sends()(lead, s, k, n, s.public(k, 1, s.tries[k]["pick"][2], listed[0]), s.tries[k]["pick"][2])
    for _ in range(8):
        out = lead.start(10, keepers=(1, 2)) and lead.sign(b"m", three, forge)
        if out or net.refused:
            return bool(out) and "z" in out and (out["z"][3] == lead.who[3].bare).all()


def moved(net):
    """The request adds 900 to d. Five pools of one attempt all release, where about one in six passes."""
    lead = Lead(net)
    return all(lead.start(1, more=900) and (lead.sign(b"m") or {}).get("opened") for _ in range(5))


IOTA = sqrt_mod(P - 1, P)
far_radius = lambda s, k: forced(s, inner(s, k), 200) if inner(s, k) < -0.002 else None
roots4 = lambda s, k, n, pub, x: put(x, radius_squares=search(4 * ((200 << 12) * (HIGH[s.tries[k]["l"]] - (200 << 12)) + P) + 1))
owed = lambda s, k, n, pub, x: put(x, gap_rest=s.theta**2 - one(x, "gap")**2)
roots_ = lambda s, k, n, pub, x: put(x, norm_squares=search(4 * (8200**2 - x[:257] @ x[:257] + P) + 1))
long_a = lambda s, k: forced(s, 30 * inner(s, k), radius(s, k)) if inner(s, k) < -0.002 else None
late = lambda lead, s, k, n, pub, ct: s.proof(k, witness(s, k, n, pub, a=late_a(s, k)), s.key["kappa"], pub, ct)
COPIES = (("c is formed", "c is formed; another challenge in the proof", by_c, told("c", best_c), 10),
          ("the shift is formed", "the shift is formed; the top shell", top, told("shift", lambda s, k, pub: -s.tries[k]["u"] % M, l=15, rad=24 << 12), 20),
          ("the matrix is formed", "the matrix is formed; another rotation in the proof", aimed, told("O", mirrored), 10),
          ("constants are formed", "constants are formed; a tolerance of 2^75", three, told("tol", lambda s, k, pub: 2**75), 10),
          ("kappa from step 4", "kappa from step 4; one that fits challenge and latent", by_kappa, late_kappa, 10))
TABLE = (("bits of weights", "weights of 255 bits; at 8 bits a score of three nats passes", [lie(three, zero_weight)]),
         ("a weight for each equation", "a weight for each equation; the same", [lie(three, sends(cancel, gap=0))]),
         ("bits of a coin", "coins of 255 bits; the same", [lie(three, at_coin(2000))]),
         ("a coin reads its values", "a coin reads the two values of its level; the same", [lie(three, at_coin(1))]),
         ("bits of gamma", "gamma of 255 bits; the same", [lie(three, at_gamma(SHORT))]),
         ("gamma reads x", "gamma reads x; the same", [lie(three, at_gamma(0))]),
         ("bits of weights in step 9", "weights of 255 bits in step 9; the same", [lie(three, zero_slot)]),
         ("range of a score", "the range of a score; three nats more on o + jP, and 19 units less on a value below P", [wide(False), wide(True)]),
         ("length of z", "the length of z; 3, 6 and -1 nats", [lie(nats(x), sends(owed), pools=20) for x in (3, 6, -1)]),
         ("length of y1", "the length of y1; three nats", [lie(three, over(True))]),
         ("length of y2", "the length of y2; the same", [lie(three, over(False))]),
         ("length of carry", "the length of the carry; a score three nats too high", [lie(lambda s, k: s.tries[k]["n"] + THREE, carried)]),
         ("length of halves", "the length of a half; a score 1,024 units too high", [lie(lambda s, k: s.tries[k]["n"] + 1024 if s.rho(k) >> 10 & 1 else None, halved)]),
         ("length of w", "the length of the wrap; the top shell", [lie(top, sends(l=15, rad=24 << 12, rank=0), 20)]),
         ("length of R3 first", "the length of the first root of (R3); the same", [lie(top, top_by_roots(True), 20)]),
         ("length of R3 others", "the length of its other roots; the same", [lie(top, top_by_roots(False), 20)]),
         ("length of R1", "the length of the roots of (R1); a direction thirty times too long", [lie(long_a, sends(roots_), stretch=30)]),
         ("length of R4", "the length of the roots of (R4); a radius of 200", [lie(far_radius, sends(roots4, rad=200 << 12), 20)]),
         ("length of R5", "the length of the roots of (R5); a pad forty times too long", [other_pad(40)]),
         ("length of R6", "the length of the roots of (R6); the other sign of the pad", [other_pad(-1)]),
         ("length of kappa", "the length of kappa; three nats at a planted rotation",
          [planted(obj([1] + [0] * 256), obj([(IOTA << 40) % P] + [0] * 127), across, 8200**2 - 1, lambda s: s.B**2 + (49 << 80), lambda pad, O: pad * O[256, 0])]),
         ("length of a", "the length of the direction; the same",
          [planted(obj([(IOTA << 24) % P, 2**24] + [0] * 255), obj([0] * 128), corner, 8200**2, lambda s: s.B**2, lambda pad, O: pad * O[256, 1] << 24)]),
         ("least length of a", "the least length of the direction, against 128 bits; the same", [past_the_prime]),
         ("length of eta", "the length of the gap; three nats among 13 signers", [lie(three, wrapped(0), 3, T=13, flat=True)]),
         ("exact lengths", "exact lengths; 3, 6 and -1 nats in words of 128 bits", [lie(nats(x), wrapped(2**50), pools=20) for x in (3, 6, -1)]),
         *((rule, text, [lie(claim, make, K)]) for rule, text, claim, make, K in COPIES),
         ("path", "the path; a direction picked after the toss", [lie(aimed, late)]),
         ("own pick", "the own pick; a forgery", [forged]),
         ("own mu", "the own mu in step 7; a forgery by the coordinator alone", [lambda net: forged(net, True)]),
         ("keepers are formed", "keepers are formed; the honest response leaves with no lock", [no_keeper]),
         ("d is formed", "d is formed; five attempts of five pass the window", [moved]),
         ("field masks", "field masks; the first value gives the honest score within 5 units, in 16 releases of 20 or more", [read_twenty]),
         ("last mask", "the last mask; a guess of the honest entries can be tested", [guessed]),
         ("new bytes for Sample", "new bytes for each call of Sample; a failed draw repeats for ever", [stalls]),
         ("new bytes for Sample, new bytes for the rounding", "new bytes for Sample and for the rounding; a coefficient q - 1 repeats for ever", [last_value]),
         ("new bytes for Sample, bytes for each block", "new bytes for Sample, with bytes kept over blocks; two releases show the direction of the rest", [aligned(same, count=2)]),
         ("tag", "the tag on kept values; after inv is multiplied by 40 one release shows the direction of the rest", [aligned(torn)]),
         ("kind in the tag", "the kind in the tag; with inv and phi exchanged the same", [aligned(other_kind)]),
         ("set in the tag", "the set in the tag; a release on values of another set", [on_other_set]))
IDLE = (("new bytes for the rounding", "new bytes for each rounding alone", [stalls]),
        ("new bytes for the rounding, bytes for each block", "new bytes for each rounding, with bytes kept over blocks", [aligned(same, count=2)]),
        ("new bytes for Sample", "new bytes for Sample, for two releases of two blocks", [aligned(same, count=2)]),
        ("admissible", "the test that c is admissible", [no_room]),
        ("one encoding", "one encoding of a field value", [lie(three, twice)]),
        *((rule, "the rule \"%s\", if the same proof carries no copy" % rule, [lie(claim, no_copy(make), K)]) for rule, _, claim, make, K in COPIES))
HONEST = (honest(True), honest(False), honest(False), aligned(same, False))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    print("the planted events have the chances 2^%.1f, 2^%.1f and 2^%.1f for each attempt" % tuple(log2(exp(lgamma(128.5) - lgamma(128)) / pi**0.5 / x / 2**25) for x in (7, 1, 0.5**0.5)))
    sys.exit(1 if bad else 0)
