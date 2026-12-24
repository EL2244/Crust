"""The dealt check as a toy: masks dealt on keys of groups over a prime of 80 bits, rows for shortness, a link of bits, two locks.

Run: python3 dealt_check_toy.py   (about three minutes)

Part 1 bounds the equations over the integers. Part 2 signs for a stock verifier with all five parties active on stock pieces, and
with all 25 on narrow pieces, and checks some calls on dealt shares. Part 3 plays cheaters against all rules and against one rule
dropped. Keys and coins are dealt, the engine for coins is ideal on the points of its bits, floats stand for exact reals, a pool
has two blocks, and commitments, leaves, the toss and pair masks of responses are left out. A rotation is drawn only for a checked
call, with the direction that it turns into the latent, which keeps the joint distribution. With no toss, a verifier takes challenge,
rotation and shifts from the object that holds the proof. No play changes the first two, and two plays set shifts as a lucky toss would.
The bits in GF(32) are dealt under roots here. In proofs/pingo-wider-check.md the engine deals them, under its first echo (dealt_coin_inputs.py).
"""
from fractions import Fraction
from math import exp, expm1, floor, log2

from scipy.stats import chi

import _dealt_proof
from _dealt_proof import *
from _shared_first import CUT, HINTS, PS, ROUNDING, WINDOW, _fit, rime, z_rate

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, expand_a, mat_vec, message_hash = _mldsa.Q, _mldsa.ZETAS, _mldsa.expand_a, _mldsa.mat_vec, _mldsa.message_hash
pk_encode, power2round, stock_verify, times = _mldsa.pk_encode, _mldsa.power2round, _mldsa.stock_verify, _mldsa.times
rng, MU = np.random.default_rng(11), 26
_steer.FILTER[65] = 1001
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)

print("1. Twelve times an entry is an integer of at most 24 times the bound on rows; 144 times each equation, in bits, against", f"{log2(P // 2):.0f}")
for b in (0.045, 0.075, 0.12):
    big, (t, Y), (tk, Yk) = int(b * UNIT), box(b), box(b, True)
    x, k = 24 * (Y - t) + 12 * LIMB, 24 * (Yk - tk)
    sq, r, kk = 3 * x * x, x + 24 * LIMB, 256 * (49 * k)**2 + x * x
    inner = 144 * (big + 1) * (NORM + 9) * (ROT + 129)
    sizes = dict(norm=4 * 257 * x * x + sq + 576 * (NORM + 9)**2, rank=4 * r * (r + 12 * LIMB) + sq + 144, radius=4 * x * (x + 12 * HIGH[-1]) + sq + 144,
                 pad=4 * kk + sq + 576 * big**2 + 96 * x + 144, product=4 * inner + 48 * CUT_AT * (x + 12) + sq + 144,
                 score=576 * (SCALE * 2**15 + 2**40) + 4 * x * x + sq)
    print(f"   B {b}: row bound 2^{log2(t):.1f}, mask 2^{log2(Y):.1f}, z in {ceil(log2(2 * (Y - t) + 1))} bits, entry 2^{log2(x):.1f}, kappa 2^{log2(k):.1f};",
          ", ".join(f"{n} {log2(v):.1f}" for n, v in sizes.items()))
    assert max(sizes.values()) < P // 2
assert 4 * 257 * (24 * 23 * 8 * box(0.12)[0])**2 > P // 2  # a control: masks eight times wider would wrap
pad = lambda tau: 4 * (256 * (tau * k)**2 + x * x) + sq + 576 * big**2 + 96 * x + 144
print(f"   at the weight 60 of ML-DSA-87: pad {log2(pad(60)):.2f} (49: {log2(pad(49)):.2f}; control, 75: {log2(pad(75)):.2f}); with 2^36 for 2^35: product {log2(4 * inner + 96 * CUT_AT * (x + 12) + sq + 144):.1f}")
assert pad(49) < 2**78 < pad(60) < 2**78.5 and pad(75) > P // 2


def shifts(last):
    """The most shifts that one rank with denominator 12 lets pass, for 4 r (last - r) + 1 >= 0."""
    return max(sum(4 * r * (last - r) + 1 >= 0 for r in (Fraction(n, 12) + j for j in range(-2, last + 3))) for n in range(12))


assert all(shifts(last) == last + 1 for last in (1, 2, 3)) and shifts(0) == 2
assert all(sqrt(last * last + 1) < last + 1 for last in UPPER + LOWER)  # the roots lie under last + 1 apart
print(f"   a limit of t ranks lets t shifts pass for t >= 2, and two for t = 1; rows pass a long entry with chance 2^{-ROWS * log2(5):.0f}, a half with 2^{ROWS * log2(0.6):.0f}")


class Row:
    def __init__(self, T, first, second, b, level, chain, piece):
        self.T, self.second, self.b, self.chain, self.BI = T, second, b, chain, int(b * UNIT)
        self.passes = HINTS(second) * z_rate(PS, first) - _fit.MARGIN  # the format, as the rows of wider_check_costs.py take it
        self.model = exp(level) / -expm1(-WINDOW) / self.passes
        self.var = np.repeat([first**2 / T, second**2 / T - ROUNDING], [5, 6])[:, None]
        reserve, self.low, self.high = max(1200**2 / self.var[-1, 0], 32 * 1183**2 / self.var[0, 0]), ceil(level / STEP), ceil((level + WINDOW) / STEP)
        while True:
            self.part = {}
            for i in range(1, T + 1):
                s = piece(i)
                x = fft(s)
                gamma = (abs(x)**2 / self.var).sum(axis=0)
                need = UNIT * np.sqrt(gamma / (1 - reserve))
                k = np.rint(ifft(need)[:128]).astype(np.int64)
                spectrum = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
                k[0] += int(np.ceil((need - spectrum()).max())) + 1
                self.part[i] = dict(x=x, gamma=gamma, kappa=obj(k.tolist()), hat=spectrum() / UNIT, s=s)
            if all(49 * (p["hat"]**2).mean() + 44.76 * (p["hat"]**2).std() <= (self.BI / UNIT)**2 for p in self.part.values()):
                break

    def coin(self):
        e = rng.geometric(1 - 2**(-1 / 256)) - 1
        return e if e < 256 * self.chain else 256 * round(((self.low + self.high) / 2 + 4096 - 128) / 256) + e % 256


def latent():
    u, shift, x = rng.integers(LIMB, size=2), rng.integers(LIMB, size=2), rng.standard_normal(257)
    r = (u + shift) % LIMB
    shell = max(l for l in range(16) if r[0] <= UPPER[l] and r[1] <= LOWER[l])
    radius = chi.isf(CUT + (1 - CUT) * rng.uniform(TAILS[shell + 1] if shell < 15 else 0, TAILS[shell]), 257)
    return dict(u=obj(u.tolist()), shift=obj(shift.tolist()), shell=shell, radius=radius, g=radius * x / np.linalg.norm(x))


def turn(t):
    q, r = np.linalg.qr(rng.standard_normal((257, 257)))
    O = q * np.sign(np.diag(r))
    return dict(t, O=O, a=np.floor(NORM * O.T @ t["g"] / t["radius"] + rng.random(257)).astype(np.int64))


def nonce(row, p, g):
    n0 = rng.standard_normal((11, 256)) * np.sqrt(row.var)
    phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
    return np.rint(n0 + ifft(p["x"] * (fft(g[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / row.var).sum(axis=0)))).astype(np.int64).ravel()


def score(row, p, g, c):
    kc = ring(p["kappa"], c)
    theta = -(kc.astype(float) @ g[:256] + (row.BI**2 - kc @ kc)**0.5 * g[256]) / UNIT - (row.BI / UNIT)**2 / 2
    low = np.floor(theta / STEP)
    return int(low) + int(rng.random() < expm1(theta - STEP * low) / expm1(STEP))


number = lambda bits: sum(int(x) << l for l, x in enumerate(bits))


EARLY, LATE = 128 + MU + TESTS, 128 + MU + 5 * TESTS  # the entries of a pool before the toss, and before its row masks


def pool_tests(pid, i, v, v2, deals, rules):
    toss = H("toss", pid, i, v[:EARLY].tolist(), v2.tolist(), roots(deals, rules))
    return np.unpackbits(np.frombuffer(H(toss, size=TESTS * 4), dtype=np.uint8)).reshape(TESTS, 32)[:, :MU].astype(np.int64)


pool_first = lambda pid, i, v, v2, parity, deals, rules: H(pid, i, v[:EARLY].tolist(), v2.tolist(), parity.tolist(), v[EARLY:LATE].tolist(), roots(deals, rules))
pool_make = lambda pub: lambda x, x0, h, R, z, rules: pool_claim(x[128:LATE], x[:128], x[LATE:LATE + ROWS], x0, pub, h, R, z, rules)
call_first = lambda name, i, pub, v, deals, rules: H(name, i, pub["c"].tolist(), pub["o"], pub["flip"], v[:PLACE["rows"].start].tolist(), roots(deals, rules))


def make_pool(G, row, i, pid, rules=(), differ=None):
    """Signer i's part of a pool: kappa, block masks and masks of tests in both fields, one score mask, and the proof of the link."""
    bits, rho, kappa = rng.integers(2, size=MU + TESTS), rng.integers(2, size=13), row.part[i]["kappa"]
    mine = bits.copy()
    if differ is not None:
        mine[differ] ^= 1
    early, small = G.deal(i, (pid, "early"), 128 + len(bits), Prime), G.deal(i, (pid, "bits"), 13 + len(bits), Small)
    v0, v2 = (np.concatenate([kappa, obj(mine.tolist())]) - early["value"]) % P, np.concatenate([rho, bits]).astype(np.uint8) ^ small["value"]
    tests = pool_tests(pid, i, v0, v2, [early, small], rules)
    parity = (bits[MU:] + tests @ bits[:MU]) % 2
    half = (mine[MU:] + tests @ mine[:MU] - parity + 1) // 2
    halves, late = obj(int(h) >> u & 1 for h in half for u in range(4)), G.deal(i, (pid, "late"), 4 * TESTS + ROWS + 63, Prime)
    v1, pub = (halves - late["value"][:4 * TESTS]) % P, dict(tests=tests, parity=parity)
    first = pool_first(pid, i, np.concatenate([v0, v1]), v2, parity, [early, small, late], rules)
    y, vy, h, R, z, _ = short_rows(kappa, late["value"][4 * TESTS:], first, box(row.b, True), rng)
    values = np.concatenate([kappa, obj(mine.tolist()), halves, y])
    return finish(pool_make(pub), [early, late], values, np.concatenate([v0, v1, vy]), h, R, z, rules,
                  dict(pid=pid, small=small, v2=v2, pub=pub, rho=rho, mu=mine[:13], mu2=bits[:13], kappa=kappa))


def pool_point(G, row, i, j, pool, rules):
    """What party j keeps of signer i's part: points of kappa, of the bits, and of two check values that nobody opens."""
    v, v2, parity, deals = pool["v"], pool["v2"], pool["pub"]["parity"], [pool["deals"][0], pool["small"], pool["deals"][1]]
    if "formats" not in rules and not (below(v2, 13 + MU + TESTS, 32) and below(parity, TESTS, 2)):
        return None
    tests, first = pool_tests(pool["pid"], i, v, v2, deals[:2], rules), pool_first(pool["pid"], i, v, v2, parity, deals, rules)
    delta, small = check_point(j, pool, pool_make(dict(tests=tests, parity=parity)), first, LATE, 128, box(row.b, True), rules), point(pool["small"], j, rules)
    if delta is None or small is None:
        return None
    early, small = (v[:128 + MU] + point(deals[0], j, rules)[:128 + MU]) % P, small ^ v2
    sums = np.bitwise_xor.reduce(tests.astype(np.uint8) * small[13:13 + MU], axis=1) ^ small[13 + MU:] ^ parity.astype(np.uint8)
    return dict(kappa=early[:128], mu=early[128:141], rho=small[:13], mu2=small[13:26], delta=delta,
                delta2=combine([long_value((pool["last"], t)) for t in range(TESTS)], sums))


constants = lambda row, upper: dict(B=row.BI, half=round(SCALE * (row.BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * tolerance(row.b) / STEP), upper=upper)


def prove(G, row, i, name, pool, t, c, n, rules=(), upper=UPPER, rows=ROWS, fix=None, **cheat):
    """The proof of a called attempt. A relation that is false gets squares of zero."""
    flip = (pool["rho"] ^ pool["mu2"]) + cheat.get("flip", 0)
    held = sum(int(m + d - 2 * d * m) << l for l, (m, d) in enumerate(zip(pool["mu"], flip)))
    pub = dict(c=c, shift=t["shift"], O=obj(map(obj, np.rint(t["O"] * ROT).astype(np.int64).tolist())), o=(n + 2**12 - held) % 2**13, flip=flip.tolist(), **constants(row, upper))
    pub["O"] = np.stack(pub["O"])
    x, put = np.zeros(ENTRIES, dtype=object), lambda part, v: x.__setitem__(PLACE[part], v)
    sq = lambda value: three_squares(int(4 * value + 1), rng) if 4 * value + 1 >= 0 else [0, 0, 0]
    a, kc = obj(t["a"].tolist()), ring(pool["kappa"], c)
    shell, rad, room = cheat.get("shell", t["shell"]), cheat.get("radius", round(RAD * t["radius"])), row.BI**2 - kc @ kc
    pad, wrap = cheat.get("sign", 1) * isqrt(room), obj(floor(s / LIMB + Fraction(1, 2 * LIMB)) for s in t["u"] + t["shift"])
    r, inner = t["u"] + t["shift"] - LIMB * wrap, np.concatenate([kc, [pad]]) @ (pub["O"] @ a)
    f = cheat.get("product", inner // CUT_AT)
    e = SCALE * n + pub["half"] + rad * f
    residue = lambda s: s.numerator * pow(s.denominator, -1, P) % P
    put("direction", a), put("rank", [residue(Fraction(s)) for s in t["u"]]), put("radius", [rad]), put("pad", [pad]), put("product", [f]), put("wrap", wrap)
    put("shell", [int(l == shell) for l in range(1, 16)]), put("carry", [(pub["o"] + held - n - 2**12) // 2**13])
    put("squares", sum(map(sq, ((NORM + 8)**2 - a @ a, r[0] * (upper[shell] - r[0]), r[1] * (LOWER[shell] - r[1]), rad * (HIGH[shell] - rad), room - pad**2,
                                2 * pad - room + pad**2, inner - CUT_AT * f, CUT_AT * (f + 1) - inner, pub["tol"] - e, pub["tol"] + e)), []))
    if fix:
        fix(x, put, pub, e)
    deals = [G.deal(i, (name, "block"), ENTRIES + 63, Prime)]  # one deal for leaf, later entries and folding
    mask, at = np.concatenate([d["value"] for d in deals]), PLACE["rows"].start
    v = (x - mask[:ENTRIES]) % P
    first = call_first(name, i, pub, v, deals, rules)
    short = (x[:SHORT] - CENTRE) % P
    if max(abs(centred(short * 2 % P))) < 2**40:
        y, vy, h, R, z, tries = short_rows(short, mask[at:], first, box(row.b), rng, rows, None if max(abs(centred(short))) < 2**40 else 2)
    else:  # no mask makes these rows short
        y, tries = obj([0] * rows), 0
        while True:
            vy = (y - mask[at:at + rows]) % P
            h = H("first", first, vy.tolist())
            R = signs(h, rows, SHORT)
            z = centred((y + R.astype(object) @ short) % P)
            if not cheat.get("search") or max(map(abs, z)) <= 23 * box(row.b)[0]:
                break
            y, tries = y + 1, tries + 1
    x[at:at + rows], v[at:at + rows] = y, vy
    make = lambda x, x0, h, R, z, rules, kappa=pool["kappa"], mu=obj(pool["mu"].tolist()): claim(x, kappa, mu, x0, pub, h, R, z, rules)
    return finish(make, deals, x, v, h, R, z, rules, dict(pub=pub, tries=tries))


def call_point(row, name, i, j, proof, kept, rules, rows=ROWS, upper=UPPER):
    """Party j's point of the check value of signer i's proof, under its own constants."""
    pub = dict(proof["pub"], **constants(row, upper))
    if "formats" not in rules and not (below(pub["flip"], 13, 2) and below([pub["o"]], 1, 2**13)):
        return None
    make = lambda x, x0, h, R, z, rules: claim(x, kept["kappa"], kept["mu"], x0, pub, h, R, z, rules)
    return check_point(j, proof, make, call_first(name, i, pub, proof["v"], proof["deals"], rules), PLACE["rows"].start, SHORT, box(row.b), rules, rows)


def values(G, row, name, pools, proofs, rules=(), **sizes):
    """Each party's points of the two check values of a call, and the view."""
    kept = {j: {i: pool_point(G, row, i, j, pools[i], rules) for i in pools} for j in G.S}
    view, out = H("view", name, [(p["last"], p["x"].tolist(), pools[i]["last"], pools[i]["x"].tolist()) for i, p in proofs.items()]), {}
    for j in G.S:
        if None in kept[j].values():
            return None
        parts, second = [], 0
        for i, p in proofs.items():
            k = kept[j][i]
            parts += [call_point(row, name, i, j, p, k, rules, **sizes), k["delta"]]
            second ^= combine([long_value((view, i, l)) for l in range(13)], k["rho"] ^ k["mu2"] ^ np.array(p["pub"]["flip"], dtype=np.uint8))
            second ^= big_mul(long_value((view, i)), k["delta2"])
        if any(x is None for x in parts):
            return None
        out[j] = dot(ext(view, len(parts)), np.concatenate(parts, axis=1)), second
    return out, view, kept


def engine(G, kept, honest):
    """The sum of the score masks, as the points of f + 1 honest parties define it."""
    some = honest[:G.f + 1]
    L = Small.matrix([weights(Small, some, 0)])
    return sum(number(Small.apply(L, np.stack([kept[j][i]["rho"] for j in some]))[0]) for i in kept[some[0]])


def check(G, row, name, pools, proofs, keepers, rules=(), views={}, **sizes):
    """True if the keys of all keepers open, False if none opens, and None if some do. views names parties, or pairs of party and keeper."""
    found = values(G, row, name, pools, proofs, rules, **sizes)
    if found is None:
        return False
    delta, view, check.kept = found
    blinds = {i: blind(G, i, name) for i in keepers}
    shares = {i: [lock_share(G, j, i, views.get((j, i), views.get(j, view)), blinds[i], *delta[j], rules) for j in G.S] for i in keepers}
    if any(s is None for i in keepers for s in shares[i]):  # a signer that refuses a part of a blind sends nothing
        return False
    opens = [opened(shares[i]) == lock_key(G, i, view) for i in keepers]
    return True if all(opens) else None if any(opens) else False


def sign(row, groups, count, provers):
    """Signs count messages. The first calls are checked on dealt shares, one for each group, for the listed provers."""
    seed, secret, S = rng.bytes(32), sum(p["s"] for p in row.part.values()).ravel(), list(row.part)
    ahat = expand_a(PS, seed)
    t1, t0 = power2round((mat_vec(ahat, secret[:1280], ZETAS) + secret[1280:]) % Q)
    pk, key, groups = pk_encode(seed, t1), _steer.Key(PS, ahat, t0, row.second, flips=6), list(groups)
    got = dict(attempts=0, passed=0, checked=0, opened=0, signed=0, verified=0, forged=0)
    while got["signed"] < count:
        got["attempts"] += 1
        name, msg, t = ("block", row.T, got["attempts"]), rng.bytes(16), {i: latent() for i in S}
        y = {i: nonce(row, row.part[i], t[i]["g"]) for i in S}
        cells = sum((lambda w: (w + (w >> 10)) >> 13)((mat_vec(ahat, y[i][:1280], ZETAS) + y[i][1280:]) % Q) for i in S)
        offset, w1, ctilde, c = _steer.steer(key, message_hash(pk, b"", msg), ((2 * (cells % 1024) + row.T) * Q >> 11) % Q)
        n, E = {i: score(row, row.part[i], t[i]["g"], c) for i in S}, row.coin()
        if not row.low <= (E + sum(n.values())) % 2**13 < row.high:
            continue
        got["passed"] += 1
        if groups:
            G = groups.pop(0)
            pools = {i: make_pool(G, row, i, name) for i in provers}
            proofs = {i: prove(G, row, i, name, pools[i], turn(t[i]), c, n[i]) for i in provers}
            good = check(G, row, name, pools, proofs, range(1, G.f + 2))
            v = E + engine(G, check.kept, list(G.S)) + sum(p["pub"]["o"] - 2**12 for p in proofs.values()) + sum(n[i] for i in S if i not in provers)
            got["checked"], got["opened"] = got["checked"] + 1, got["opened"] + (good is True and v % 2**13 == (E + sum(n.values())) % 2**13)
            print(f"   T {G.T}, f {G.f}, keys of {G.a + 1}: {len(provers)} proofs, locks open {good}; values listed for a call {sum(d['listed'] for d in proofs[1]['deals'])},"
                  f" tries for the rows {[p['tries'] for p in proofs.values()]}", flush=True)
        z = offset + sum(y[i][:1280] for i in S) + times(c, secret[:1280])
        sig = _steer.combine(PS, ahat, t1, w1, ctilde, c, z % Q)
        if sig:
            got["signed"] += 1
            got["verified"] += stock_verify(PS, pk, b"", msg, sig)
            got["forged"] += stock_verify(PS, pk, b"", msg + b"x", sig)
    print("  ", got, f"; {got['attempts'] / count:.1f} attempts for a signature", flush=True)
    error = sqrt(row.model * (row.model - 1) / count)
    print(f"   the model of the rows: {row.model:.2f} attempts (the format passes {row.passes:.3f}), with a standard error of {error:.2f} on a mean over {count} signatures")
    assert got["opened"] == got["checked"] and got["verified"] == count and got["forged"] == 0
    return c, got["attempts"] / count


print("2. Signing")
places = np.arange(2816).reshape(11, 256)
five = Row(5, 107500, 21500, 0.0742, 1.56, 14, lambda i: rng.integers(-4, 5, (11, 256)) * ((places + i) % 5 < 3))
c, mean = sign(five, [Group(5, 2, 1, rng), Group(5, 2, 2, rng)], 100, range(1, 6))
assert 3.9 < mean < 6.3
narrow = lambda i: np.concatenate([np.rint(rng.normal(0, 1.99, (5, 256))), rng.choice([-1, 0, 1], (6, 256), p=[0.085, 0.83, 0.085])]).astype(np.int64)
_, mean = sign(Row(25, 122500, 22500, 0.0452, 2.18, 16, narrow), [Group(25, 12, 2, rng)], 20, range(1, 26))
assert 5 < mean < 17

print("3. Cheaters among seven parties with f = 3: passes under all rules, passes with the rule dropped")
row, i, G, G1 = five, 1, Group(7, 3, 2, rng), Group(7, 3, 1, rng)
p, KEEP = row.part[i], (1, 2, 3, 4)
forced = lambda t, radius, sign=1: round((-np.append(ring(p["kappa"], c).astype(float), sign * (row.BI**2 - ring(p["kappa"], c) @ ring(p["kappa"], c))**0.5) / UNIT
                                          @ (t["O"] @ t["a"]) / NORM * radius - (row.BI / UNIT)**2 / 2) / STEP)
t = turn(latent())
true, pool = forced(t, t["radius"]), make_pool(G, row, i, "pool")
for group in (G, G1):
    mine = pool if group is G else make_pool(group, row, i, "pool")
    assert check(group, row, "true", {i: mine}, {i: prove(group, row, i, "true", mine, t, c, true)}, KEEP)
proof = {i: prove(G, row, i, "view", pool, t, c, true)}
assert check(G, row, "view", {i: pool}, proof, KEEP, views={7: b"another view"}) is False
print("   a true proof opens the locks on keys of two and of three, and opens none if one party holds another view")
assert check(G, row, "view", {i: pool}, proof, KEEP, views={(7, 1): b"another view"}) is None
print("   control: with the other view toward the first keeper alone, some locks open, which counts neither as True nor as False below")


def play(what, rule, t, n, differ=None, after=None, **cheat):
    out = []
    for rules in ((), (rule,)):
        name = (what, rules)
        mine = pool if differ is None and rule != "parts" else make_pool(G, row, i, name, rules, differ)
        proof = prove(G, row, i, name, mine, t, c, n, rules, **cheat)
        if after:
            after(name, mine, proof)
        out.append(check(G, row, name, {i: mine}, {i: proof}, KEEP, rules))
    print(f"   {what}: {out[0]}, {out[1]} (without {rule})", flush=True)
    assert out == [False, True]
    return mine, proof


play("a score of three nats", "up", t, round(3 / STEP))
play("a score of minus nine nats", "down", t, round(-9 / STEP))
long = dict(t, a=t["a"] * 3)
play("a direction three times too long", "norm", long, forced(long, t["radius"]))
play("a radius of 200", "radius", t, forced(t, 200), radius=RAD * 200)
play("the pad with the other sign", "pad2", t, forced(t, t["radius"], -1), sign=-1)
inner = np.append(ring(p["kappa"], c), isqrt(row.BI**2 - ring(p["kappa"], c) @ ring(p["kappa"], c))) @ (np.rint(t["O"] * ROT).astype(np.int64) @ t["a"]).astype(object)
play("a product 512 units too low, for one more step", "ceiling", t, true + 1, product=inner // CUT_AT - 512)
top = dict(t, shift=obj([t["shift"][0], -t["u"][1] % LIMB]))
play("the top shell, claimed", "upper", top, forced(t, 24), shell=15, radius=RAD * 24)
at = PLACE["squares"].start
play("squares that wrap modulo p", "rows", t, round(3 / STEP), fix=lambda x, put, pub, e: x.__setitem__(slice(at + 24, at + 27), three_squares(4 * (pub["tol"] - e + P) + 1, rng)))


def any_wrap(x, put, pub, e):  # a wrap that is no bit brings the rank to zero
    put("wrap", [(u + s) * pow(LIMB, -1, P) % P for u, s in zip(t["u"], t["shift"])])
    x[at + 3:at + 9] = [1, 0, 0, 1, 0, 0]


play("the top shell by a wrap that is no bit", "wrap", t, forced(t, 24), shell=15, radius=RAD * 24, fix=any_wrap)
out = {}
for last in (1, 0):
    for step in (0, 1):
        half = dict(t, u=obj([Fraction(2001, 2), 5]), shift=obj([LIMB - 1001 + step, LIMB - 5]))
        name = ("half", last, step)
        proof = prove(G, row, i, name, pool, half, c, forced(t, 24), upper=UPPER[:15] + [last], rows=8, shell=15, radius=RAD * 24)
        out[last, step] = check(G, row, name, {i: pool}, {i: proof}, KEEP, rows=8, upper=UPPER[:15] + [last])
print(f"   a rank that is a half, on eight rows, at two neighbouring shifts: limit 2 {out[1, 0]}, {out[1, 1]}; limit 1 {out[0, 0]}, {out[0, 1]}")
assert out == {(1, 0): False, (1, 1): True, (0, 0): True, (0, 1): True}
mine, proof = play("a block mask whose bit 9 differs between the fields", "link", t, true, differ=9)
print(f"      the sum is then false by {(engine(G, check.kept, [2, 3, 4, 5]) + proof['pub']['o'] - 2**12 - true + 2**12) % 2**13 - 2**12} steps")


def through(F, zeros, x):
    """The polynomial of degree f with the value 1 at 0 and zeros at these f places, at x."""
    return weights(F, [0] + zeros, x)[0]


def late_parts(name, mine, proof):  # the prover and party 4 move the mask of the last level by a polynomial, after all coins
    get = lambda j: call_point(row, name, i, j, proof, kept[j], name[1])
    kept, some, deal = {j: pool_point(G, row, i, j, mine, name[1]) for j in G.S}, [4, 5, 6, 7], proof["deals"][0]
    old = {j: get(j) for j in some}
    delta = sum(w * old[j] for w, j in zip(weights(Prime, some, 0), some)) % P
    deal["draft"][4][ENTRIES + 18] += 1
    slope, inverse, e = (get(4) - old[4]) % P, one, P**3 - 2
    deal["draft"][4][ENTRIES + 18] -= 1
    while e:
        inverse, slope, e = mul(inverse, slope) if e & 1 else inverse, mul(slope, slope), e >> 1
    move = mul(delta, inverse)
    for j in (1, 2, 3, 4):
        for r in range(3):
            step = move[r, 0] * through(Prime, [5, 6, 7], j)
            if j in deal["part"]:
                deal["part"][j][ENTRIES + 21 * r + 18] = (deal["part"][j][ENTRIES + 21 * r + 18] + step) % P
            else:
                deal["draft"][j][ENTRIES + 21 * r + 18] = (deal["draft"][j][ENTRIES + 21 * r + 18] - step) % P


play("a score of three nats, with parts changed after the coins by the prover and one more cheater", "parts", t, round(3 / STEP), after=late_parts)


def shifted(name, mine, proof):  # an honest dealer: the coordinator and parties 4 and 5 flip bit 9 of its score mask and block mask, and the masks of tests
    deal, places = mine["small"], [9, 13 + 9] + [13 + MU + k for k in np.flatnonzero(mine["pub"]["tests"][:, 9])]
    for j in (2, 3, 4, 5):
        side = deal["part"] if j in deal["part"] else deal["draft"]
        side[j] = side[j].copy()
        side[j][places] ^= through(Small, [1, 6, 7], j)


mine, proof = play("an honest dealer's bits in GF(32), shifted by the coordinator and two cheaters", "parts", t, true, after=shifted)
gap = engine(G, check.kept, [1, 2, 3, 6]) - number(mine["rho"])
print(f"      the sum is then false by {gap} steps, and the sign shows bit 9 of the mask, {mine['rho'][9]} (only this toy deals these bits under roots)")
assert gap == 512 * (1 - 2 * mine["rho"][9])
real = G.deal


def crooked(j, label, count, F):
    d = real(j, label, count, F)
    if label == ("off", "block"):
        d["part"][2][0] = (d["part"][2][0] + 1) % P
        d["root"] = digests(d["part"])
    return d


G.deal = crooked
assert check(G, row, "off", {i: pool}, {i: prove(G, row, i, "off", pool, t, c, true)}, KEEP) is False
G.deal = real
print("   a lone cheater binds a part that puts one honest point off the polynomial, and no lock opens")
deals, seven, nine = blind(G, 3, "slot"), lift([7]), lift([9])
a, b = (opened([lock_share(G, j, 3, view, deals, d, d2, label="slot") for j in G.S]) for view, d, d2 in ((b"a", seven, 1), (b"b", nine, 3)))
key = lock_key(G, 3, "slot")
assert [(x - 7 * (y - x) * pow(2, -1, P)) % P for x, y in zip(a[0], b[0])] == key[0] and a[1] ^ big_mul(a[1] ^ b[1], big_pow(2, 2**255 - 2)) == key[1]
print("   with key and blind drawn once for two views, two failed checks give the key of a lock")
a, b = (opened([lock_share(G, j, 3, view, deals, d, d2) for j in G.S]) for view, d, d2 in ((b"a", seven, 1), (b"b", nine, 3)))
assert [(x - 7 * (y - x) * pow(2, -1, P)) % P for x, y in zip(a[0], b[0])] not in [lock_key(G, 3, view)[0] for view in (b"a", b"b")]
print("      control: with the blind alone drawn once, and keys that name the view, the same solver gives neither key")
mine, proof = play("a flip of 32 more than a bit, which the small field reads as the bit", "formats", t, true, flip=32 * (np.arange(13) == 4))
gap = (engine(G, check.kept, [2, 3, 4, 5]) + proof["pub"]["o"] - true) % 2**13 - 2**12
print(f"      the sum is then false by {gap} steps")
assert abs(gap) == 512
_, proof = play("squares that wrap modulo p, on one row after a search", "formats", t, round(3 / STEP), rows=1, search=True,
                fix=lambda x, put, pub, e: x.__setitem__(slice(at + 24, at + 27), three_squares(4 * (pub["tol"] - e + P) + 1, rng)))
print(f"      the search took {proof['tries'] + 1} hashes")
play("a true proof with three entries too many", "formats", t, true, after=lambda name, mine, proof: proof.update(v=np.concatenate([proof["v"], obj([0, 0, 0])])))


def words(group, j, k, label):
    """The part of a key as section 3.1 reads a stream: three words of 80 bits below p, and 255 bits."""
    s = [H(group.key[min(j, k), max(j, k)], "key", group.field(F), label, k) if j != k else bytes(64) for F in (Prime, Small)]
    return obj([w for n in range(6) if (w := int.from_bytes(s[0][10 * n:10 * n + 10], "little")) < P][:3]).reshape(3, 1), int.from_bytes(s[1][:32], "little") % 2**255


def one_stream(group, cheaters, field):
    """A score of three nats, with true claims in GF(2^255). The cheaters take their parts off the sum there, and read the rest as the hidden part of the key modulo p.
    True if this gives both keys of each honest keeper, whose sum modulo p is not its key."""
    group.field, name = field, ("field", group.T, field(Prime))
    mine = make_pool(group, row, i, name)
    delta, view, _ = values(group, row, name, {i: mine}, {i: prove(group, row, i, name, mine, t, c, round(3 / STEP))})
    out = []
    for k in set(range(1, group.f + 2)) - set(cheaters):
        first, second = opened([lock_share(group, j, k, view, blind(group, k, name), *delta[j]) for j in group.S])
        own = opened([words(group, j, k, view) for j in cheaters])
        rest = second ^ own[1]
        assert first != lock_key(group, k, view)[0]
        out.append(([(x + (rest >> 80 * n) % 2**80) % P for n, x in enumerate(own[0])], second) == lock_key(group, k, view))
    return all(out)


_dealt_proof.key_part, three, named = words, Group(3, 1, 1, rng), G.field
out = [one_stream(three, (1,), named), one_stream(three, (1,), lambda F: ""), one_stream(G, (1, 4, 5), lambda F: "")]
_dealt_proof.key_part, G.field = key_part, named
print(f"   among three parties, where one pair hides a key, the key in one field gives the key in the other, for a score of three nats: {out[0]}, {out[1]} (without the field in the label)")
print(f"      among seven, where three pairs hide it, the same reading gives it without the field in the label: {out[2]}")
assert out == [False, True, False]


def bound_part(use, change, rules):  # the dealer binds, under its own root, a part for party 2 that has another form
    def deal(j, label, count, F):
        d = real(j, label, count, F)
        if label == ("form", use) or (j, label, F) == (i, ("blind", "form"), use):
            d["part"][2] = change(d["part"][2])
            d["root"] = digests(d["part"])
        return d
    G.deal = deal
    try:
        mine = make_pool(G, row, i, "form", rules)
        return check(G, row, "form", {i: mine}, {i: prove(G, row, i, "form", mine, t, c, true, rules)}, KEEP, rules)
    except ValueError:
        return "party 2 stops with an error"
    finally:
        G.deal = real


for what, use, change, dropped in (("32 added at a score mask", "bits", lambda x: x | 32 * (np.arange(len(x)) == 3).astype(np.uint8), True),
                                   ("one value too many", "block", lambda x: np.append(x, 0), "party 2 stops with an error"),
                                   ("32 added in the blind over GF(32)", Small, lambda x: x | 32 * (np.arange(len(x)) == 3).astype(np.uint8), True),
                                   ("p added in the blind modulo p", Prime, lambda x: x + obj([P, 0, 0]), True)):
    out = [bound_part(use, change, rules) for rules in ((), ("formats",))]
    print(f"   a true proof with a bound part that has {what}: {out[0]}, {out[1]} (without formats)")
    assert out == [False, dropped]
