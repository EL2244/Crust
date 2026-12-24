"""The integer programs of proofs/pingo-fixed.md against exact arithmetic, and a run that signs with them.

Run: python3 shared_fixed_toy.py   (about five minutes)

Each program is compared with mpmath at the reals behind its coins. Part 4 signs for a stock verifier on the stock row for 5 of 5,
with a dealt key and coin, and checks each called attempt on shares. Commitments and pair masks of responses are left out.
"""
import random
from bisect import bisect_right
from itertools import accumulate, combinations
from math import ceil

from _pingo import PS, STEP, WINDOW, rime
from _shared_fixed import *
from _shared_proof import ENTRIES, PLACE, SIZES, CENTRE, P, Group, H, field, lock_key, lock_share, point, prove, ring

rng = random.Random(9)
lg = lambda x: f"2^{float(mp.log(x, 2)):.1f}"
size = lambda v: mp.sqrt(mp.fsum(x * x for x in v))
behind = lambda n, pick: n + (mpf(rng.getrandbits(200)) / 2**200, mpf(0), 1 - mpf(2)**-200)[pick]


def exact_direction(s, pairs, pick):
    s, z = [mpf(0)] + sorted(behind(x, pick) / 2**192 for x in s) + [mpf(1)], []
    for a, b, (x, y) in zip(s, s[1:], pairs):
        x, y = behind(x, pick), behind(y, pick)
        z += [v * mp.sqrt((b - a) / (x * x + y * y)) for v in (x, y)]
    return [v / size(z[:257]) for v in z[:257]]


def exact_turn(rot, y):
    y = [-s * v for s, v in zip(rot[1], y)]
    for t in range(256, -1, -1):
        c = 2 * mp.fsum(int(a) * b for a, b in zip(rot[0][t], y[t:])) / int(rot[0][t] @ rot[0][t])
        y[t:] = [b - c * int(a) for a, b in zip(rot[0][t], y[t:])]
    return y


print("1. Direction, radius and rotation")
seen = short = 0
for n in range(30):
    hat, s, pairs = direction(rng)
    seen = max(seen, size([mpf(int(a)) / 2**80 - b for a, b in zip(hat, exact_direction(s, pairs, n % 3))]))
    short = max(short, size([mpf(int(a)) / 2**80 - b for a, b in zip(hat, exact_direction([x >> 128 << 128 for x in s], pairs, 1))]))
many = np.array([direction(rng)[0].astype(float) / 2**80 for _ in range(3000)])
flat = np.random.default_rng(1).random((3000, 129))
flat = np.repeat(np.sqrt(flat / flat.sum(axis=1, keepdims=True)), 2, axis=1) * np.cos(np.random.default_rng(2).random((3000, 258)) * 2 * np.pi)
print(f"   direction within {lg(seen)} (bound 2^-74.7; control, words of 64 bits: {lg(short)}); fourth moment {(many**4).mean() * 257 * 259 / 3:.3f} of its value,"
      f" last entry squared {(many[:, 256]**2).mean() * 257:.2f} (control, uniform squared radii: {(flat**4).mean() * 258 * 260 / 3:.2f})")
assert seen < 2**-74.7 < short and abs((many**4).mean() * 257 * 259 / 3 - 1) < 0.02 and (flat**4).mean() * 258 * 260 / 3 < 0.8
true = lambda l, r: (scale(l) * r * mp.exp(mpf(5) / 4 - r * r / 512))**256
lack = [2**120 * true(l, mpf(r) / 2**112) - accept(l, r) for l in range(16) for r in [LO[l], HI[l] - 1] + [rng.randrange(LO[l], HI[l]) for _ in range(150)]]
rate = max(abs(32 * scale(l)**256 * mp.exp(320) * NORM * (tail(mpf(LO[l]) / 2**112) - tail(mpf(HI[l]) / 2**112)) * 2**112 / (HI[l] - LO[l]) - 1) for l in range(16))
tries = [np.mean([radius(l, rng)[2] for _ in range(600)]) for l in (0, 7, 15)]
greedy = [down(2**124 * scale(l) / max(true(l, mpf(r) / 2**112) for r in (LO[l], HI[l]))**(mpf(1) / 256)) for l in range(16)]
loose = [np.mean([radius(l, rng, greedy)[2] for _ in range(600)]) for l in (0, 7, 15)]
squares = [(radius(shell(rng.getrandbits(32)), rng)[0] / 2**112)**2 for _ in range(3000)]
print(f"   acceptance is low by {float(min(lack)):.0f} to {float(max(lack)):.0f} units of 2^-120 (bound 0 to 5,300); exact rates within {lg(rate)} of 1/32; mean tries in shells 0, 7, 15: "
      + ", ".join(f"{x:.0f}" for x in tries) + " (control, each shell at its best rate: " + ", ".join(f"{x:.1f}" for x in loose) + ", exactly " + ", ".join(f"{float(32 * (scale(l) * 2**124 / greedy[l])**256):.1f}" for l in (0, 7, 15)) + f"); squared radius {np.mean(squares):.1f}, variance {np.var(squares):.0f}")
assert 0 <= min(lack) and max(lack) < 5300 and rate < 2**-103 and all(28 < x < 36 for x in tries) and loose[1] < 3 and abs(np.mean(squares) - 257) < 1.5
latents, seen, far = [], 0, 0
for n in range(3):
    rot, (hat, s, pairs), l = expand(rng), direction(rng), (0, 9, 15)[n]
    rho, word, _ = radius(l, rng)
    star_g = [(LO[l] + (HI[l] - LO[l]) * behind(word, n) / 2**128) / 2**112 * v for v in exact_turn(rot, exact_direction(s, pairs, n))]
    latents.append((rho * turn(rot, hat) >> 112, star_g))
    seen = max(seen, size([mpf(int(a)) / 2**80 - b for a, b in zip(*latents[-1])]))
    O = -np.diag(np.array(rot[1], dtype=float))
    for t in range(256, -1, -1):
        v = rot[0][t].astype(float)
        O[t:] -= np.outer(v, 2 * v @ O[t:] / (v @ v))
    far = max(far, np.linalg.norm(matrix(rot).astype(float) / 2**24 - O, 2))
print(f"   g within {lg(seen)} (bound 2^-64.9); the matrix of the relation within {lg(far)} of the rotation (bound 2^-15.5)")
assert seen < 2**-64.9 and far < 2**-15.5

print("2. kappa, its inverse, phi and the centre")
sampler = rime("sampler")


def sample(var):
    """Values with the masses of Rime's Sample."""
    out = []
    for v, count in zip(var, (1280, 1536)):
        sums, m = list(accumulate(sampler.weights(v.numerator, 1))), sampler.ladder(v.numerator, 1)
        for _ in range(count):
            y = bisect_right(sums, rng.getrandbits(104)) * rng.choice((1, -1)) << len(m)
            out.append(y + sum(rng.getrandbits(k).bit_count() << e for e, k in enumerate(m)) - sum(k << e for e, k in enumerate(m)) // 2)
    return obj(out).reshape(11, 256)


FINE = obj(near(2**400 * mp.cos(mp.pi * j / 256)) for j in range(512))[np.outer(2 * np.arange(128) + 1, np.arange(128)) % 512]
at = lambda a: [mpf(int(v)) / 2**400 for v in 2 * (FINE @ a[:128]) - (a[0] << 400)]
widths = lambda first, second, a: (Fraction(first**2 // a), Fraction(second**2 // a - 5592406))
gauss = lambda s, D: obj(round(rng.gauss(0, s) * D) for _ in range(256))
thin = [mul(gauss(0.05, 2**21), np.append(obj([1, 2, 1]), [0] * 253)) for _ in range(11)]
for name, x, D, var, b, (g, star_g) in (("ramp, 17 active, scale 2^10 2520", [gauss(0.37 * (7.2 if j < 5 else 1.475), 2520 << 10) for j in range(11)], 2520 << 10, widths(117500, 21750, 17), 0.0516, latents[2]),
                                        ("a thin rest, kappa at its floor", thin, 2**21, widths(115000, 20250, 3), 0.0658, latents[0])):
    key, n0 = shape(x, D, var, int(b * UNIT)), sample(var)
    gam = [sum(v / (D * D * real(var[p])) for p, v in enumerate(two)) for two in zip(*(at(sum(mul(x[j], star(x[j])) for j in js)) for js in (range(5), range(5, 11))))]
    kap = [v / UNIT for v in at(key[0])]
    phi = [1 / k**2 / (1 + mp.sqrt(1 - a / k**2)) for a, k in zip(gam, kap)]
    reserve = real(max(1200**2 / var[1], 32 * 1183**2 / var[0]))
    assert all(k >= mpf(2)**-10 and k * k * (1 - reserve) >= a for a, k in zip(gam, kap)) and shape(x, D, var, int(0.6 * b * UNIT) if D > 2**21 else 8000) is None
    wide = lambda v: whole(obj(down(u * 2**300) for u in v) @ FINE >> 407)
    w = sum((sum(mul(star(x[j]), n0[j]) for j in js) << 300) // (D * v.numerator) for js, v in zip((range(5), range(5, 11)), var))
    p = mul(wide([1 / k for k in kap]), obj(down(v * 2**300) for v in star_g[:256])) - mul(wide(phi), w) >> 300
    gap = lambda key: size([mpf(int(v)) / 2**300 for j, c in enumerate(centre(x, D, var, key, g, n0)) for v in (c << 236) - (n0[j] << 300) - mul(x[j], p) // D])
    errs = max(abs(k * v / 2**96 - 1) for k, v in zip(kap, at(key[1]))), max(abs(a * (v / 2**96 - f)) for a, v, f in zip(gam, at(key[2]), phi))
    cut = gap((key[0], key[1] >> 56 << 56, key[2] >> 56 << 56))
    print(f"   {name}: least kappa {lg(min(kap))}; inverse within a share {lg(errs[0])}, Gamma phi within {lg(errs[1])} (bounds 2^-91, 2^-87); centre within {lg(gap(key))} (bound 2^-46.9; control, 40 bits: {lg(cut)})")
    assert errs[0] < 2**-91 and errs[1] < 2**-87 and gap(key) < 2**-46.9 < cut

print("3. The two coins and the score")
worst = max(abs(mpf(keep(v, f)) / 2**80 / mp.exp((2 * v * mpf(f) / 2**64 - (mpf(f) / 2**64)**2 - 224) / 512) - 1)
            for v, f in [(224, 2**63 - 1), (-224, 2**63 - 1), (-224, -2**63)] + [(rng.randrange(-224, 225), rng.getrandbits(64) - 2**63) for _ in range(3000)])
low = [2**80 * mp.expm1(LAM * y / 2**80) / mp.expm1(LAM) - horner(UP, y, 80) for y in [0, 1, 2**80 - 1] + [rng.getrandbits(80) for _ in range(3000)]]
mean = lambda up: max(abs((1 + up(y) * mp.expm1(LAM)) / mp.exp(LAM * y / 2**80) - 1) for y in range(0, 2**80, 2**72))
dither = mp.quad(lambda t: mp.exp(LAM * (t - DITHER)) * (2**-10 - abs(t)) * 2**20, [-2**-10, 0, 2**-10]) - 1
print(f"   keep within a share {lg(worst)} (bound 2^-73); the chance to round up is low by {float(min(low)):.0f} to {float(max(low)):.0f} units of 2^-80 (bound 0 to 17)")
print(f"   the mean of the exponential is off by {lg(mean(lambda y: mpf(horner(UP, y, 80)) / 2**80))} for the rounding and {lg(abs(dither) + mpf(2)**-600)} for the dither (control, rounding with no bias: {lg(mean(lambda y: mpf(y) / 2**80))})")
assert worst < 2**-73 and 0 <= min(low) and max(low) < 17 and abs(dither) < 2**-200 and mean(lambda y: mpf(y) / 2**80) > 2**-21
seen, bi = 0, int(0.17 * UNIT)
for g, star_g in latents * 40:
    kc = obj(rng.randrange(-60000, 60000) for _ in range(256))
    theta = -(mp.fsum(int(a) * b for a, b in zip(kc, star_g)) + mp.sqrt(bi * bi - int(kc @ kc)) * star_g[256]) / UNIT - (bi / UNIT)**2 / 2
    seen = max(seen, abs(mpf(int(plain(kc, g, bi))) / 2**80 - theta / LAM))
spread = [score(x, rng)[0] - x / 2**80 for x in [rng.getrandbits(90) - 2**89 for _ in range(20000)]]
print(f"   score within {lg(seen)} unit (bound 2^-58.9); the rounded score less the score lies in [{min(spread):.3f}, {max(spread):.3f}]")
assert seen < 2**-58.9 and max(map(abs, spread)) < 1.001

print("4. A run with these programs")
_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ACTIVE, VAR, CHAIN, (BI, HALF, THETA) = _mldsa.Q, (1, 2, 3), widths(107500, 21750, 3), 14, row(Fraction(106, 1000))
LOW, END, G = ceil(1.73 / STEP), ceil((1.73 + WINDOW) / STEP), Group(5, 2, 43, np.random.default_rng(6))
_steer.FILTER[65] = 1001
while True:
    pieces = {U: obj(rng.randrange(-4, 5) for _ in range(2816)).reshape(11, 256) for U in combinations(G.S, 2)}
    six = {i: sum(6 // len(set(ACTIVE) - set(U)) * s for U, s in pieces.items() if i not in U) for i in ACTIVE}
    keys = {i: shape(six[i], 6, VAR, BI) for i in ACTIVE}
    if None not in keys.values():
        break
secret, seed = sum(pieces.values()).ravel().astype(np.int64), rng.randbytes(32)
ahat = _mldsa.expand_a(PS, seed)
image = lambda y: (_mldsa.mat_vec(ahat, y[:1280], _mldsa.ZETAS) + y[1280:]) % Q
t1, t0 = _mldsa.power2round(image(secret))
pk, steer = _mldsa.pk_encode(seed, t1), _steer.Key(PS, ahat, t0, 21750, flips=6)
masked = {i: keys[i][0] + G.kappa_mask(0, i, "pool") for i in ACTIVE}


def attempt(i, name):
    hat, u, rot = direction(rng)[0], rng.getrandbits(32), expand(random.Random(H(name, i)))
    rho = radius(shell((u + rot[3]) % M), rng)[0]
    g = rho * turn(rot, hat) >> 112
    return dict(a=rounded(hat, rng), u=u, rot=rot, rho=rho, g=g, y=nonce(six[i], 6, VAR, keys[i], g, sample, image, rng))


def witness(i, t, n, pub):
    x, found = np.zeros(len(SIZES), dtype=object), entries(t["a"], t["u"], t["rho"], n, ring(keys[i][0], pub["c"]), pub["O"], pub["shift"], pub["o"], G.parity(0, i, pub["coin"]), (BI, HALF, THETA))
    for name, v in (found or {}).items():
        x[PLACE[name]] = v
    return None if found is None or t["rot"][2] else x


count, used, units = dict(attempts=0, called=0, opened=0, signed=0, verified=0, forged=0), 0, 0
while count["signed"] < 5:
    count["attempts"] += 1
    name, msg = ("block", count["attempts"]), rng.randbytes(16)
    t = {i: attempt(i, name) for i in ACTIVE}
    cells = sum(image(t[i]["y"]) // 8184 for i in ACTIVE) % 1024
    offset, w1, ctilde, c = _steer.steer(steer, _mldsa.message_hash(pk, b"", msg), (8184 * cells + 4092 * 3) % Q)
    n = {i: score(plain(ring(keys[i][0], c), t[i]["g"], BI), rng)[0] for i in ACTIVE}
    coin = int(-np.log2(1 - rng.random()) * 256)
    if coin >= 256 * CHAIN or not LOW <= coin + sum(n.values()) < END:
        continue
    pubs = {i: dict(c=c, shift=t[i]["rot"][3], O=matrix(t[i]["rot"]), B=BI, view=ctilde, o=(n[i] - G.rho(i, name)) % 2**13, coin=name, half=HALF, tol=THETA) for i in ACTIVE}
    x = {i: witness(i, t[i], n[i], pubs[i]) for i in ACTIVE}
    assert witness(1, t[1], n[1] + 4, pubs[1]) is None  # control: a score four units off is refused in line 4
    used = max([used] + [abs(v[PLACE["gap"]][0]) / THETA for v in x.values()])
    units = max([units] + [sum((a - b)**2 / 4**m for k, (a, b, m) in enumerate(zip(v, CENTRE, SIZES)) if k not in range(len(v))[PLACE["parity"]]) for v in x.values()])
    proofs = {i: prove(G, i, name, "pool", x[i], keys[i][0], pubs[i]) for i in ACTIVE}
    view = H("view", name, ctilde, [(pubs[i]["o"], list(p["v"]), p["sent"], p["x"]) for i, p in proofs.items()])
    delta = {j: sum(a * point(G, j, i, name, "pool", proofs[i], masked[i], pubs[i]) for a, i in zip(field(view, n=3), ACTIVE)) % P for j in G.S}
    count["called"] += 1
    count["opened"] += all(sum(lock_share(G, j, i, view, delta[j]) for j in G.S) % P == lock_key(G, i, view) for i in ACTIVE)
    sig = _steer.combine(PS, ahat, t1, w1, ctilde, c, (offset + sum(t[i]["y"][:1280] for i in ACTIVE) + _mldsa.times(c, secret[:1280])) % Q)
    if sig:
        count["signed"] += 1
        count["verified"] += _mldsa.stock_verify(PS, pk, b"", msg, sig)
        count["forged"] += _mldsa.stock_verify(PS, pk, b"", msg + b"x", sig)
print("  ", count, f"; the largest gap takes {used:.2f} of its bound, and the entries beside the halves take {units:.0f} of 292 units")
assert count["opened"] == count["called"] and count["verified"] == 5 and count["forged"] == 0 and units < 292
