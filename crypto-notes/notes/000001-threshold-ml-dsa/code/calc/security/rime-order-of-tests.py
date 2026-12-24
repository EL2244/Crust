#!/usr/bin/env python3
"""Rime: what a test on a secret shows if its verdict is visible behind a failed signature, mac or tag (proofs/order-of-tests.md).
Run: python3 rime-order-of-tests.py      (it imports code/rime/reference; about ten minutes, 1.2 GB)

Part 1 runs the reference at 2 of 3 with party 3 corrupt. The cheater puts a seed of its choice into the box of party 1, or into
its own message of a repair. Each line runs some of the tests that stand before (V9), and says whether (V9) meets the chosen piece.
Refitted data list the image and identifier of the chosen seed, and foreign data are also signed on a description of the cheater's keys.
In Restore the device keeps dk and pads under the gid of Request.
Part 2 makes three keys in parameter set 1. Each call shows the one verdict of (V9) over both signer sets, on the hidden piece beside
a chosen one. A chosen piece is drawn uniformly given that its second part is long, as a search among seeds gives it, and the search
itself is not run. The verdicts come from the key check in floating point, which is compared with the reference. A logistic fit reads
the second part of the hidden piece, and linear algebra on the public image gives the first. The signature goes to the package cryptography.
Part 3 is a model of Take for earned responses on small groups, where the test on the range of a padded share shows behind a failed signature and tag."""
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from scipy.optimize import minimize

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "rime" / "reference")]
fips, core, K, repair, suites, honest = map(importlib.import_module, "fips core keygen repair suites honest".split())
Abort, Record, split, xor, q = core.Abort, core.Record, core.split, core.xor, core.q
KNOWN, HIDDEN, NEW = (2,), (3,), bytes(range(32))
def word(x): return "yes" if x else "no"


def unchecked(data):
    """The group and boxes of recovery data, with no test of signatures."""
    r = core.Reader(data)
    d = K.read_description(r.take(r.number(4)))
    view, size = r.take(64), K.secret_size(d.P) + 64 + K.SIG
    g = K.group(d, view, r.take(len(data) - r.at - 3 * size))
    g.boxes = {j: r.take(size)[:-K.SIG] for j in d.keys}
    return g


def refit(g, data):
    """The data with the image and identifier of the chosen seed in place of the true ones."""
    new = data.replace(core.pack_mod_q(g.images[KNOWN]), core.pack_mod_q(core.image(g.P, g.rho, core.piece(g.P, NEW, g.sid, KNOWN))))
    return new.replace(K.seed_ids(g)[KNOWN], K.seed_id(g.P, NEW, g.sid, KNOWN)) if g.P.seed_keys else new


def foreign(g, data, box):
    """Refitted data that three keys of the cheater certify, on a description of its own, with this box at each place."""
    own, start, size = [bytes([j]) * 32 for j in (1, 2, 3)], 4 + len(g.d.bytes), K.secret_size(g.P) + 64
    d = K.describe(g.P, b"test", [K.identity(x)[0] for x in own])
    middle = refit(g, data)[start:len(data) - 3 * (size + K.SIG)]
    h = K.group(K.read_description(d), middle[:64], middle[64:])
    return data[:4] + d + middle + b"".join(box + K.identity_sign(x, b"certify", K.certified(h, j + 1, box), bytes(32)) for j, x in enumerate(own))


def outcome(tests, data, secret, mac, true, trusted):
    """The first of the listed tests that refuses, or whether (V9) meets the chosen piece beside the hidden one."""
    g = unchecked(data)
    try:
        if "description" in tests:
            at = "the description"
            core.require(g.d.bytes == trusted, at)
        if "Check" in tests:
            at = "Check"
            K.check(data)
        if "own key" in tests:
            at = "the search for the own key"
            K.place_of(g.d, seed)
        if "mac" in tests:
            at = "the mac"
            mac(g)
        if "(V8)" in tests:
            at = "(V8)"
            K.load(g, 1, secret)
    except Abort as e:
        if str(e) != "key check":
            return "refused by " + at
    return "(V9) meets it" if secret[-64:] == NEW + true[-32:] else "WRONG"


print("Part 1. A chosen seed beside the hidden one, on the reference")
print("set | step | data | tests before (V9) | outcome")
for byte in (1, 11):
    w = honest.World(b"order of tests")
    seeds, data = w.make_key(suites.params(suites.suite_of(byte), 2, 3))
    g, cheat, seed = K.check(data), K.recover(seeds[3], w.description, data), seeds[1]
    if byte == 11:  # party 1 on a new device, whose box no signature covers
        w.repair(seeds, w.confirm(seeds, data), 1, (2, 3))
        seed, log = w.fresh("repair/1"), dict(w.log)
    box = log["repair/box"] if byte == 11 else g.boxes[1]
    true, at = K.open_box(seed, g.gid, 1, box), len(box) - 128
    changed = box[:at] + xor(box[at:at + 32], cheat.seeds[KNOWN], NEW) + box[at + 32:]
    secret = xor(changed[:-64], core.HK(b"box", [seed, changed[-64:]], len(changed) - 64))
    step, carried = ("Recover", data.replace(box, changed)) if byte == 1 else ("Recover after a repair", data)
    kinds = [("true", carried), ("refitted", refit(g, carried)), ("foreign", foreign(g, data, changed))]
    for tests in (["Check"], ["mac"], ["(V8)"], ["Check", "(V8)"], ["Check", "own key"] if byte == 1 else ["description", "Check", "(V8)"]):
        for name, x in kinds:
            print(byte, "|", step, "|", name, "|", ", ".join(tests), "|", outcome(tests, x, secret, lambda h: K.open_box(seed, h.gid, 1, changed), true, w.description))
    if byte == 11:
        ek, dk = repair.device_keys(seed, g.gid, 1)
        shared, ct = fips.kem_encaps(ek, bytes(32))
        parcels = {2: log["repair/parcel/2"], 3: core.le(3, 2) + ct + repair.wrap(shared, g.gid, 3, 1, ct, NEW)}
        got = {j: repair.wrap(fips.kem_decaps(dk, b[2:1570]), g.gid, j, 1, b[2:1570], b[1570:]) for j, b in parcels.items()}
        for tests, (name, x) in [([], kinds[0])] + [(t, k) for t in ([], ["Check"], ["description", "Check"], ["gid"]) for k in kinds[1:]]:
            h = unchecked(x)
            kept = all(K.seed_id(h.P, got[j], h.sid, U) == K.seed_ids(h)[U] for j, U in ((3, KNOWN), (2, HIDDEN)))
            out = "refused by gid" if "gid" in tests and h.gid != g.gid else outcome(tests + ["(V8)"] * kept, x, got[3] + got[2], None, true, w.description)
            print(byte, "| Restore |", name, "|", ", ".join(tests + ["identifiers", "(V8)"]), "|", out if kept else "refused by the identifiers")

print("\nPart 2. Verdicts of (V9) at 2 of 3, set 1")
P, rng, B, CALLS = suites.params(suites.suite_of(1), 2, 3), np.random.default_rng(1), 2000, 60000
chi, nom, budget, cuts = P.tilt, P.places[0].nom, -P.off / 2**30, np.array(core.CUT) / 256
twist, scale = np.exp(1j * np.pi * np.arange(256) / 256), np.array([1.0] * 5 + [32.0] * 6)
to_terms = np.cos(np.outer(np.pi * (2 * np.arange(128) + 1) / 256, np.arange(1, 128))) / 128
def spectrum(x): return np.fft.ifft(x * twist, axis=-1)[..., :128] * 256  # values at the roots of X^256 + 1, one of each pair
def adjoint(y): return (np.fft.fft(np.concatenate([y, 0 * y], -1), axis=-1) / twist).real


def check(S, more=0.0, slope=False):
    """KeyCheck on the spectra of shares, as Appendix B of the proof states it: the verdict, or the score with its slope in the power at each root."""
    power = ((scale[None, :, None] * (S.real**2 + S.imag**2)).sum(1) + more) / nom
    mean = power.mean(1)
    g, bound, steps = chi * (power - mean[:, None]), 0, []
    fine = 2 * 112896 * ((g @ to_terms)**2).sum(1) / chi**2 < (4 - 49 * mean)**2
    for i in range(49, 1, -1):
        a, sq = np.abs(g @ to_terms), (g * g).mean(1)
        cut = 2 * np.sqrt(sq / 255) * cuts[i - 2]
        e = (i - 1) * cut + 2 * np.maximum(2 * a - cut[:, None], 0).sum(1)
        fine &= (a.max(1) <= 1 / 8) & (e <= 8)
        r = 4 * (np.cosh(np.minimum(e, 8)) - 1) / (np.minimum(e, 8)**2 * (257 - i))
        bound = bound + (i - 1) * r * sq
        steps.append((i, r[:, None], g))
        g = np.clip(g + r[:, None] * (g * g - sq[:, None]), -50, 50)
    score = 49 * chi * mean + bound - budget
    if not slope:
        return fine & (score <= 0)
    back = 0 * g
    for i, r, g in reversed(steps):
        back = back * (1 + 2 * r * g) + r * g / 64 * (i - 1 - back.sum(1))[:, None]
    return score, bound < 8, chi * (49 / 128 + back - back.mean(1)[:, None]) / nom


squares, mass, lengths = np.array([0, 1, 4, 9, 16]), np.array([1, 2, 2, 2, 2]) / 9, np.ones(1)
one = np.bincount(squares, mass)
for bit in bin(1536)[2:]:  # the exact distribution of the squared length of a second part
    lengths = np.convolve(lengths, lengths)
    lengths = np.convolve(lengths, one) if bit == "1" else lengths
tail = lengths[::-1].cumsum()[::-1]


def pieces(count, bits):
    """Uniform pieces given a second part in the top 2^-bits of squared lengths, by rejection from a tilted draw of the sizes."""
    least = int(np.argmax(tail <= 2.0**-bits))
    tilt = max(0, least / 1536 - 20 / 3) / 34.2
    p, rows = mass * np.exp(tilt * squares), np.zeros((0, 5), np.int64)
    while len(rows) < count:
        n = rng.multinomial(1536, p / p.sum(), 8 * count)
        over = n @ squares - least
        rows = np.concatenate([rows, n[(over >= 0) & (rng.random(len(n)) < np.exp(-tilt * np.maximum(over, 0)))]])
    sizes = (np.arange(1536)[None, :, None] >= rows[:count].cumsum(1)[:, None, :4]).sum(2)
    second = rng.permuted(sizes, axis=1) * rng.choice([-1, 1], sizes.shape)
    return np.concatenate([rng.integers(-4, 5, (count, 1280)), second], 1).reshape(-1, 11, 256).astype(np.int8)


def passes(x, star):
    S, H = spectrum(x.astype(float)), spectrum(star.reshape(11, 256).astype(float))
    return check(2 * S + H) & check(S + 2 * H)  # the shares of party 1 in the sets 12 and 13


def fit(X, refused, rounds):
    """Each round takes the slopes of both scores at the last estimate, and fits the change of the estimate to the verdicts.
    A call passes if both sets pass. The first round reads the set 12 alone."""
    est, G, u = np.zeros((11, 256)), np.empty((2, CALLS, 1665), np.float32), np.eye(1667)[-3]
    for k in range(rounds):
        while True:  # errors of the estimate can push the second score out of range, so it shrinks until the score is tame
            more = 20 / 3 * 1280 + max(0, 32 * (20 / 3 * 1536 - (est**2).sum()))
            if check(spectrum(X[:200].astype(float)) + 2 * spectrum(est), 4 * more, True)[1].mean() > 0.9:
                break
            est *= 0.95
        use, sets = np.ones(CALLS), range(1 + (k > 0))
        for n in range(0, CALLS, B):
            for m in sets:  # the hidden piece has the weight m + 1
                S = (2 - m) * spectrum(X[n:n + B].astype(float)) + (m + 1) * spectrum(est)
                score, tame, H = check(S, (m + 1)**2 * more, True)
                H = np.where(tame[:, None], H, 0)
                use[n:n + B] *= tame
                G[m, n:n + B] = np.concatenate([6400 * (m + 1) * adjoint(H[:, None] * S[:, 5:]).reshape(B, -1),
                                                2e5 * (m + 1)**2 * (H - H.mean(1)[:, None]), np.where(tame, score, 0)[:, None]], 1)

        def loss(u):
            z = [(G[m] @ u[:-2].astype(np.float32)).astype(float) + u[-2 + m] for m in sets]
            a = sum(np.logaddexp(0, x) for x in z) + 1e-300  # minus the logarithm of the chance of a pass
            r = [(use * np.where(refused, -1 / np.expm1(np.minimum(a, 700)), 1) * np.exp(x - np.logaddexp(0, x))).astype(np.float32) for x in z]
            slope = np.concatenate([sum(G[m].T @ r[m] for m in sets), [x.sum() for x in r], [0] * (2 - len(r))])
            return (use * np.where(refused, -np.log(-np.expm1(-a)), a)).mean() + 1e-7 * u[:-3] @ u[:-3], slope / CALLS + 2e-7 * np.append(u[:-3], [0, 0, 0])
        u = minimize(loss, np.eye(1667)[-3] * min(u[-3], 5), jac=True, method="L-BFGS-B", options={"maxiter": 150}).x
        est[5:] = (est[5:] + 100 * u[:1536].reshape(6, 256) / u[-3]).clip(-4.5, 4.5)
    return est[5:].flatten()


def first_part(g, est):
    """Solves A s1 = t - s2 mod q on the 1,300 places whose estimates lie nearest to an integer. The 20 spare rows mend one wrong value."""
    A, s2 = fips.expand_a(65, g.rho), np.rint(est).clip(-4, 4).astype(np.int64)
    cols = [fips.times_a(A, np.eye(1280, dtype=np.int64)[256 * l]) for l in range(5)]
    M = np.stack([core.rotate(c, e) for c in cols for e in range(256)] + [g.images[HIDDEN] - s2], 1)[np.argsort(np.abs(est - s2))[:1300]] % q
    M = np.concatenate([M, np.eye(1300, dtype=np.int64)], 1)
    for c in range(1280):
        p = c + int(np.argmax(M[c:, c] != 0))
        M[[c, p]] = M[[p, c]]
        M[c, c:] = M[c, c:] * pow(int(M[c, c]), -1, q) % q
        M[c + 1:, c:] = (M[c + 1:, c:] - np.outer(M[c + 1:, c], M[c, c:])) % q
    for e in (1, -1) * bool(M[1280:, 1280].any()):
        for j in np.flatnonzero(((M[1280:, 1280:1281] + e * M[1280:, 1281:]) % q == 0).all(0)):
            M[:, 1280] = (M[:, 1280] + e * M[:, 1281 + j]) % q
    s1 = np.zeros(1280, np.int64)
    for c in range(1279, -1, -1):
        s1[c] = (M[c, 1280] - (M[c, c + 1:1280] * s1[c + 1:] % q).sum()) % q
    return core.centred(s1)


def signs_alone(g, s1):
    """Whoever knows a short s1 with A s1 near t signs after a few tries, since it need not hide s1."""
    mu = fips.message_hash(g.pk, b"", b"forged")
    for k in range(40):
        y = core.unpack(fips.shake256(bytes([k])).read(3200), 20) - 2**19 + 1
        w1 = fips.high_bits(core.image(P, g.rho, np.concatenate([y, np.zeros(1536, np.int64)])))
        ctilde = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        c = fips.sample_in_ball(65, ctilde)
        sig = core.combine(g, Record(w1=w1, ctilde=ctilde, c=c), (y + core.times(c, s1)) % q)
        try:
            if sig:
                MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig, b"forged", b"")
                return True
        except InvalidSignature:
            pass
    return False


print("key | calls | seeds behind them | model and reference agree on 100 calls | over 1,500 of 1,536 values right | first part within 4 | party 3 signs alone")
for label in (b"key 1", b"key 2", b"key 3"):
    w = honest.World(label)
    seeds, data = w.make_key(P)
    g, star, known = K.check(data), K.recover(seeds[1], w.description, data).pieces[HIDDEN], K.recover(seeds[3], w.description, data).pieces
    for bits in (8, 12, 16, 20):  # the search grows until a third of 500 trial calls are refused
        x = pieces(500, bits)
        v = passes(x, star)
        if v.mean() <= 2 / 3:
            break
    exact = [all(core.key_check(P, P.places[0], core.share(P, {KNOWN: a.flatten().astype(np.int64), HIDDEN: star}, 1, S)) for S in ((1, 2), (1, 3))) for a in x[:100]]
    X = np.concatenate([pieces(B, bits - 4 * (n % 3)) for n in range(CALLS // B)])  # three lengths, which fix the scale of the fit
    est = fit(X, ~np.concatenate([passes(X[n:n + B], star) for n in range(0, CALLS, B)]), 3)
    s1 = first_part(g, est)
    print(label.decode(), "|", CALLS + 125 * bits - 500, f"| 2^{np.log2(CALLS / 3 * (1 + 2**-4 + 2**-8) * 2**bits):.1f} |", word((v[:100] == exact).all()), "|",
          word((np.rint(est).clip(-4, 4) == star[1280:]).sum() > 1500), "|", word(np.abs(s1).max() <= 4), "|", word(signs_alone(g, s1 + sum(s[:1280] for s in known.values()))))
other = rng.integers(-4, 5, 2816)
est = fit(X, ~np.concatenate([passes(X[n:n + B], other) for n in range(0, CALLS, B)]), 1)
print("control, verdicts on another piece in place of the hidden one: under 300 values are right:", word((np.rint(est).clip(-4, 4) == star[1280:]).sum() < 300))

print("\nPart 3. Verdicts on the range of a padded share of 1,792 values below 2^20 - 3")
share, found, calls = rng.integers(0, 2**20 - 3, 1792), np.full(1792, -1), 0


def refused(places, change):
    global calls
    calls += 1
    return (share[places] ^ change >= 2**20 - 3).any()


def located(places, change):
    if len(places) == 1:
        return [places]
    return [p for half in np.array_split(places, 2) if refused(half, change) for p in located(half, change)]


for low in (0, 3):  # a value leaves the range if its top 18 bits turn to ones and its two low bits are not both zero
    for top in range(2**18):
        left = np.flatnonzero(found < 0) if top == 0 or hit else left
        hit = len(left) and refused(left, top << 2 | low)
        for p in located(left, top << 2 | low) if hit else []:
            found[p] = (2**18 - 1 - top) << 2 | next(x for x in range(4) if not refused(p, top << 2 | x))
print(f"2^{np.log2(calls):.1f} calls give all values:", word((found == share).all()))
