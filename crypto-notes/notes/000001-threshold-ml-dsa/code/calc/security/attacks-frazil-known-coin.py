"""Frazil with a known coin: a birthday search on one list gives a forgery (proofs/frazil.md, limit 2).

Run:  python3 attacks-frazil-known-coin.py   (about five minutes on four cores)

Left out: a hidden coin. The coordinator may report any commitment w*, and with the coin it knows the challenge that each w* will give on the approved message.
It hashes messages that nobody approved with the true commitment, and tries values of w* until the two challenges agree. If the list passes, the response signs the other message.
The play runs on the parties of ../variants/_moulin_tables_points.py, whose batches are ideal: three signers of four beside one cheater, panels of three, rows 3 and 2. Keys, nonces and responses have full size.
The challenge reads only the first bits of its hash, so that the search ends, and the verifier below is FIPS 204 with this one change. At full length it agrees with the stock verifier.
A list that passes gives no forgery if the hints exceed the format. In the control the coin is hidden, and the coordinator takes its hidden piece as zero.
A search over k lists (proofs/lower-bounds/open-sessions.md) must add k responses. The last part measures on values how often such a sum meets the format.
"""
from math import comb, erf

from _frazil_values import *

TABLES = importlib.import_module("_moulin_tables")
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_tables_points")).items() if not k.startswith("_")})
bad, KEY, WHOLE, BITS = [], Key(np.random.default_rng(83)), TABLES.challenge, [384]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def cut(ct): return int.from_bytes(ct[:4], "big") >> 32 - BITS[0]
def ball(ct): return sample_in_ball(ct if BITS[0] == 384 else H("cut", cut(ct)))
def code(w1): return (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()


def short_challenge(mu, w14):
    w1, ct, _, _ = WHOLE(mu, w14)
    c = ball(ct)
    return w1, ct, c, times(c, np.concatenate([c[:1], -c[:0:-1]]))[:128]


TABLES.challenge = short_challenge


def verify(msg, sig):
    """ML-DSA.Verify with an empty context, on the challenge of ball()."""
    bits = np.unpackbits(np.frombuffer(sig[48:3248], np.uint8), bitorder="little").reshape(1280, 20)
    z, h, at = 2 ** 19 - bits @ (1 << np.arange(20)), np.zeros(1536, bool), 0
    for i, end in enumerate(sig[-6:]):
        places = list(sig[3248 + at:3248 + end])
        if end < at or end > 55 or places != sorted(set(places)):
            return False
        h[[256 * i + j for j in places]], at = True, end
    high, low = decompose((KEY.A.times(z) - times_q(ball(sig[:48]), KEY.t1 << 13)) % Q)
    w1 = np.where(h, (high + np.where(low > 0, 1, -1)) % 16, high)
    return not any(sig[3248 + at:-6]) and abs(z).max() < 2 ** 19 - 196 and hashlib.shake_256(message_representative(KEY.pk, msg) + code(w1)).digest(48) == sig[:48]


def encode(z, w1, ct):
    hints = decompose((KEY.A.times(z) - times_q(ball(ct), KEY.t1 << 13)) % Q)[0] != w1
    return encode_signature(ct, z, hints) if hints.sum() <= 55 and abs(z).max() < 2 ** 19 - 196 else None


class Open(Party):
    def ksrc(s, label, owner=None): return kval("public", label) if label[0] == "kappa" and "hidden coin" in s.W.drop else super().ksrc(label, owner)


def group(form, seed, drop):
    W = World(form, 4, 1, 3, {1}, seed, drop, KEY)
    for p in W.p.values():
        p.__class__ = Open
        p.approved.add(b"approved")
    return W, Coordinator(W)


def search(a):
    """One attempt and one list. Gives the picks on the approved message, whether the list passed, and whether the forgery verifies."""
    form, BITS[0], hashes, seed, drop = a
    W, c = group(form, seed, drop)
    S_, x, coin = (1, 2, 3), W.new("attempt"), W.new("coin")
    k, held = W.new("kit") if form == 3 else None, c.add(x, {j: p.commit(x) for j, p in W.p.items()})
    kappa = [kval("public", ("kappa", coin, i)) if drop else W.p[1].own(("kappa", coin, i)) for i in (0, 1)]
    o = int(np.argmin(KEY.off.scores(held["w"])))
    w1, start, targets = WHOLE(b"", KEY.off.moved(held["w"], o))[0], hashlib.shake_256(hashlib.shake_256(KEY.pk).digest(64) + b"\0\0"), {}
    tail = code(w1)
    for t in range(2 ** hashes):
        mu = start.copy()
        mu.update(b"never %d" % t)
        targets[cut(hashlib.shake_256(mu.digest(64) + tail).digest(4))] = t
    mu, picks = message_representative(KEY.pk, b"approved"), 0
    while True:
        picks += 1
        w = (held["w"] + picks * (np.arange(1536) == 0)) % 2 ** 14
        got = KEY.pick(mu, w, H(kappa, H("list", S_, mu, coin, [(H(x, w.tolist()), k)]), 0))
        if got and cut(got[2]) in targets:
            break
    c.held[x] = dict(held, w=w)
    [p.take(x, w) for p in W.p.values()]
    R = c.start(S_, b"approved", [(x, k)], coin)
    if not (c.step(R, 1) and (form == 2 or c.step(R, 0)) and c.open(R, 0)):
        return picks, 0, 0
    msg = b"never %d" % targets[cut(got[2])]
    sig = encode(R["z"][0] - c.pick(R, 0)[0] + KEY.off.vector(o), w1, hashlib.shake_256(message_representative(KEY.pk, msg) + tail).digest(48))
    return picks, 1, int(bool(sig) and verify(msg, sig))


def stock(msg, sig):
    try:
        return KEY.verifier.verify(sig, msg) is None
    except InvalidSignature:
        return False


def agrees(form):
    """At full length, under both verifiers: honest signatures, and the same with another message, a bit of z or of a hint changed, two hints swapped, a spare byte set, or a false count of hints."""
    BITS[0], (W, c), pool, same = 384, group(form, 9, ()), [], []
    for _ in range(3):
        sig, _, pool = c.sign((1, 2, 3), b"approved", pool, 3)[:3]
        put = lambda at, x: (b"approved", sig[:at] + bytes(x) + sig[at + len(x):])
        for m, s in ((b"approved", sig), (b"other", sig), put(99, [sig[99] ^ 1]), put(3248, [sig[3248] ^ 1]), put(3248, sig[3249:3247:-1]), put(3302, [1]), put(3308, [56])):
            same.append((stock(m, s), verify(m, s)))
    return sum(a == b for a, b in same), sum(a for a, _ in same)


def wide():
    """A response with one entry at the bound on z or just under it, on a nonce chosen with the key. Gives both verdicts of both verifiers."""
    BITS[0], rng, mu, out = 384, np.random.default_rng(3), message_representative(KEY.pk, b"edge"), {}
    while len(out) < 2:
        y = rng.integers(-2 ** 18, 2 ** 18, 1280)
        y[0] = 2 ** 19 - 196 + rng.integers(-20, 20)
        w1, ct, c, _ = WHOLE(mu, rd(KEY.A.times(y % Q)))
        z = y + times(c, KEY.s[:1280])
        hints = decompose((KEY.A.times(z) - times_q(c, KEY.t1 << 13)) % Q)[0] != w1
        if hints.sum() <= 55 and z[0] - 2 ** 19 + 196 in (-1, 0):
            out[int(z[0])] = stock(b"edge", encode_signature(ct, z, hints)), verify(b"edge", encode_signature(ct, z, hints))
    return [out[k] for k in sorted(out)]


def sums(a):
    """On values: of 150 sums of k responses under the best of 2^13 offsets, those with at most 55 hints and z in its bound."""
    (N, f, C), k = a
    rng, dev, low, fit = np.random.default_rng([N, k]), deviations(C, N, f), centre((KEY.t - (KEY.t1 << 13)) % Q, Q), 0
    for _ in range(150):
        w = rng.integers(0, Q, 1536)
        w = (w + KEY.off.product(int(np.argmin(KEY.off.scores(rd(w)))))) % Q
        z = np.rint(sum(np.concatenate([C.d1 * x[:1280], C.d2 * x[1280:]]) + dev[rng.integers(N)] * rng.normal(size=2816) for x in (C.nonce(rng) for _ in range(k)))).astype(np.int64)
        hints = decompose((w - z[1280:] + times(sample_in_ball(rng.bytes(48)), low)) % Q)[0] != decompose(w)[0]
        fit += bool(hints.sum() <= 55 and abs(z[:1280]).max() < 2 ** 19 - 196)
    return fit


same = spread(agrees, (3, 2))
check("at full length the two verifiers agree on %d and %d of 21 strings, of which %d and %d are valid, and on z under and at its bound" % tuple(x for y in zip(*same) for x in y), same == [(21, 3)] * 2 and wide() == [(True, True), (False, False)])
print("A known coin, a challenge on b bits and 2^h hashes of other messages: mean picks until a match, against 2^(b - h); lists that pass; forgeries that verify | hidden coin")
for form, name in ((3, "three rounds"), (2, "two rounds")):
    for bits, hashes, runs in ((20, 10, 16), (24, 17, 24), (28, 21, 12)):
        a, b = (np.array(spread(search, [(form, bits, hashes, [form, bits, i, n], drop) for i in range(n)])) for drop, n in ((("hidden coin",), runs), ((), 8)))
        check(f"{name}, b = {bits}, h = {hashes}: {a[:, 0].mean():.0f} against {2 ** (bits - hashes)}; {a[:, 1].sum()} of {runs}; {a[:, 2].sum()} | {b[:, 1].sum()} of 8 pass, {b[:, 2].sum()} forgeries",
              .5 < a[:, 0].mean() / 2 ** (bits - hashes) < 2 and a[:, 2].sum() >= 0.7 * a[:, 1].sum() > 0 and b[:, 1].sum() > 0 == b[:, 2].sum())
space = log2(comb(256, 49)) + 49
print(f"     There are 2^{space:.1f} challenges, so picks times hashed messages must reach this. A pick takes 3 + 1/0.69 calls of hashes, since 0.69 of the challenges are admitted, and a message two. "
      f"At the pass rate of 0.58 in three rounds (Table 1) a forgery on one list takes about 2^{(space + log2(2 * (3 + 1 / .69))) / 2 + 1 - log2(.58):.0f} calls (computed).")
rows = (4, 1, Consts(3, 1, 2, 3, 4, 11)), (25, 8, Consts(3, 8, 12, 17, 1081575))
got = spread(sums, [(r, k) for r in rows for k in (1, 3, 7, 15)])
for name, part in (("3 of 4", got[:4]), ("17 of 25", got[4:])):
    check(f"{name}, sums of 1, 3, 7 and 15 responses that meet the format, of 150: {part}", part[0] > 130 and part[1] < 30 and part[2] == part[3] == 0)
N, f, C = rows[0]
inside = lambda k: sum(log2(erf((2 ** 19 - 196) / sqrt(2 * k * (C.var * C.d1 ** 2 + d * d)))) for d in deviations(C, N, f)[0, :1280])
print(f"     At 3 of 4 the tree search on three lists takes 2^97 steps (Table 1 of proofs/lower-bounds/open-sessions.md), and with the chance that three lists pass and their sum meets the format it forges in about 2^{97 - log2(got[1] / 150 * .58 ** 3):.0f} (estimated). On 7 and 15 lists z alone meets its bound once in 2^{-inside(7):.0f} and 2^{-inside(15):.0f} (computed).")
sys.exit(1 if bad else 0)
