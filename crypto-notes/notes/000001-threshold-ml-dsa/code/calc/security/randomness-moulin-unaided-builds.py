"""Unaided Moulin: honest parties on unequal builds, with and without the hashes of derived values, and a dither that a copy draws afresh (security/randomness-moulin-unaided-graupel.md).

Run: python3 randomness-moulin-unaided-builds.py   (about three minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Real: all messages, pads, tags, MACs, the test and the cover. Ideal: the engine.
The coordinator is the adversary's. It tells no lie here and reads what the honest messages show, so the controls are for this coordinator. Each request and each run of a move spends consents. "The key" means that the adversary signs a message that nobody approved, for the stock verifier.
A view of a secret x under noise is a value c x + e that the adversary forms. The judge asks that it is not small, takes c x off and prints the deviation of e, against 2,419,000 for a uniform value modulo q.
"""
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE
from _shorten import shorten

NO_LW = K.Rule("the pads of the loading read the hash of the Lagrange weights (7.2; 9, step 3)",
               ("batch", 'return Hash("lagrange", pack(lagrange(S, P), P), pack(lagrange(S, q), q))', 'return b""'))
NO_CW = K.Rule("the digest takes in the weights of the conversion (6.3, step 2; 9, step 4)", ("deal", 'run.dg = Hash("weights", run.dg, *', 'Hash("weights", run.dg, *'))
hashed = lambda what, parts: K.Rule("the digest takes in " + what, ("deal", 'run.dg = Hash("weights", run.dg, *', 'run.dg = Hash("weights", run.dg, *%s)\n        Hash("weights", run.dg, *' % parts))
BYTES, USED = hashed("the bytes of the streams", "raw"), hashed("the weights that the party uses", "[(c + 128).astype(np.uint8).tobytes() for c in self.cw]")
NO_IMG = K.Rule("C1 of a batch tests the image (2; 7)", ("batch", " and share.img == image(share.rho, share.t)", ""))
FRESH = K.Rule("a dither reads the digest alone (3.1); here it also reads fresh bytes", ("batch", "dither_streams(run, int(a), dg))", "dither_streams(run, int(a), dg + place.rand(64)))"))
WEIGHT = K.Rule("a flaw: the weight modulo q of the least signer is one too large", ("field", "out.append(num * pow(den, -1, m) % m)", "out.append((num * pow(den, -1, m) + (m == q and i == S[0])) % m)"))
STREAM = K.Rule("a flaw: weight j of the conversion reads stream j + 1", ("deal", 'G("weights", run.sid, pack(sd, P), j)', 'G("weights", run.sid, pack(sd, P), j + 1)'))
SIGNED = K.Rule("a flaw: a byte of a weight is read as a signed byte, which has the same range",
                ("deal", "np.frombuffer(r, np.uint8) for r in raw]).astype(np.int64) - 128", "np.frombuffer(r, np.int8) for r in raw]).astype(np.int64)"))
SIGN = K.Rule("a flaw: the last sign of the challenge is turned", ("fips204", "    return c\n\n\ndef Power2Round", "    c[j] = -c[j]\n    return c\n\n\ndef Power2Round"))
MATRIX = K.Rule("a flaw: the two bytes that name an entry of A change places", ("fips204", "rho + bytes([s, r])", "rho + bytes([r, s])"))
MP = K.framed(b"pay one coin")
sg, fips = WHOLE.signing, WHOLE.fips204


def why(s):
    return "refused by " + ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if not s.places[i].corrupt)


def attempts(g, S, n_a=8):
    """A batch and one request for each attempt. Gives the refusal, or for each attempt the challenge, the sum of the last messages with the public part of the nonce, and the opened w."""
    s = g.open_batch(S, n_a).run(lie=K.onward)
    if not s.passed():
        return why(s), []
    return "", [request(g, S, s.out[0], a) for a in sorted(g.coord.batches[s.out[0]].att)]


def request(g, S, sid, a):
    s = g.open_sign(S, sid, [a], MP).run(until=4)
    mem = s.memory(0)
    at, b = mem["att"][a], mem["b"]
    z = (sum(s.values(4, i, "online-4") for i in S) % P % q).reshape(5, 256) + at["y_pub"][:5]
    return mem["pick"][a][3], z % q, g.coord.build.signing.Unpack(K.unpack(s.got[1][0]["online-1"], 768, P), b.A, at["y_pub"]).reshape(6, 256) * q // 2**14


def judge_views(pairs):
    """pairs holds what shows and the part of it that reads the secret. True if some are views under small noise."""
    close = [K.centred(seen - part, q).std() for seen, part in pairs if K.centred(seen - part, q).std() < q / 20 < K.centred(seen, q).std()]
    return bool(close), "%d of %d attempts" % (len(close), len(pairs)) + (", noise of deviation %d" % round(np.mean(close), -2) if close else "")


def judge_share(g, i):
    return g[i].shares[g.name].sq.reshape(5, 256)


# ---- A Lagrange weight

def grouped(T, N, corrupt, builds, lead):
    g = K.Group(WHOLE, "builds", T, N, corrupt)
    g.keygen()
    for i, b in builds.items():
        g[i].build = b
    g.coord.build = lead
    return g


def weight_view(first, others, corrupt=()):
    """Three signers. The sum of the responses holds c times the stored share of party 1. A cheater runs the build of party 1, whose hash it needs."""
    g = grouped(3, 4, corrupt, {i: first if i == 1 or i in corrupt else others for i in (1, 2, 3)}, WHOLE)
    refused, seen = attempts(g, [1, 2, 3])
    return judge_views([(z, fips.polymul(c, judge_share(g, 1))) for c, z, _ in seen]) if seen else (False, refused)


def solve_9(rows, right):
    """x with rows x = right modulo 9, or None if no 256 rows are independent modulo 3."""
    M = np.concatenate([rows, right], axis=1) % 9
    for k in range(256):
        good = np.flatnonzero(M[k:, k] % 3)
        if not len(good):
            return None
        M[[k, k + good[0]]] = M[[k + good[0], k]]
        M[k] = M[k] * pow(int(M[k, k]), -1, 9) % 9
        f = M[:, k].copy()
        f[k] = 0
        M = (M - f[:, None] * M[k]) % 9
    return M[:256, 256:]


def weight_key(first, corrupt=(3, 6)):
    """Signers 1, 3 and 6 of 3 of 6. The weight of party 1 is 9/5, so its share is 5/9 of s1 less the weighted shares of the others, and the sum shows c s1 modulo 9.
    The two cheaters run the build of party 1, whose hash they need."""
    S = [1, 3, 6]
    g = grouped(3, 6, corrupt, {i: first if i == 1 or i in corrupt else WHOLE for i in S}, WHOLE)
    refused, seen = attempts(g, S)
    known = sum(w * g[j].shares[g.name].sq % q for j, w in zip(S, K.lagrange(S, q)) if j in corrupt) % q
    rows, right, ninth = [], [], np.arange(9) * 5 * pow(9, -1, q) % q
    for c, z, _ in seen:
        v = (z + fips.polymul(c, known.reshape(5, 256) * 5 * pow(9, -1, q) % q)) % q
        gap = np.abs(K.centred(v[..., None] - ninth, q))
        if gap.min(axis=-1).std() < q / 80:
            rows.append(np.stack([K.stock.zmul(c, e) for e in np.eye(256, dtype=np.int64)], axis=1))
            right.append(gap.argmin(axis=-1).T)
            s1 = solve_9(np.concatenate(rows), np.concatenate(right))
            if s1 is not None:
                return K.judge_key(g.pk, K.centred(s1.T, 9)), "accepted attempts used: %d" % len(rows)
    return False, refused or "the sums hold no share"


# ---- The weights of the conversion

def equations(g, new, n, name, flaw):
    """Xi less <cw, dq> is <cw, wm> + wb. The lists of the new parties give <cw', wm> + wb at 0, and wm is s1 - dq."""
    rows, right = [], []
    for p in g.places + new.places:
        p.rand = K.Source("%s/%d/%d" % (name, p.i, p.for_keygen))
    for _ in range(n):
        s = g.open_reshare([1, 2], new).run(until=17)
        if s.aborts:
            return why(s)
        mem = s.memory(0)
        cw, dq, sd = mem["deal"].cw, mem["dq"], K.unpack(s.got[12][0]["seed/y"], 12, P)
        last = np.frombuffer(WHOLE.encoding.G("weights", mem["run"].sid, K.pack(sd, P), 21).read(1280), np.uint8)[None].astype(np.int64) - 128
        other = np.concatenate([cw[1:], last]) if flaw is STREAM else np.where(cw < 0, cw + 128, cw - 128)
        at_zero = sum(w * s.values(17, 128 + j, "c11/points", q) for j, w in zip((1, 2), K.lagrange([1, 2], q))) % q
        rows.append(other - cw)
        right.append((at_zero - K.centred(K.unpack(s.got[15][0]["convert/y"], 21, P), P) + other @ dq) % q)
    return rows, right


def weights_key(flaw, *dropped):
    """Nobody is corrupt. All new parties run the flawed build, so each run of the move fails at C11, after the lists have left."""
    g, new = K.Group(K.build(*dropped), "weights", 2, 3), K.Group(K.build(flaw, *dropped), "weights/new", 2, 3, order=1)
    g.keygen()
    parts = K.each([lambda k=k: equations(g, new, 16, "part %d" % k, flaw) for k in range(4)])
    if isinstance(parts[0], str):
        return False, parts[0]
    rows, right = (sum((p[k] for p in parts), []) for k in (0, 1))
    s1 = K.judge_secret(g)[:1280]
    exact = sum(int(((r @ K.centred(s1, P) - y) % q == 0).sum()) for r, y in zip(rows, right))
    got, _ = K.stock.solve(np.concatenate(rows[:61]), np.concatenate(right[:61]))
    return K.judge_key(g.pk, got), "%d of %d equations of %d runs are exact, and 61 runs give the key" % (exact, 21 * len(rows), len(rows))


# ---- The challenge and the matrix

def challenge():
    """Three honest signers, of which party 1 forms another c from the same hash, so the check on v fails. The judge takes each signer's own product off the last sum, which would leave the nonce if the sum had opened."""
    g = grouped(3, 4, (), {1: K.build(SIGN)}, WHOLE)
    sid, live = g.batch([1, 2, 3], 8)
    seen = []
    for a in live:
        s = g.open_sign([1, 2, 3], sid, [a], MP).run(until=4)
        z = sum(s.values(4, i, "online-4") for i in (1, 2, 3)) % P % q + s.memory(0)["att"][a]["y_pub"][:5].ravel()
        seen.append((z.reshape(5, 256), sum(fips.polymul(m["pick"][a][3], m["b"].s1) for m in (K.judge_memory(s, i) for i in (1, 2, 3)))))
    return judge_views(seen)


def matrix(first, second):
    """Signers move to a build that expands another matrix A'. If both do, A' z - w - c t is c (t' - t) under noise, for t' = A' s1 + s2."""
    g = grouped(2, 3, (), {1: first, 2: second}, first)
    refused, seen = attempts(g, [1, 2])
    A, s = first.signing.matrix(g.public.rho), K.centred(K.judge_secret(g)[:2816], P).reshape(11, 256)
    return judge_views([(fips.matvec(A.hat, z) - w - fips.polymul(c, g.public.t), fips.polymul(c, A.abar(s % q) - g.public.t)) for c, z, w in seen]) if seen else (False, refused)


def times(a, b):
    f = np.append(np.convolve(np.asarray(a, dtype=object), np.asarray(b, dtype=object)), 0)
    return f[:len(a)] - f[len(a):]


def bezout(f, g):
    """Short (F, G) with f G - g F = 1 in Z[X]/(X^n + 1), by field norms and rounding, or None."""
    n = len(f)
    if n == 1:
        return (np.array([(f[0] * pow(f[0], -1, g[0]) - 1) // g[0]], dtype=object), np.array([pow(f[0], -1, g[0])], dtype=object)) if math.gcd(f[0], g[0]) == 1 else None
    flip = lambda a: a * np.resize([1, -1], n)
    low = bezout(times(f, flip(f))[::2], times(g, flip(g))[::2])
    if low is None:
        return None
    F, G = (times(np.stack([x, 0 * x], axis=1).ravel(), flip(y)) for x, y in zip(low, (g, f)))
    return shorten(F, G, f, g, times)


def second_sample(sigma, step, most):
    """In the clear, at narrower noise: views b_j = c_j t' + e_j modulo q. The values c_0 b_j - c_j b_0 = c_0 e_j - c_j e_0 hold over the integers, and least squares on them brings e_0 near.
    With c_0 G - c_1 F = 1 this brings t' near, so that least squares on b_j itself applies. Then t - t' = (A - A') s1, and the search ends when this s1 is short."""
    rng, twist = np.random.default_rng(sigma), np.exp(1j * np.pi * np.arange(256) / 256)
    key, other = K.stock.Key(rng), K.stock.expand_a(bytes(32))
    t = fips.NTT(K.stock.apply(other, key.s1) + key.s2)
    ring = lambda x, y: fips.INTT(fips.NTT(x) * fips.NTT(y) % q)

    def draw(n):
        c = np.stack([fips.SampleInBall(rng.bytes(48)) for _ in range(n)])
        return c, (fips.INTT(fips.NTT(c)[:, None] * t % q) + np.rint(rng.normal(0, sigma, (n, 6, 256))).astype(np.int64)) % q

    def sums(c, d):
        ch = np.fft.fft(c * twist)
        return (ch.conj()[:, None] * np.fft.fft(d * twist)).sum(axis=0), (abs(ch)**2).sum(axis=0)
    fit = lambda top, bottom: np.rint((np.fft.ifft(top / bottom) / twist).real).astype(np.int64)      # x with c_j x near d_j
    c, b = draw(16)
    i, j, (F, G) = next((i, j, x) for i in range(16) for j in range(i) if (x := bezout(c[i].astype(object), c[j].astype(object))))
    clean = lambda k: b[k] + fit(*sums(c, K.centred(ring(c[k], b) - ring(c[:, None], b[k]), q)))
    near, top, bottom, n = (ring(G.astype(np.int64), clean(i)) - ring(F.astype(np.int64), clean(j))) % q, 0, 0, 0
    left = np.stack([K.stock.solve((key.A - other)[:5, :, k] % q, np.eye(5, dtype=np.int64)[r])[0] for k in range(256) for r in range(5)]).reshape(256, 5, 5)
    while True:
        more = sums(c, K.centred(b - ring(c[:, None], near), q))
        top, bottom, n = top + more[0], bottom + more[1], n + len(c)
        gap = (fips.NTT(key.t) - fips.NTT(near + fit(top, bottom))) % q
        s1 = K.centred(fips.INTT((left.transpose(2, 1, 0) * gap[None, :5] % q).sum(axis=1) % q), q)
        if np.abs(s1).max() <= 4 or n >= most:
            return n, K.judge_key(key.pk, s1)
        c, b = draw(step)


# ---- A dither drawn afresh

def dithers(first, copied):
    """Parties 2 and 3 are corrupt. Party 1 is copied before the reply to the last echo of the final check, and each copy loads and signs one message on the same attempt, on a consent of its own.
    On accepted runs w - A z + c t is y' + c s2. If the nonce stays and the dither is new, two runs have other challenges and differ by (c - c') s2 and the dithers."""
    g = grouped(3, 3, {2, 3}, {1: first}, WHOLE)
    S, s2 = [1, 2, 3], K.centred(K.judge_secret(g)[1280:2816], P).reshape(6, 256)
    A = sg.matrix(g.public.rho)

    def again(k):
        g[1].rand = K.Source("copy %d" % k)
        sid = (s if copied else g.open_batch(S)).run().out[0]
        c, z, w = request(g, S, sid, min(g.coord.batches[sid].att))
        return c, K.centred(w - fips.matvec(A.hat, z) + fips.polymul(c, g.public.t), q)
    s = g.open_batch(S).run(until=16)
    with K.Copy((), again) as copy:
        seen = [x for x in (copy.resume(k) for k in range(12 if copied else 6)) if x[1].std() < q / 20]
    noise = np.mean([(y - seen[0][1] - K.stock.zmul(c - seen[0][0], s2)).std() / math.sqrt(2) for c, y in seen[1:]])
    many = len({c.tobytes() for c, _ in seen})
    return bool(many > 1 and noise < 3000), "%d challenges on %d accepted runs, noise of deviation %d" % (many, len(seen), round(noise, -1))


def main():
    KEY, VIEW = ("the key", "no key"), ("a view of the secret", "no view")
    weight, fresh, MANY = K.build(WEIGHT), K.build(FRESH), ("one nonce under many challenges", "no such nonce")
    K.table([("event", "a wrong weight at party 1, two cheaters, all rules", lambda: weight_key(weight), KEY),
             ("control", "the true weight", lambda: weight_key(WHOLE), KEY),
             ("event", "a wrong weight at party 1, nobody corrupt, no hash of the weights: its share", lambda: weight_view(K.build(WEIGHT, NO_LW), K.build(NO_LW)), VIEW),
             ("control", "all rules", lambda: weight_view(weight, WHOLE), VIEW),
             ("control", "all rules, one cheater and one true build", lambda: weight_view(weight, WHOLE, {3}), VIEW),
             ("event", "limit: all builds share the flaw, all rules", lambda: weight_view(weight, weight), VIEW),
             ("control", "another challenge at party 1, all rules: the check on v fails, so the cover stays", challenge, VIEW),
             ("event", "another matrix at both signers, no test on the image: t' - t", lambda: matrix(K.build(MATRIX, NO_IMG), K.build(MATRIX, NO_IMG)), VIEW),
             ("control", "the true matrix, no test", lambda: matrix(K.build(NO_IMG), K.build(NO_IMG)), VIEW),
             ("control", "another matrix at both, all rules", lambda: matrix(K.build(MATRIX), K.build(MATRIX)), VIEW),
             ("event", "fresh dithers, copies of party 1 beside two cheaters", lambda: dithers(fresh, True), MANY),
             ("control", "dithers on the digest", lambda: dithers(WHOLE, True), MANY),
             ("control", "fresh dithers, new batches in place of copies", lambda: dithers(fresh, False), MANY)])
    for kind, text, *how in (("event", "weights of the conversion from other streams at the new parties, no hash of them", STREAM, NO_CW), ("control", "all rules", STREAM),
                             ("event", "the same bytes are read as other weights, and the hash takes the bytes", SIGNED, BYTES), ("control", "the hash takes the weights that are used", SIGNED, USED)):
        result = weights_key(*how)
        K.table([(kind, text, lambda: result, KEY)])
    sizes = ((16, 16, 10**6), (64, 256, 10**6), (128, 1024, 10**6), (128, 1024, 4096))
    for (sigma, _, most), (n, good) in zip(sizes, K.each([lambda x=x: second_sample(*x) for x in sizes])):
        K.table([("control" if most < sigma**2 else "event", "views of t' in the clear, noise of deviation %d" % sigma, lambda: (good, "after %d views, %.2f times the variance" % (n, n / sigma**2)), KEY)])
    print("rule: the error is deviation / (7 root n) and must reach 0.143, so the count is the variance, 2^%.0f at the deviation 17,500" % math.log2(17500**2))


main()
