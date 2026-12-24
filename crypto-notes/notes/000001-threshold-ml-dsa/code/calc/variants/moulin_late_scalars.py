"""Unaided Moulin under late approval: the key from one response for each nonce, once an attempt can meet more than one request (proofs/moulin-unaided.md, Tables A and C).

Run:  python3 moulin_late_scalars.py   (about eight minutes)

Signer, coordinator and the real and ideal parts are those of moulin_late_inputs.py. Party 1 is honest and has the setting 4, parties 2 and 3 are corrupt, and all of t is public (specs/moulin-signing.md, section 3.3).
Rounds 1 to 3 need no consent. In each batch of 32 attempts, 16 requests on other messages hold the attempts 16 to 31, each beside a least attempt of its own, so that no two requests share a name.
The scalar v is linear in u under one mask E + r, so these requests and a last one show 16 sums on u for each attempt. Their masked checks show the reply that cancels the cover,
so the last request, which has a consent, opens its 16 responses, accepted or rejected. Then u is a known linear form in the key, but for the dither of the honest party.
After 32 batches least squares give s2 up to a few coefficients, the sixth row of A mends these, and t gives s1.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _fips204 import intt, ntt
from _moulin_late_lead import *
from _moulin_pick import centre, solve

BATCHES, TOP, GRID, ERASED = 32, list(range(16, 32)), 15, 200
TURN = np.exp(1j * np.pi * np.arange(256) / 256)
roots = lambda f: 256 * np.fft.ifft(f * TURN)      # the values at the 256 roots of X^256 + 1
back = lambda v: (np.fft.fft(v) / 256 / TURN).real
public_t = lambda K: (K.A.times(K.s1) + K.s[1280:]) % Q      # the public key with its low bits
seen = []


def request(C, B, attempts, msg, told=None):
    """Rounds 1 to 3. The reply to round 2 is the value told, or the true sum. Gives, by attempt, the sum W, the pick, the scalar, the reply less the scalar and the masked check."""
    C.rid += 1
    R, K = dict(B=B, rid=C.rid), B["K"]
    W = C.sums(R, "one", sid=B["sid"], attempts=attempts, msg=msg)
    if not W:
        return None
    R["on"] = [(a, K.chosen(K.mu(msg), w.tobytes())) for a, w in zip(attempts, W)]
    v = C.sums(R, "two", W=W)
    d = C.sums(R, "three", v=v if told is None else [np.array([told], np.int64)] * len(v))
    return R | dict(at={a: dict(W=w, c=x["c"], v=int(y[0]), e=0 if told is None else (told - int(y[0])) % P, d=z) for (a, x), w, y, z in zip(R["on"], W, v, d, strict=True)})


def uncover(rows):
    """The masked check is -e D + Dc (b - 1) - phi, and b reads only the reply and the cell. The first and the last row share a reply, which gives D. The window admits 8 or 9 of 15 replies on a grid, so the more frequent value is -phi."""
    D = mul((rows[0]["d"] - rows[GRID]["d"]) % P, pow(rows[GRID]["e"] - rows[0]["e"], -1, P), P)
    values = [tuple((r["d"] + mul(r["e"], D, P)) % P) for r in rows[:GRID]]
    return np.array(max(values, key=values.count), np.int64)


def dither(C, B, j, a):
    """What the cheater j added to its share of the nonce in Lift, from its own share and its own key."""
    K, x = B["K"], B["E"].part[j]["attempts"][a]["x"]
    y, w = K.lift(x, gen(C.p[j].batches[B["sid"]]["key"], "dither", a), ROW)
    whole = np.r_[y, K.unpack(w) * (Q / 2**14) - K.A.times(y)]
    return (whole - mul((P - 1) // (2 * Q * K.scales(ROW)), x, P) * (Q / P) + Q / 2) % Q - Q / 2


def equations(C, B, t, a, z, last, rows):
    """Sixteen noisy equations on the key. With both parts of the response less the dithers of the cheaters, u + 2 c Gamma is the sum of 2 g^2 z_i s_i^*. Gamma_0 stands at its mean, and its other terms are small beside the honest dither."""
    K, c = B["K"], last["c"]
    g = K.scales(ROW)
    whole = np.r_[z, K.unpack(last["W"]) * (Q / 2**14) - K.A.times(z) + K.times(c, t)]
    whole = (whole - sum(dither(C, B, j, a) for j in C.bad) + Q / 2) % Q - Q / 2
    basis, tri = np.linalg.qr(np.array([r["c"] - c for r in rows], float).T)      # an orthonormal basis keeps the noise of the equations apart
    on_u = np.linalg.solve(tri.T, centre(np.array([r["v"] - last["v"] for r in rows]), P) / -12)      # the differences stay far under P/2
    left = back(roots(basis.T).conj()[:, None] * roots((2.0 * g * g * whole).reshape(11, 256)))
    return left.reshape(len(rows), -1), on_u + basis.T @ c * (2 * (g * g).sum() * 20 / 3)


def eliminate(M, b):
    """The solution of M x = b modulo q, or None."""
    A = np.c_[M, b] % Q
    for c in range(M.shape[1]):
        r = c + int(np.argmax(A[c:, c] != 0))
        A[[c, r]] = A[[r, c]]
        A[c] = A[c] * pow(int(A[c, c]), -1, Q) % Q
        A = np.where(np.arange(len(A))[:, None] == c, A, (A - A[:, c:c + 1] * A[c] % Q) % Q)
    return None if A[M.shape[1]:, -1].any() else A[:M.shape[1], -1]


def from_guess(K, t, guess):
    """s1 from real estimates of s2: t - s2 lies in the image of A, which fixes the coefficients that are least sure."""
    s2, a = np.clip(np.rint(guess), -4, 4).astype(np.int64), ntt(K.a)
    h = np.array([list(solve(a[:5, :, k].T, (-a[5, :, k] % Q)[:, None], Q)[:, 0]) + [1] for k in range(256)]).T      # h A = 0 at each root
    unsure = np.argsort(-np.abs(guess - s2), kind="stable")[:ERASED]
    unit = ntt(np.eye(256, dtype=np.int64))
    mend = eliminate(np.array([h[i // 256] * unit[i % 256] % Q for i in unsure]).T, (h * ntt((t - s2).reshape(6, 256)) % Q).sum(0) % Q)
    if mend is None:
        return None
    s2[unsure] += centre(mend, Q)
    rest = ntt((t - s2).reshape(6, 256))
    return intt(np.array([solve(a[:5, :, k], rest[:5, k:k + 1], Q)[:, 0] for k in range(256)]).T).ravel()


def play(W, key):
    C, K = Lead(W), KEYS[key]
    t, gram, side, true, rejected = public_t(K), 0, 0, 0, 0
    for n in range(BATCHES):
        B, msg = C.batch(32, K=key), MSG + b" %d" % n
        asked = [request(C, B, [k] + TOP, OTHER + b" %d %d" % (n, k), k % GRID * P // GRID) for k in range(16)]
        if None in asked:
            return False
        R = request(C, B, TOP, msg)
        C.approve(B, msg)
        out = C.four(R, [uncover([r["at"][a] for r in asked]) for a in TOP])
        got = [equations(C, B, t, a, z, R["at"][a], [r["at"][a] for r in asked]) for a, _, z in out]
        left, right = (np.concatenate(x) for x in zip(*got))
        gram, side = gram + left.T @ left, side + left.T @ right
        true += sum(bool((z == C.true(B, a, x)).all()) for a, x, z in out)      # the judge counts
        rejected += sum(not B["E"].bit(a, x) for a, x, _ in out)
        for j in C.bad:
            C.p[j].batches, C.p[j].R = {}, {}
    guess = np.linalg.solve(gram, side)[1280:]
    found = from_guess(K, t, guess)
    # The judge.
    off = guess - K.s[1280:]
    seen.append((true, rejected, off.std(), int((np.abs(off) > .5).sum())))
    return found is not None and (found == K.s1 % Q).all()


if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])

    for key, (rule, text) in enumerate((("not spent", "the test on spent attempts"), ("spent before round 1", "the spending of attempts before round 1"))):
        kept, gone = World(key), World(key, [rule])
        under, found = play(kept, key), play(gone, key)
        check("without %s: the key, from %d batches, %d requests with no consent and %d with a consent" % (text, BATCHES, 16 * BATCHES, BATCHES), found)
        print("     %d true responses showed, %d of them rejected ones; the estimate of s2 has the deviation %.2f, and %d of its 1,536 coefficients round to a false value" % seen[-1])
        check("each response of the last requests showed, and no step refused, so no request ended before the last round 4 of its batch", seen[-1][0] == 16 * BATCHES and not gone.refused)
        check("control: under all rules the test on spent attempts refuses the second request, and so each later one on these attempts", not under and kept.refused == [(1, "one", "not spent")] * 15)
    sys.exit(bool(bad))
