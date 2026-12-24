"""One block per session: the key from one block, once an attempt can meet more than one request (proofs/block-sessions.md, Tables 8 and 11).

Run:  python3 block_centred_scalars.py   (about six minutes)

Signer, coordinator and the real and ideal parts are those of block_centred_inputs.py, but the block has all 238 attempts, none of them void. Party 1 is honest, party 2 is corrupt, and all of t is public (specs/moulin-signing.md, section 3.3).
The move is that of moulin_late_scalars.py. 48 requests on other messages hold the attempts 48 to 237, each beside a least attempt of its own, so that no two requests share a name, and none reaches round 4.
The scalar v is linear in u under one mask E + r, so these requests and a last one show 48 sums on u for each attempt. Their masked checks show the reply that cancels the cover, so the last request opens its 190 responses, accepted or rejected.
Then u is a known linear form in the key, but for the dither of the honest party. Least squares give s2 up to a few coefficients, the sixth row of A mends these, and t gives s1.
Under late approval only the last request needs a consent. With the consent before round 1 each request needs one.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from block_centred_inputs import KEYS, MSG, OTHER, FILE, Lead, P, Q, World, centre, gen, mul, np
from moulin_late_scalars import GRID, back, from_guess, public_t, roots, uncover

NA, LOW = 238, 48
TOP, RULED = list(range(LOW, NA)), dict(head=None, u=None, k=None, columns=None, test="before")
seen = []


def request(C, B, attempts, msg, word, told=None):
    """Rounds 1 to 3. The reply to round 2 is the value told, or the true sum. Gives, by attempt, the sum W, the challenge, the scalar, the reply less the scalar and the masked check."""
    word and C.approve(B, msg)
    R = C.one(B, attempts, msg)
    if not R:
        return None
    v = C.sums(R, "two", W=R["W"])
    R["on"] = [(a, B["K"].chosen(R["mu"], w.tobytes(), B["file"], **RULED)) for a, w in zip(attempts, R["W"])]
    d = C.sums(R, "three", v=v if told is None else [np.array([told], np.int64)] * len(v))
    at = {a: dict(W=w, c=x["c"], v=int(y[0]), e=0 if told is None else (told - int(y[0])) % P, d=z) for (a, x), w, y, z in zip(R["on"], R["W"], v, d, strict=True)}
    if told is None:
        return R | dict(at=at)
    for j in C.bad:
        C.p[j].R.clear()
    return dict(at=at)


def dither(C, B, j, a):
    """What the cheater j added to its share of the nonce in Lift, from its own share and its own coins."""
    K, x, mine = B["K"], B["E"].part[j]["attempts"][a]["x"], C.p[j].batches[B["sid"]]
    y, w = K.lift(x, gen(mine["coins"], "dither", a), mine["row"])
    whole = np.r_[y, K.unpack(w) * (Q / 2**14) - K.A.times(y)]
    return (whole - mul((P - 1) // (2 * Q * K.scales(mine["row"])), x, P) * (Q / P) + Q / 2) % Q - Q / 2


def equations(C, B, t, a, z, last, rows):
    """Noisy equations on the key. With both parts of the response less the dither of the cheater, u + 2 c Gamma is the sum of 2 g^2 z_i s_i^*. Gamma_0 stands at its mean, and its other terms are small beside the honest dither."""
    K, c = B["K"], last["c"]
    g = K.scales(C.p[C.bad[0]].batches[B["sid"]]["row"])
    whole = np.r_[z, K.unpack(last["W"]) * (Q / 2**14) - K.A.times(z) + K.times(c, t)]
    whole = (whole - sum(dither(C, B, j, a) for j in C.bad) + Q / 2) % Q - Q / 2
    basis, tri = np.linalg.qr(np.array([r["c"] - c for r in rows], float).T)      # an orthonormal basis keeps the noise of the equations apart
    on_u = np.linalg.solve(tri.T, centre(np.array([r["v"] - last["v"] for r in rows]), P) / -12)      # the differences stay far under P/2
    left = back(roots(basis.T).conj()[:, None] * roots((2.0 * g * g * whole).reshape(11, 256)))
    return left.reshape(len(rows), -1), on_u + basis.T @ c * (2 * (g * g).sum() * 20 / 3)


def play(W, key, file, place):
    C, K = Lead(W, place=place), KEYS[key]
    B, t = C.block(NA, K=key, file=file), public_t(K)
    asked = [request(C, B, [k] + TOP, OTHER + b" %d" % k, place == 1, k % GRID * P // GRID) for k in range(LOW)]
    if None in asked:
        return False
    R = request(C, B, TOP, MSG, True)
    out = C.four(R, [uncover([r["at"][a] for r in asked]) for a in TOP])
    left, right = (np.concatenate(x) for x in zip(*[equations(C, B, t, a, z, R["at"][a], [r["at"][a] for r in asked]) for a, _, z in out]))
    guess = np.linalg.solve(left.T @ left, left.T @ right)[1280:]
    found = from_guess(K, t, guess)
    # The judge.
    off = guess - K.s[1280:]
    seen.append((sum(bool((z == C.true(B, a, x)).all()) for a, x, z in out), sum(not B["E"].bit(a, x) for a, x, _ in out), off.std(), int((np.abs(off) > .5).sum())))
    return found is not None and (found == K.s1 % Q).all()


if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])

    for rule, text, how in (("spent before round 1", "without the spending of attempts before round 1, under late approval, at the low digit 4: the key, from one block, %d requests with no consent and one with a consent" % LOW, (0, FILE, 4)),
                            ("unspent", "without the test on spent attempts, with the consent before round 1, at the low digit 5: the key, from one block and %d requests, each with its consent" % (LOW + 1), (1, None, 1))):
        kept, gone = World(how[0]), World(how[0], [rule])
        under, found = play(kept, *how), play(gone, *how)
        check(text, found)
        print("     %d true responses showed, %d of them rejected ones; the estimate of s2 has the deviation %.2f, and %d of its 1,536 coefficients round to a false value" % seen[-1])
        check("each response of the last request showed, and no step refused", seen[-1][0] == len(TOP) and not gone.refused)
        check("control: under all rules the test on spent attempts refuses the second request, and so each later one", not under and kept.refused == [(1, "one", "unspent")] * (LOW - 1))
    sys.exit(bool(bad))
