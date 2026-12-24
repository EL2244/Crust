"""Unaided Moulin in three rounds, under late approval: the key from signatures, once an attempt can meet more than one request (proofs/moulin-unaided-three-rounds.md, Tables 2 and 3).

Run:  python3 moulin_seeds_scalars.py   (about six minutes on two cores)

Signer, coordinator and the real and ideal parts are those of moulin_seeds_inputs.py, and the steps from equations to the key are those of moulin_late_scalars.py.
Party 1 is honest and has the setting 4, parties 2 and 3 are corrupt, and all of t is public (specs/moulin-signing.md, section 3.3).
The rounds before the last one need no consent. In each batch of 32 attempts, request k lists the attempts k to 31 on a message of its own, so that no two requests share a name. All replies are true.
The scalar v is linear in u under one mask E + r, so attempt a shows a sums on u. Request 0 alone has a consent and goes to the last round. Each signature that it gives makes u a known linear form in the key, but for the dither of the honest party.
So the move opens no rejected response, meets no nonce twice in a last round, and ends no request before that round.
"""
import multiprocessing
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _moulin_seeds_lead import *
from moulin_late_scalars import equations, from_guess, public_t

BATCHES, NA = 32, 32
PLAYS = ((Three, "three rounds", "not spent", "the test on spent attempts"), (Three, "three rounds", "spent before round 1", "the spending of attempts before round 1"))


def play(W, lead, key):
    """Gives whether the key was found, and counts for the judge."""
    C, K = lead(W), KEYS[key]
    t, gram, side, sums, signed, rejected = public_t(K), 0, 0, 0, 0, 0
    for n in range(BATCHES):
        B, msg = C.batch(NA, K=key), MSG + b" %d" % n
        R = [C.upto(B, list(range(k, NA)), OTHER + b" %d %d" % (n, k) if k else msg, short=k > 0) for k in range(NA)]
        if None in R:
            return False, None
        at = [{a: dict(W=w, c=x["c"], v=int(v[0])) for (a, x), w, v in zip(r["on"], r["W"], r["v"], strict=True)} for r in R]
        C.approve(B, msg)
        out = {a: (x, z) for a, x, z in C.four(R[0]) if C.signature(B, msg, x, z)}
        got = [equations(C, B, t, a, z, at[0][a], [r[a] for r in at[1:a + 1]]) for a, (_, z) in out.items() if a]
        left, right = (np.concatenate(x) for x in zip(*got))
        gram, side, sums, signed = gram + left.T @ left, side + left.T @ right, sums + len(right), signed + len(out)
        rejected += sum(not B["E"].bit(a, x) for a, (x, _) in out.items())      # the judge counts
        for j in C.bad:
            C.p[j].batches, C.p[j].R = {}, {}
    guess = np.linalg.solve(gram, side)[1280:]
    found = from_guess(K, t, guess)
    # The judge.
    off = guess - K.s[1280:]
    return found is not None and bool((found == K.s1 % Q).all()), (signed, rejected, sums, off.std(), int((np.abs(off) > .5).sum()))


def both(n):
    lead, _, rule, _ = PLAYS[n]
    kept, gone = World(n), World(n, [rule])
    return play(kept, lead, n % 2)[0], kept.refused, *play(gone, lead, n % 2), gone.refused


if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])

    with multiprocessing.Pool(len(PLAYS)) as pool:
        for (_, form, _, text), (under, refused, found, seen, stopped) in zip(PLAYS, pool.imap(both, range(len(PLAYS)))):
            check("%s, without %s: the key, from %d batches, %d requests with no consent and %d with a consent" % (form, text, BATCHES, (NA - 1) * BATCHES, BATCHES), found)
            print("     %d signatures, %d of them on rejected attempts, gave %d equations; the estimate of s2 has the deviation %.2f, and %d of its 1,536 coefficients round to a false value" % seen)
            check("no step refused, so no request ended before the last round of its batch", not stopped)
            check("control: under all rules the test on spent attempts refuses the second request, and so each later one on these attempts", not under and refused == [(1, "one", "not spent")] * (NA - 1))
    sys.exit(bool(bad))
