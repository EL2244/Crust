"""An engine secret that lasts, under masks sized for a fresh one: passing sessions give the secret by averaging.

Run: python3 attacks-moulin-lasting-narrow-masks.py   (about four minutes on four cores)
Text: the lasting module engine with narrow masks in ideas/test-hidden/preprocessing-ladder.md, and the last rule of section 9 of
proofs/moulin-engine-modules.md. Sizes: that proof and specs/moulin-unaided-engine.md.
The step. A party holds a secret sk of 64 elements of degree 256, with entries of width 4.2. In the final check of a
session a toss gives a challenge ch with 32 entries 1 or -1 among the 128 even powers, and the check shows the
response mask + ch sk, summed over the parties. The mask is fresh and has the width of Chain(3),
13.2 sqrt(1 + 6^2 + 41^2) = 547. The rule of the engine: sk serves one session. The form attacked keeps a party's sk,
and each session forms a response on it. Section 9 stores shares of a lasting sk and forms no such response.
The move. All other parties are corrupt, so the sum shows them the honest response. All sessions pass. They sum
conj(ch) times the responses, divide by the sum of conj(ch) ch and round. The error falls as 547 / sqrt(32 n) in the
count n of sessions. The judge prints the error and the count of wrong entries, and compares the result with sk.
The counts are upper ends, since the move reads no sample on sk and no other hint. The first line gives the count of
sessions at which this response alone spends the room of Lemma 9 of the engine's proof. The lemma ends a little
earlier, and this count is no attack.
Controls, on four of the 64 elements and over as many sessions: a fresh secret in each session, judged on the first
one, and a kept secret under masks as wide as Chain(14), which section 9 puts on the values that do last.
Ideal: the toss, and the fields from which the response is read, so the play hands over the honest response. A mask
is a rounded normal value. Responses on the square of sk, and what sk opens in turn, are not played.
"""
import multiprocessing

import numpy as np
from scipy.fft import fft, ifft

from _mldsa65 import report

D, WEIGHT, CHUNK, BATCH = 128, 32, 2**14, 64      # an element has two parts of degree 128
TWIST = np.exp(1j * np.pi * np.arange(D // 2) / D)
roots = lambda x: ifft((x[..., :D // 2] + 1j * x[..., D // 2:]) * TWIST, norm="forward")


def back(v):
    a = fft(v, norm="forward") / TWIST
    return np.concatenate([a.real, a.imag], -1)


def width(m):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    return 13.2 * sum(x * x for x in a[:m])**0.5


def secret(rng, *shape):
    x = np.arange(-48, 49)
    mass = np.exp(-x * x / (2 * 4.2**2))
    return rng.choice(x, (*shape, D), p=mass / mass.sum())


def answers(rng, sk, wide, count):
    """The challenges and the party's answers, as integers."""
    ch = np.zeros((count, D))
    np.put_along_axis(ch, rng.random((count, D)).argsort(1)[:, :WEIGHT], rng.choice([-1.0, 1.0], (count, WEIGHT)), 1)
    return ch, np.rint(rng.standard_normal((count, sk.shape[-2], D)) * wide) + np.rint(back(roots(ch)[:, None] * roots(sk)))


def sums(job):
    """The cheaters' two sums over some sessions. The first session of all runs on the secret of the name."""
    name, parts, wide, kept, chunk, count = job
    sk, rng, top, bottom = secret(np.random.default_rng([1, name]), parts), np.random.default_rng([2, name, chunk]), 0, 0
    for at in range(0, count, BATCH):
        batch = min(BATCH, count - at)
        keys = sk if kept else secret(rng, batch, parts)
        if not kept and chunk == at == 0:
            keys[0] = sk
        ch, sent = answers(rng, keys, wide, batch)
        over = roots(ch)
        top, bottom = top + np.einsum("nr,npr->pr", over.conj(), roots(sent)), bottom + (abs(over)**2).sum(0)
    return top, bottom


def play(pool, name, parts, wide, kept, marks):
    sk, top, bottom, n = secret(np.random.default_rng([1, name]), parts), 0, 0, 0
    counts = [10, 520, CHUNK - 530] + [CHUNK] * (marks[-1] // CHUNK - 1)
    for count, (more, heavier) in zip(counts, pool.imap(sums, [(name, parts, wide, kept, *job) for job in enumerate(counts)])):
        top, bottom, n = top + more, bottom + heavier, n + count
        if n in marks:
            estimate, rule = back(top / bottom), f", rule {wide / (WEIGHT * n)**0.5:.3g}" if kept else ""
            print(f"  {n:9,} sessions: error {(estimate - sk).std():.3g}{rule}; {(np.rint(estimate) != sk).sum():,} of {sk.size:,} entries wrong")
    return (np.rint(estimate) == sk).all()


if __name__ == "__main__":
    print(f"the room of Lemma 9, from width 4.2 down to 3.2 at a precision of 0.0035, is spent at {(3.2**-2 - 4.2**-2) / 0.0035:.1f} sessions")
    most = 56 * CHUNK
    with multiprocessing.get_context("fork").Pool(4) as pool:
        for kind, text, parts, wide, kept, marks in (
                ("event", "a kept secret, masks of width 547", 128, width(3), True, (10, 530, CHUNK, 4 * CHUNK, 16 * CHUNK, 32 * CHUNK, 48 * CHUNK, most)),
                ("control", "a fresh secret in each session", 8, width(3), False, (most,)),
                ("control", f"a kept secret, masks of width 2^{np.log2(width(14)):.1f}", 8, width(14), True, (most,))):
            print(text)
            report(kind, f"the secret after {most:,} sessions", play(pool, 1, parts, wide, kept, marks))
