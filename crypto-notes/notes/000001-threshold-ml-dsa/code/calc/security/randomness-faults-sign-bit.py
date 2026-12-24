#!/usr/bin/env python3
"""A stuck sign bit in the product c s1, under a party's check of its own piece (security/randomness-faults.md).

Run: python3 randomness-faults-sign-bit.py      (about eight minutes on four cores)
Rime at 2 of 2 runs on its reference program, on bytes and at the sizes of ML-DSA-65, in suite 2 with three attempts a session. Party 2 is honest and
runs the check of Table D in proofs/rime.md. The top bit of the word of 32 bits, in two's complement, that holds the first coefficient of c s1 is stuck at 0, so the check
refuses just if this coefficient is negative. The coordinator reads challenges and verdicts alone, and a try is one request for a piece, in a session that party 2 approves.
Steering takes 16 offsets, and SHAKE256 stands for the keyed function F. The last lines run Nilas at 2 of 3 on its reference program, for the whole
life of one key, under the check of Table D in proofs/nilas.md.
"""
import math
from multiprocessing import Pool

from _faults_pieces import *


def verdicts(seed, key, fault, count):
    g = long_group(Rime, seed, key, fault)
    got = [g.piece() for _ in range(count)]
    return np.array([row(c) for c, _, _ in got], np.int8), np.array([z is not None for _, _, z in got])


def directions(R):
    """Newton steps on a smooth count of false signs, whose slope grows."""
    mean = R.mean(0)
    x = mean / (mean @ mean)
    for slope in (1, 2, 4, 8, 16, 32, 64):
        loss = lambda y: np.logaddexp(0, -slope * (R @ y)).sum()
        for _ in range(6):
            p = (1 - np.tanh(slope * (R @ x) / 2)) / 2
            system = np.block([[slope**2 * (R.T * (p * (1 - p))) @ R + 1e-9 * np.eye(256), mean[:, None]], [mean, 0]])
            step = np.linalg.solve(system, np.r_[slope * (p @ R), 0])[:256]
            while loss(x + step) > loss(x) and np.abs(step).max() > 1e-9:
                step /= 2
            x = x + step
        yield x / np.linalg.norm(x)


def signs(key, rows, out):
    """Each direction is scaled and rounded, and the vector with the fewest false signs is taken. The judge gives its number of right coefficients."""
    R = rows * np.where(out, 1.0, -1.0)[:, None]
    tries = [np.clip(np.rint(x * scale * math.sqrt(256 * 20 / 3)), -4, 4) for x in directions(R) for scale in np.linspace(0.8, 1.2, 41)]
    best = min(tries, key=lambda s: int((R @ s < np.where(out, 0, 1)).sum()))
    return int((best == Rime(0, K=3, key=key).true(2)[0]).sum())


def life(fault, stop):
    """Tries until the run commits no more or refuses 40 times in a row, which are not counted. It gives tries, releases, and the cosine and the error
    of the direction at slope 16, scaled to the deviation of a share."""
    g, got = long_group(Nilas, 1, 0, fault, stop), []
    while len(got) < 40 or any(z for _, z in got[-40:]):
        try:
            c, _, z = g.piece()
        except N.Abort:
            break
        got.append((row(c), z is not None))
    while not got[-1][1]:
        got.pop()
    rows, out = map(np.array, zip(*got))
    x, s = list(directions(rows * np.where(out, 1.0, -1.0)[:, None]))[4], g.true(2)[0]
    guess = x * 16 * 12.8 * math.sqrt(50)
    return len(out), out.sum(), x @ s / np.linalg.norm(s), np.std(guess - s), np.std(s), (np.rint(guess) == s).sum()


if __name__ == "__main__":
    bad = []

    def expect(holds, text):
        print(text if holds else "UNEXPECTED " + text, flush=True)
        bad.extend([] if holds else [text])

    with Pool(4, maxtasksperchild=1) as pool:
        keys, part, nilas = (0, 1), 1050, pool.starmap_async(life, [("sign bit of 18", ""), ("", ""), ("sign bit of 18", "kept")], 1)
        got = pool.map(call, [(verdicts, 100 * key + j, key, "sign bit of 32", part) for key in keys for j in range(16)] + [(verdicts, 300 + j, 0, "", 500) for j in range(4)], 1)
        rows, out = ({key: np.concatenate([x[side] for x in got[16 * n:16 * n + 16]]) for n, key in enumerate(keys)} for side in (0, 1))
        sizes = (2000, 4000, 6000, 8000)
        jobs = [(signs, key, rows[key][out[key]][:m], np.ones(m, bool)) for key in keys for m in sizes] + [(signs, key, rows[key][:m], out[key][:m]) for key in keys for m in sizes]
        jobs.append((signs, 0, np.concatenate([x[0] for x in got[32:]]), np.concatenate([x[1] for x in got[32:]])))
        right = pool.map(call, jobs, 1)
        for n, key in enumerate(keys):
            tries = [int(np.flatnonzero(out[key])[m - 1]) + 1 for m in sizes]
            a, b = right[4 * n:4 * n + 4], right[8 + 4 * n:12 + 4 * n]
            expect(a[-1] == 256, "Rime, sign bit, key %d: right coefficients of 256 from releases alone: " % key + ", ".join("%d from %d (in %d tries)" % x for x in zip(a, sizes, tries)))
            expect(b[-1] == 256, "Rime, sign bit, key %d: with the refusals too: " % key + ", ".join("%d from %d tries" % x for x in zip(b, sizes)))
        expect(right[-1] < 64 and all(x[1].all() for x in got[32:]), "Rime, control with no fault: all 2000 pieces leave, and the same move gets %d of 256 right" % right[-1])
        for got, name in zip(nilas.get(), ("sign bit of a word of 18 bits, the stop of Table D dropped", "control with no fault", "control, Table D with its stop after %d failures" % STOP)):
            expect((got[2] > 0.99) == ("control" not in name) and got[5] < 64,
                   "Nilas, %s: the key ends after %d tries with %d releases; cosine %.3f, error %.0f on coefficients of size %.0f, %d of 256 right" % (name, *got))
    g = long_group(Nilas, 1, 0, "sign bit of 32")
    n = sum(g.piece()[2] is not None for _ in range(20))
    expect(n == 20, "Nilas, sign bit of a word of 32 bits: %d of 20 pieces leave, since the reply is packed modulo 2^18, where this bit has no effect" % n)
    sys.exit(1 if bad else 0)
