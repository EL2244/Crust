#!/usr/bin/env python3
"""How many rests of a key leave the three digits of kappa, at 13 of 19 on ML-DSA-65 (proofs/glaze.md, the lines under Table 3d).
Run: python3 glaze_key_check_whole.py   (from code/calc/variants; needs numpy, scipy and numba; about six minutes on four cores)

Whole keys are those of glaze_key_check.py on the row of Table 3: dealt integer pieces, noises, weights and rounding, with u_0 read, and all 352,716 rests. Kappa is designed in floating point
on the values at the roots. With the argument "write" the script draws 96 keys, on the seeds 100 to 195, and stores their counts in _glaze_key_check_whole.txt (a minute or two of one core
and about 1 GB for each key). The default run reads this file and draws its first key again. The rests of one key are not independent, so the error comes from the spread over keys.
The model reads a rest as normal, as glaze_key_check.py does, and is sampled plainly, 32 million times, on the rows of Tables 3 and 3b.
Controls: the key that is drawn again meets its stored line, the model meets the mean over keys, and with rests that are 1% longer it misses it.
"""
import os
import sys
from multiprocessing import Pool

from glaze_key_check import *

ROW, OTHER, SEEDS, PARTS, EACH = TABLE[6], rows.TABLE_3B[0], range(100, 196), 16, 2000000
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_glaze_key_check_whole.txt")
line = lambda seed, x: "%d %d %d %.4f" % (seed, *x)


def sampled(seed):
    """Drawn rests that leave three digits: on the row of Table 3, on it if they are 1% longer, and on the row of Table 3b."""
    rng, hits = np.random.default_rng(seed), np.zeros(3)
    models = [kc.Model(r, kc.variance(r), kc.both) for r in (ROW, OTHER)]
    for _ in range(EACH // 20000):
        a, b = (m.parts(m.draw(rng, 20000))[2] for m in models)
        hits += [(x > kc.CUT + 0.5).sum() for x in (a, 1.01 * a, b)]
    return hits


if __name__ == "__main__":
    if sys.argv[1:] == ["write"]:
        with Pool(4) as pool:
            seen = pool.map(whole, [(ROW, True, [s]) for s in SEEDS], 1)
        open(DATA, "w").write("# python3 glaze_key_check_whole.py write   (seed, failed rests, rests that leave three digits, mean square of a rest)\n"
                              + "".join(line(s, x[0]) + "\n" for s, x in zip(SEEDS, seen)))
        sys.exit(0)
    stored = open(DATA).read().splitlines()[1:]
    with Pool(4) as pool:
        again, *parts = pool.map(call, [(whole, (ROW, True, [SEEDS[0]]))] + [(sampled, s) for s in range(PARTS)], 1)
    hits = sum(parts)
    at, longer, other = ((h * rests(ROW) / (PARTS * EACH), sqrt(h) * rests(ROW) / (PARTS * EACH)) for h in hits)
    keys_ = np.array([x.split() for x in stored], float)
    out, count = keys_[:, 2], len(stored)
    mean, error = out.mean(), out.std(ddof=1) / sqrt(count)
    same, good, bad = line(SEEDS[0], again[0]) == stored[0] and list(keys_[:, 0]) == list(SEEDS), near(mean, error, at), near(mean, error, longer)
    print("%s, the row of Table 3: %d of %d keys pass; mean square of a rest %.4f" % (ROW.name, (keys_[:, 1] == 0).sum(), count, keys_[:, 3].mean()))
    print("rests of a key that leave three digits: mean %.1f +- %.1f; median %.1f; least %d, most %d; keys with none %d; means of four runs of 24 keys: %s"
          % (mean, error, np.median(out), out.min(), out.max(), (out == 0).sum(), ", ".join("%.1f" % out[k:k + 24].mean() for k in range(0, count, 24))))
    print("the model, for a key: %.1f +- %.1f on this row (%d of %d draws), and %.1f +- %.1f on the row of Table 3b (%d)" % (*at, hits[0], PARTS * EACH, *other, hits[2]))
    print("controls: the first key meets its line: %s; the model lies within three errors of the mean: %s; with rests 1%% longer it gives %.1f +- %.1f, within three errors: %s" % (same, good, *longer, bad))
    sys.exit(0 if same and good and not bad else 1)
