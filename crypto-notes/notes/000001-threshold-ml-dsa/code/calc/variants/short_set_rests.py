"""A rest on T - 1 members under the weights for T, against the key check of its row (Glaze on keys on small groups).

Run: python3 short_set_rests.py   (about ten seconds)
A set that is one short, or that lists a member twice, has T - 1 members. One more party is idle, so the rest of a signer sums more copies and is longer than a true rest.
Moves on such sets pass Keys only if this rest passes the key check. For each row on which T parties sign, the script gives the variance of the longer rest over that of a true rest,
from the exact weights, and the share of 4,000 rests that pass the check, beside true rests as the control.
Real: copies, windows, weights, variances and the constants of each row. Ideal: coefficients of a rest are independent normal values, and the check runs in floating point.
Parts: 1. proofs/glaze-group-keys.md, Table 4. 2. proofs/glaze-groups.md, Table 2. 3. proofs/glaze-set-counts.md, Tables 2 and 3. 4. proofs/glaze-counted.md, Tables 1 and 2.
"""
import sys

import numpy as np

import _glaze_counted as counted
import _glaze_groups as groups
import _glaze_joined as joined
import _group_keys_rows as plain
import _set_counts_rows as sets
from _group_keys import KEYS

COUNT, ok = 4000, []


def longer(key):
    w = key.weights(key.t)
    size = lambda n: float(sum(y * y * key.alpha[len(Z)] for (Z, _), y in key.rest(0, tuple(range(n)), w).items()))
    assert abs(size(key.t) / key.variance(key.t) - 1) < 1e-9
    return size(key.t - 1) / size(key.t)


def unjoined(no, line, key):
    """The check of Glaze with a centred row."""
    f, rng = longer(key), np.random.default_rng(no)
    share = lambda c: float((c.score(c.parts(c.draw(rng, COUNT))) <= line.row.big_b ** 2).mean())
    return f, *(share(plain.Check(line, [x * key.variance(key.t)] * 2)) for x in (f, 1))


def joint(r, keys):
    """The check of the joined form. The two parts of a key may have variances of their own."""
    f, rng = [longer(k) for k in keys], np.random.default_rng(r.no)
    gamma = lambda more: sum(rng.gamma(a, w * more[min(j, 1)], (COUNT, 128)) for j, (a, w) in enumerate(joined.gamma_weights(r)))
    return max(f), *(float((joined.needs(gamma(x), r) <= r.big_b ** 2).mean()) for x in (f, [1, 1]))


def part(head, rows, wanted):
    print(head + "\n   row | T of N; h | variance over that of a true rest | share that passes | control, true rests")
    for no, key, (f, passes, true) in rows:
        ok.append(true > 0.99 and wanted(passes))
        print("%s %d | %d of %d; %d | %.2f | %.3f | %.3f" % ("ok  " if ok[-1] else "FAIL", no, key.t, key.n, key.h, f, passes, true), flush=True)


key_of = lambda e: KEYS[e.line.row.t, e.line.row.n, e.h]
part("1. Copies for sets of all sizes: the check refuses", ((no, key_of(e), unjoined(no, e.line, key_of(e))) for no, e in enumerate(plain.ROWS, 1) if e.line.row.signers == e.line.row.t), lambda x: x < 0.01)
part("2. The same keys under the joined form: the check refuses", ((r.no, r.key, joint(r, [r.key] * 2)) for r in groups.ROWS if r.signers == r.t), lambda x: x < 0.01)
part("3. Copies for sets of at most three, under counts: the check lets many pass", ((no, e.key, unjoined(no, e.line, e.key)) for no, e in enumerate(sets.ROWS, 1)), lambda x: x > 0.1)
part("4. Such keys under the joined form: the same", ((r.no, r.keys[0], joint(r, r.keys)) for r in counted.ROWS), lambda x: x > 0.1)
print("all checks and controls hold" if all(ok) else "FAILED")
sys.exit(0 if all(ok) else 1)
