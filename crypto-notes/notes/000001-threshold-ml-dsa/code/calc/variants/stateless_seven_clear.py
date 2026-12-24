"""Signatures of the stateless signer on fixed groups of seeds, computed in the clear at full size (proofs/stateless-seven.md, section 5).

Run:  python3 stateless_seven_clear.py   (about two minutes; reads _stateless_seven_clear.txt and repeats eight of its lines)
      python3 stateless_seven_clear.py --long > _stateless_seven_clear.txt   (about two core-hours)

Summands, indices, roundings and tests are those of _seven_values.py, at both widths of m'. No message passes between parties, keys are dealt,
and SHAKE256 stands for the PRF. Each row has 16 keys and a fixed list of messages, and all attempts count. A signature counts as a stock pass
if the loop of FIPS 204 passes on y = z - c s1 with the same w1 and hints (Lemma 2). The chances beside the rates are those of stateless_seven_windows.py.
"""
import os
import sys
from multiprocessing import Pool
from pathlib import Path

from _seven_values import *
from stateless_seven_windows import chances

ROWS, KEYS, PART = ((7, 0, 60), (7, 1, 30), (10, 0, 50), (10, 1, 20)), 16, 10      # parties, wider form, messages for each key; messages in one line


class Keyed(World):
    def __init__(w, n, N, wide):
        super().__init__(0, z=FULL, N=N, wide=bool(wide))
        key = np.random.default_rng([n, N, wide])
        w.seed, w.rho = {U: key.bytes(32) for U in w.sets}, key.bytes(32)
        w.A, w.s1, w.s2 = matrix(FULL, w.rho), key.integers(-4, 5, FULL.nl), key.integers(-4, 5, FULL.nk)
        w.t = (w.A @ (w.s1 % Q) + w.s2) % Q
        w.t1, w.t0 = FI.power2round(w.t)
        w.pk = FI.pk_encode(w.rho, w.t1)
        w.kd = H("kd", w.pk, w.t, N, wide)

    def loop(w, w1, sig):
        ct, z, h = sig
        c, beta = ball(FULL, ct), FULL.beta
        y, ct0 = z - FI.centre(times(c, w.s1 % Q)), FI.centre(times(c, w.t0 % Q))
        full = w.A @ (y % Q) % Q
        r = (full - times(c, w.s2 % Q)) % Q
        return bool(-G1 < y.min() and y.max() <= G1 and (FI.high_bits(full) == w1).all() and np.abs(z).max() < G1 - beta and np.abs(FI.centre(r - FI.high_bits(r) * 2 * G2)).max() < G2 - beta
                    and np.abs(ct0).max() < G2 and ((FI.high_bits(r + ct0) != FI.high_bits(r)) == h).all() and h.sum() <= FULL.omega)


def line(job):
    """Attempts, passes of (T1), of the low part and of psi, stock passes, and signatures that a stock verifier accepts."""
    N, wide, key, part, window = job
    FULL.low = 0 if window else -MARGINS[N][2 + wide] - 16 * FULL.beta
    w, edge, out = Keyed(key, N, wide), MARGINS[N][2 + wide] + 16 * FULL.beta, np.zeros(6, int)
    for msg in (b"m%d" % i for i in range(part * PART, (part + 1) * PART)):
        nonces, sig = story(w, msg)
        tries = [t for _, x in nonces for t in x]
        out += [len(tries), sum(t[2].min() >= edge and t[2].max() < Q - edge for t in tries), sum(t[3] for t in tries), sum(t[3] and t[5] for t in tries), w.loop(tries[-1][0], sig), w.stock(msg, sig)]
        w.memo.clear()
        raw.cache_clear()
    return (N, wide, key, part, *map(int, out))


if __name__ == "__main__":
    if "--long" in sys.argv:
        print("# python3 stateless_seven_clear.py --long: parties, wider form, key, part; attempts, passes of (T1), of the low part and of psi, stock passes, accepted")
        with Pool(len(os.sched_getaffinity(0))) as pool:
            for x in pool.imap(line, [(N, wide, key, part, True) for N, wide, count in ROWS for key in range(KEYS) for part in range(count // PART)]):
                print(*x, flush=True)
        sys.exit()
    data = [tuple(map(int, x.split())) for x in Path(__file__).with_name("_stateless_seven_clear.txt").read_text().splitlines()[1:]]
    with Pool(4) as pool:
        again = pool.map(line, [(N, wide, key, 0, True) for N, wide, _ in ROWS[::-1] for key in (0, 1)], 1)
        control = np.sum(pool.map(line, [(7, 0, key, 0, False) for key in range(4)], 1), axis=0)
    good = [len(data) == len(set(x[:4] for x in data)) == sum(KEYS * count // PART for *_, count in ROWS) and set(again) <= set(data)]
    print("ok  " if good[0] else "FAIL", "the file holds all %d lines, and eight of them come out again" % len(data))
    print("parties; values of m' | (T1) | low part | psi | signatures: stock passes, accepted. Each rate: measured, standard error, count (chance on uniform views)")
    for N, wide, count in ROWS:
        att, first, low, high, stock, accepted = np.sum([x[4:] for x in data if x[:2] == (N, wide)], axis=0)
        cells = [(k / n, (p * (1 - p) / n) ** .5, n, p) for k, n, p in zip((first, low, high), (att, att, low), chances(N, wide))]
        good.append(all(abs(x - p) < 3 * e for x, e, _, p in cells) and high == stock == accepted == KEYS * count)
        print("ok  " if good[-1] else "FAIL", "%d; %d |" % (N, 27 if wide else 18), *("%.3f +- %.3f on %d (%.3f) |" % x for x in cells), "%d: %d, %d" % (high, stock, accepted))
    good.append(control[8] < control[7])
    print("ok  " if good[-1] else "FAIL", "control: with no window on psi', only %d of %d signatures are stock passes, though the verifier accepts %d" % (control[8], control[7], control[9]))
    sys.exit(not all(good))
