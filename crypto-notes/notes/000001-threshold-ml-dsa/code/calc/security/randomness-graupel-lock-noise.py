"""Graupel: what narrow, known or repeated noise on the lock shows.

Run: python3 randomness-graupel-lock-noise.py   (about six minutes on four cores)
Parties, messages and sizes are those of _graupel.py on the whole ring, on true replies. Sections and tables are those of specs/graupel.md.
Part 1: 17 of 17, signer 1 is honest and the others are corrupt. Its sampler skips draws, or its stream of noise leaks.
The errors of the ideal evaluation on the values of v and of the reject bit are set at the bounds of Table 7. A judge
measures how far these errors and the rounding of Switch, by which ok enters an open lock, move its values.
Part 2: nobody is corrupt, in a variant that draws the lock's noise, or noise and unlock string, on the coin key alone,
so that they repeat at each attempt. Attempts that open show the sum of the noises, which is taken off the shut ones.
What is left are the roundings of the signers, which grow with their number, so the search fails in larger sets.
A found g_4 is compared with the true one, and serves the coordinator alone in batches under all rules.
"""
from multiprocessing import Pool

from numba import njit

from _graupel_lock import *

msg, TRIES = b"approved", 100


@njit(cache=True)
def invert(a, inverses):
    """Gauss-Jordan modulo 769 on a square matrix beside the identity. Sums stay below 2^31, so rows are reduced late."""
    n = len(a)
    for c in range(n):
        r = c
        while r < n and a[r, c] % 769 == 0:
            r += 1
        if r == n:
            return False
        f = inverses[a[r, c] % 769]
        for t in range(c, 2 * n):
            a[r, t], a[c, t] = a[c, t], a[r, t]
            a[c, t] = a[c, t] % 769 * f % 769
        pivot = a[c, c:].copy()
        for r in range(n):
            f = np.int32(769 - a[r, c] % 769)
            if r != c and f != 769:
                row = a[r, c:]
                for t in range(len(pivot)):
                    row[t] = np.int32(row[t] + np.int32(f * pivot[t]))
    return True


def searched(B, y):
    """Solves on sets of 960 among the 1,200 values nearest to the grid, where two of them may be off by one step.
    Gives the first ternary solution and the count of eliminations."""
    steps, rng = y * P / LOCK_MOD, np.random.default_rng(1)
    near = np.argsort(np.abs(steps - np.rint(steps)), kind="stable")[:1200]
    inverses = np.array([pow(x, -1, P) if x else 0 for x in range(P)], dtype=np.int32)
    for n in range(1, TRIES + 1):
        pick_ = near[:960] if n == 1 else rng.choice(near, 960, replace=False)
        a = np.hstack([B[pick_] % P, np.eye(960, dtype=np.int64)]).astype(np.int32)
        if invert(a, inverses):
            back = a[:, 960:].astype(np.int64) % P
            x = back @ np.rint(steps[pick_]).astype(np.int64) % P
            move = np.hstack([np.zeros((960, 1), dtype=np.int64), back, -back])
            small = lambda k: (x[k] + move[k][:, None] + move[k][None] + 1) % P <= 2
            for i, j in zip(*np.nonzero(small(0) & small(1))):
                if ((x + move[:, i] + move[:, j] + 1) % P <= 2).all():
                    return centred(x + move[:, i] + move[:, j], P), n
    return None, TRIES


class Skip:
    """A stream on which the last draws of each value are 0."""

    def __init__(self, stream, draws):
        self.stream, self.draws = stream, draws

    def read(self, n):
        words = np.frombuffer(self.stream.read(n), dtype=np.uint8).reshape(-1, 20, 16).copy()
        words[:, 20 - self.draws:] = 255
        return words.tobytes()


class Narrow(Party):
    skipped, leaked = 0, None

    def lock_noise(self, j, view3, src, v):
        self.leaked[j] = super().lock_noise(j, view3, src, v)
        return Skip(super().lock_noise(j, view3, src, v), self.skipped)


class Loud(StandIn):
    noise = (39, 65, 48, 37)

    def _dot(self, stream, values, den, bits):
        wide, phase = [int(Q * 2 ** (-101.49 if den == P4 else -118.46))] * 16, np.zeros((6, self.R.c, 256), dtype=np.int64)
        phase[:, :, ::16] = ((scaled(values[::16], den) + rns(wide)) % MODS[:, 0])[:, None, :]
        return self.encrypt(stream, phase, self.noise[3])


def beside_cheaters(job):
    skipped, leak = job
    deal = lean(Deal(17, 17, "narrow"))
    deal.loaded.ev = Loud(deal.ring, deal.secret)
    lean(deal)
    parties, co = {i: deal.party(i, kind=Narrow if i == 1 else Party) for i in range(1, 18)}, Coordinator(deal.group)
    parties[1].skipped, parties[1].leaked = skipped, {}
    prepare(co, parties)
    v = run_to_R3(co, parties, range(7), msg)
    known, everyone = [p.clone() for i, p in parties.items() if i > 1], [p.clone() for p in parties.values()]
    sent = each(parties, "R3", co.values(v))
    shut = [j for j in v if co.finish(j, sent) is None]
    bare = lambda j: bare_lock(known, 1, j, v, sent[1]) - (
        chain(parties[1].leaked[j], samplers.noisy_weights("lock"), 1462) / 2**54 if leak else 0)
    passed = next(j for j in v if j not in shut)
    error = max(np.abs(centred(joined(everyone).lock_value(j, v[j])[0], Q)).max() for j in v if j not in shut)
    found = on_grid(rows(co.bid, shut[0], co.picked[shut[0]][2], v[shut[0]], 17, 4)[86:], bare(shut[0])[86:] % LOCK_MOD)
    right = found is not None and (found == deal.secret["g"][4]).all()
    later = later_sessions(deal, {i: deal.party(i, source=Source(f"later {i}")) for i in range(1, 18)}, {4: found}, lambda x: x, 1) if right and skipped == 20 else None
    return ring_centred(bare(passed))[86:].std(), right, later, np.log2(float(error * LOCK_MOD / Q))


class Repeats(Party):
    strings = False

    def lock_noise(self, j, view3, src, v):
        return PRF(self.ck, "draw", self.i, "lock")

    def unlock(self, j, view3, src):
        return PRF(self.ck, "draw", self.i, "unlock").read(32) if self.strings else super().unlock(j, view3, src)


def nobody_corrupt(job):
    T, strings, good = job
    deal = lean(Deal(T, T, f"repeats {T}"))
    parties, co = {i: deal.party(i, kind=Party if good and i == T else Repeats) for i in range(1, T + 1)}, Coordinator(deal.group)
    for p in parties.values():
        p.strings = strings
    scale, opened, shut = 1 if strings else 2**lock_shape(T)[0], [], []
    for _ in range(3 if T > 10 else 8):
        prepare(co, parties)
        v = run_to_R3(co, parties, range(7), msg)
        sent = each(parties, "R3", co.values(v))
        for j in v:
            y = co.sums(j, sent)[0]
            if co.finish(j, sent):
                opened.append(y if strings else y - sum(encode(n, T, u) for n, u in enumerate(decode(y, T))))
            elif ring_centred(y, 2**(11 - lock_shape(T)[0])).std() > 30:
                shut.append((rows(co.bid, j, co.picked[j][2], v[j], T, 4), y))
    offset = opened[0] + ring_centred(np.array(opened) - opened[0]).mean(axis=0)
    used = lock_shape(T)[1] * (T - good)  # the coordinates of a good signer hold new strings
    B, y = np.vstack([b[:used] for b, _ in shut]) * scale, np.concatenate([(x - offset)[:used] * scale % LOCK_MOD for _, x in shut])
    (found, tries), steps = searched(B, y), y * P / LOCK_MOD
    surest = np.argsort(np.abs(steps - np.rint(steps)), kind="stable")[:968]
    wrong = int(((np.rint(steps[surest]).astype(np.int64) - B[surest] @ deal.secret["g"][4]) % P != 0).sum())
    right = found is not None and (found == deal.secret["g"][4]).all()
    later = later_sessions(deal, {i: deal.party(i, source=Source(f"later {i}")) for i in range(1, T + 1)}, {4: found}, lambda x: x) if right else (0, 0)
    return len(shut), len(opened), ring_centred(y - term(B, deal.secret["g"][4], 4, 0)).std() * P / LOCK_MOD, wrong, tries, right, later


def call(job):
    return job[0](job[1])


if __name__ == "__main__":
    one = {(20, False): "no noise", (2, False): "the last two of 20 draws skipped", (0, True): "the stream of noise is known",
           (0, False): "noise as in section 10"}
    two = [(17, True, False), (17, False, False), (10, True, False), (8, True, False), (7, True, False), (5, True, False), (3, True, False), (2, True, False), (3, False, False),
           (2, False, False), (3, True, True)]
    with Pool(4) as pool:
        out = pool.map(call, [(nobody_corrupt, x) for x in two[:2]] + [(beside_cheaters, x) for x in one] + [(nobody_corrupt, x) for x in two[2:]], 1)
    for (job, text), (left, right, later, error) in zip(one.items(), out[2:6]):
        then = f", then {later[1]} of {later[0]} rejected responses read" if later else ""
        report("control" if job == (0, False) else "play", f"16 cheaters, {text}: deviation {left:.2f} on a grid of 2.66, g_4 from one "
               f"rejected attempt{then}", right and (not later or later[1] == later[0] > 0))
    print(f"the largest move of a value by these errors, on the open attempts of one batch: 2^{out[2][3]:.1f} of a unit")
    for (T, strings, good), (shut, opened, left, wrong, tries, right, (rejected, read)) in sorted(zip(two, out[:2] + out[6:]), key=lambda x: (-x[0][1], x[0][2], x[0][0])):
        text = ("noise and strings repeat" if strings else "the noise alone repeats") + (", but for one good signer" if good else "")
        then = f", then {read} of {rejected} rejected responses read" if right else ""
        line = (f"{T} signers, nobody corrupt, {text}: {shut} shut and {opened} open attempts leave an error of {left:.2f} steps mod P, "
                f"and {wrong} of the 968 surest equations are false; g_4 within {tries} eliminations{then}")
        if strings and T > 7:
            print(f"larger  | {line} | {'yes' if right else 'no'}")
        else:
            report(*(("play", line, right and read == rejected > 0) if strings and not good else ("control", line, right)))
