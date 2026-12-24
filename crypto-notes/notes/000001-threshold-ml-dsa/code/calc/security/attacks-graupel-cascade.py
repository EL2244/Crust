"""Graupel: one empty, known or unused lock secret opens the lock to the coordinator alone.

Run: python3 attacks-graupel-cascade.py   (about six minutes on four cores)
Parties, messages and sizes are those of _graupel.py on the whole ring. All signers are honest. The fault is named in
each line: the dealer writes the rows of a secret of zeros, a secret leaks to the coordinator, or all builds leave terms
out of LockShare. With g_n out of the way the coordinator reports v' = v - P^(3 - n), keeps the attempts whose sums
cluster, and solves for g_(n - 1) by least squares. It stops when each value lies within 0.4 of -1, 0 or 1.
A rejected response counts as read if the true test rejects the attempt and the response equals y + c s1.
"""
from multiprocessing import Pool

from _graupel_lock import *


class Short(Build):
    """A build that leaves the listed terms out of the lock."""

    def __init__(self, terms):
        self.terms, self.name = terms, f"short {terms}"

    def matrices(self, *args):
        return [0 * B if n in self.terms else B for n, B in enumerate(super().matrices(*args))]


def world(T, empty=(), build=EXACT):
    def alter(secret):
        for n in empty:
            secret["g"][n] = 0
    deal = lean(Deal(T, T, f"cascade {T}", alter=alter))
    return deal, {i: deal.party(i, build=build) for i in range(1, T + 1)}


def climb(deal, parties, known, n, build, most):
    """Finds g_(n - 1). Gives it with the counts of attempts run, kept, and signed for the stock verifier, and the
    deviation of its term."""
    co, T = Coordinator(deal.group), deal.T
    cell, step = 2**(11 - lock_shape(T)[0]), P**(3 - n)
    gram, side, run, kept, signed = 1e-9 * np.eye(960), np.zeros(960), 0, 0, 0
    while run < most:
        prepare(co, parties)
        v = run_to_R3(co, parties, range(7), b"approved")
        report = {j: x - step if digit(x, 3 - n) else x + step for j, x in v.items()}
        sent = each(parties, "R3", co.values(report))
        for j in v:
            B = lambda k: rows(co.bid, j, co.picked[j][2], report[j], T, k, build)
            y = co.sums(j, sent)[0] - sum(term(B(k), x, k, v[j] - report[j]) for k, x in known.items())
            y, run = ring_centred(y, cell), run + 1
            if y.std() > cell / 5:
                continue
            A = B(n - 1) * ((v[j] - report[j]) // step * LOCK_MOD / P**2)
            gram, side, kept = gram + A.T @ A, side + A.T @ y, kept + 1
            sig = signature(co, j, open_with(co, j, sent, v[j], report[j], known, False, build))
            signed += bool(sig) and stock_accepts(deal.pk, b"approved", sig)
            x = np.linalg.solve(gram, side)
            found = np.clip(np.rint(x), -1, 1).astype(np.int64)
            if np.abs(x - found).max() < 0.4:
                return found, run, kept, signed, (A @ found).std()
    return None, run, kept, signed, 0


def play(job):
    T, empty, leaked, terms, start = job
    build = Short(terms) if terms else EXACT
    deal, parties = world(T, empty, build)
    known, counts = {n: deal.secret["g"][n] for n in leaked}, []
    for n in range(start, 0, -1) if start < 4 else ():
        found, *count = climb(deal, parties, known, n, build, 200 if empty or leaked or terms else 28)
        counts.append(count + [found is not None and (found == deal.secret["g"][n - 1]).all()])
        if found is None:
            return counts, later_sessions(deal, parties, {}, top_moved, build=build)
        known[n - 1] = found
    if start == 4:
        return counts, later_sessions(deal, parties, known, lambda v: v, build=build)
    return counts, later_sessions(deal, parties, {0: known.get(0, np.zeros(960, dtype=np.int64))}, top_moved, build=build)


def off_by_one(terms):
    """Reports v - 1. The count of attempts, and of those that sign all the same."""
    deal, parties = world(3, (), Short(terms) if terms else EXACT)
    co = Coordinator(deal.group)
    prepare(co, parties, 2)
    v, sent = session(co, parties, range(14), b"approved", report=lambda v: {j: x - 1 for j, x in v.items()})
    return len(v), sum(co.finish(j, sent) is not None for j in v)


JOBS = {
    "17 signers, g_1 empty": (17, [1], [], [], 1),
    "3 signers, g_3 known, then g_2, g_1 and g_0 in turn": (3, [], [3], [], 3),
    "3 signers, g_3 empty, then the same": (3, [3], [], [], 3),
    "control: 17 signers, sound secrets, the move on g_1": (17, [], [], [], 1),
    "3 signers, g_1 empty": (3, [1], [], [], 1),
    "3 signers, g_1 known": (3, [], [1], [], 1),
    "3 signers, builds leave out the term of g_1": (3, [], [], [1], 1),
    "3 signers, g_2 empty, then g_1 and g_0": (3, [2], [], [], 2),
    "3 signers, g_2 known, then the same": (3, [], [2], [], 2),
    "3 signers, g_0 known": (3, [], [0], [], 0),
    "3 signers, g_0 empty": (3, [0], [], [], 0),
    "3 signers, g_4 known": (3, [], [4], [], 4),
    "3 signers, g_4 empty": (3, [4], [], [], 4),
    "3 signers, builds leave out the term of g_4": (3, [], [], [4], 4),
    "3 signers, all five secrets empty": (3, [0, 1, 2, 3, 4], [], [], 4),
    "control: 3 signers, sound secrets, the move on g_3": (3, [], [], [], 3),
    "control: 3 signers, sound secrets, true reports": (3, [], [], [], 4),
}

if __name__ == "__main__":
    with Pool(4) as pool:
        for text, (counts, (rejected, read)) in zip(JOBS, pool.map(play, JOBS.values(), 1)):
            steps = "".join(f"; {kept} kept of {run} attempts, {signed} signed" + (f", the term {size:.0f} units" if size else "")
                            for run, kept, signed, size, _ in counts)
            if text.startswith("control"):
                report("control", f"{text[9:]}{steps}; {read} of {rejected} rejected responses read", read > 0 or any(c[1] for c in counts))
                continue
            sound = all(right and signed > 0.75 * kept and 14 < size < 20 for _, kept, signed, size, right in counts)
            report("play", f"{text}{steps}; {read} of {rejected} rejected responses read", sound and read == rejected > 0)
        for kind, text, (run, signed) in zip(("play", "control"), ("one term for all of v - v' (no terms of g_1 to g_3)", "all terms"),
                                             pool.map(off_by_one, ([1, 2, 3], []))):
            report(kind, f"3 signers, {text}: {signed} of {run} attempts open at the false report v - 1", signed > 0)
    values = len({a * 5 * P**3 % P4 for a in range(0, P4, P4 // 99991)})
    print(f"one mask a (v - v') mod P^4 at v - v' = 5 P^3 takes {values} values, {np.log2(values):.2f} bits")
