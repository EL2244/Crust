"""Graupel: copies of a signer that answer the last round R3 several times give a lock secret.

Run: python3 randomness-graupel-last-round.py   (about five minutes on four cores)
Parties, messages and sizes are those of _graupel.py at 17 of 17, on the whole ring, under all rules of the text. The
event is a copy of a process, taken after R2 and resumed on other lists of v'. In case A signer 1 is copied and the 16
others are corrupt. In case B nobody is corrupt and all are copied. A good signer answers once. Two changes of the
rules are tried: matrices that hash all of v', and noise on the attempt's own v'. Each stops one route and not the other.
A found secret is compared with the true one, and then serves the coordinator alone in new batches with no copy, where a
response counts as read if the true test rejects the attempt and the response equals y + c s1.
"""
from multiprocessing import Pool

from _graupel_lock import *

T, OWN = 17, 86
deal = lean(Deal(T, T, "last round"))
g = deal.secret["g"]


class Whole(Build):
    """Each matrix of the lock hashes all of v'."""

    name = "whole"

    def matrices(self, bid, j, tilde, v, signers, digit=True):
        lines = -(-lock_shape(signers)[1] * signers // 256)
        return [(uniform(G("lock", bid, j, tilde, n, v.to_bytes(5, "little")), P, lines * 1024) - 384).reshape(lines, 4, 256) for n in range(5)]


class OwnNoise(Party):
    """The noise of the lock is drawn on the attempt and its own v', which LockHash names, and not on the whole view."""

    def lock_noise(self, j, view3, src, v):
        return self.draw("lock", j, self.b["ses"]["view2"], src)


def start(label, build=EXACT, kind=Party):
    parties = {i: deal.party(i, source=Source(f"{label} {i}"), build=build, kind=kind) for i in range(1, T + 1)}
    co = Coordinator(deal.group)
    prepare(co, parties)
    return co, parties


def one_live(co, parties):
    for j in range(7):
        v = run_to_R3(co, parties, [j], b"approved")
        if v:
            return j, v[j]
        each(parties, "R3", b"")


def four(false_digit=False, build=EXACT, good=False, gap=6):
    """Case A: four values of v' that cross two close digits 2 with two digits 3. A good signer completes one sum."""
    co, parties = start("four", build)
    j, v = one_live(co, parties)
    copied, known = parties[1].clone(), [p.clone() for i, p in parties.items() if i > (2 if good else 1)]
    low = with_digits(v, d1=digit(v, 1) + 300) if false_digit else v
    mid, top, y = (5, 5 + gap), (100, 500), {}
    for a in mid:
        for b in top:
            report = {j: with_digits(low, d2=a, d3=b)}
            y[a, b] = bare_lock(known, 1, j, report, copied.clone().R3(co.values(report)))
            if good and len(y) == 1:
                y[a, b] += bare_lock(known, 2, j, report, parties[2].R3(co.values(report)))
                y[a, b] -= fraction(joined(known).lock_value(j, report[j])[0], LOCK_MOD)
    d = ring_centred(y[mid[0], top[0]] - y[mid[1], top[0]] - y[mid[0], top[1]] + y[mid[1], top[1]])
    B = [rows(co.bid, j, co.picked[j][2], with_digits(low, d2=mid[0], d3=b), T, 0, build) for b in top]
    return ternary((B[0] - B[1])[2 * OWN if good else OWN:] * (gap * LOCK_MOD / P**2), d[2 * OWN if good else OWN:])


def everyone(build=EXACT, steps=16):
    """Case B: two digits 3 and a run of digits 2. Times 8 the strings vanish, and each coordinate turns at a rate that
    is linear in g_0. Gives what the first n steps show, for each n that is tried."""
    co, parties = start("everyone", build)
    j, v = one_live(co, parties)
    top, D = (100, 500), []
    for a in range(steps):
        y = [co.sums(j, {i: p.clone().R3(co.values({j: with_digits(v, d2=a, d3=b)})) for i, p in parties.items()})[0] for b in top]
        D.append(y[0] - y[1])
    B = [rows(co.bid, j, co.picked[j][2], with_digits(v, d2=0, d3=b), T, 0, build) for b in top]
    out = {}
    for n in range(8, steps + 1, 2):
        power = np.abs(np.fft.fft(np.exp(2j * np.pi * 8 * np.array(D[:n]) / LOCK_MOD), 4096, axis=0))
        out[2 * n] = ternary(B[1] - B[0], ring_centred(power.argmax(0) / 4096, 1) / 8 * P**2)
    return out


def averaged(label, kind=Party, build=EXACT, most=96):
    """Case A: a rejected attempt gets its true v each time, and the report on a second attempt changes."""
    co, parties = start(label, build, kind)
    for J in ([0, 1], [2, 3], [4, 5]):
        v = run_to_R3(co, parties, J, b"approved")
        copied, known = parties[1].clone(), [p.clone() for i, p in parties.items() if i > 1]
        sent = each(parties, "R3", co.values(v))
        shut = [j for j in v if co.finish(j, sent) is None]
        if len(v) == 2 and shut:
            break
    j, other = shut[0], sum(J) - shut[0]
    B, seen, out = rows(co.bid, j, co.picked[j][2], v[j], T, 4, build)[OWN:], [], {}
    for n in range(1, most + 1):
        report = {k: (x + n) % P4 if k == other else x for k, x in v.items()}
        seen.append(bare_lock(known, 1, j, report, copied.clone().R3(co.values(report)))[OWN:])
        if n % 8 == 0 and n >= 32:
            out[n] = on_grid(B, (seen[0] + ring_centred(np.array(seen) - seen[0]).mean(axis=0)) % LOCK_MOD)
    return out


def climbed(build):
    """Case A with noise on the attempt's own v': crossed digits give g_0 and g_1, and 64 values of digit 2 on a rejected
    attempt then give 64 noises on the term of g_4."""
    co, parties = start("climbed", build, OwnNoise)
    while True:
        j = min(parties[1].b["att"])
        v = run_to_R3(co, parties, [j], b"approved")
        copied, known = parties[1].clone(), [p.clone() for i, p in parties.items() if i > 1]
        if co.finish(j, each(parties, "R3", co.values(v))) is None:
            break
    v, found = v[j], {}
    y = lambda x: bare_lock(known, 1, j, {j: x}, copied.clone().R3(co.values({j: x})))[OWN:]
    B = lambda x, n: rows(co.bid, j, co.picked[j][2], x, T, n, build)[OWN:]
    for n in (0, 1):
        a, b, c, d = [with_digits(v, **{"d%d" % (2 - n): k, "d%d" % (3 - n): m}) for k in (5, 11) for m in (100, 500)]
        found[n] = ternary((B(a, n) - B(b, n)) * (6 * LOCK_MOD / P**2), ring_centred(y(a) - y(c) - y(b) + y(d)))
    rest = np.array([y(x) - sum(term(B(x, n), found[n], n, v - x) for n in (0, 1)) for x in (with_digits(v, d2=k) for k in range(64))])
    return on_grid(B(v, 4), (rest[0] + ring_centred(rest - rest[0]).mean(axis=0)) % LOCK_MOD)


def later(job):
    known, move = job
    return later_sessions(deal, {i: deal.party(i, source=Source(f"later {i}")) for i in range(1, T + 1)}, known, move)


def second_answer_refused():
    co, parties = start("refused")
    j, v = one_live(co, parties)
    parties[1].R3(co.values({j: v}))
    try:
        return bool(parties[1].R3(co.values({j: top_moved(v)})))
    except Refuse:
        return False


def keep(v):
    return v


def call(job):
    return job[0](*job[1:])


if __name__ == "__main__":
    jobs = [(everyone,), (everyone, Whole()), (averaged, "one"), (averaged, "two"), (averaged, "three"), (averaged, "four"),
            (averaged, "one", OwnNoise, EXACT, 32), (averaged, "one", Party, Whole(), 64), (averaged, "one", OwnNoise, Whole(), 32),
            (climbed, EXACT), (climbed, Whole()), (four,), (four, True), (four, False, Whole()),
            (four, False, EXACT, True), (second_answer_refused,)]
    with Pool(4) as pool:
        b, b_whole, *means, mean_own, mean_whole, mean_both, climb_own, climb_both, a, a_false, a_whole, a_good, again = pool.map(call, jobs, 1)
        right = lambda x, k: -1 if x is None else int((x == g[k]).sum())
        apart = lambda text, x: report("control", f"{text}: correlation {likeness(x, g[0]):.1f} with g_0, above 0.15", likeness(x, g[0]) > 0.15)
        report("play", f"A, four runs, digits 0 and 1 true: {right(a, 0)} of 960 values of g_0", right(a, 0) == 960)
        report("play", f"A, four runs, digit 1 false: {right(a_false, 0)} of 960", right(a_false, 0) == 960)
        apart("A, four runs, matrices hash all of v'", a_whole)
        apart("four runs beside a good signer", a_good)
        report("control", "no copy: the process answers a second list of v'", again)
        print("B, runs by all 17 signers, and whether all of g_0 is found:", ", ".join(f"{n}: {right(x, 0) == 960}" for n, x in b.items()))
        report("play", "B, 32 runs: all of g_0", right(b[32], 0) == 960)
        apart("B, 32 runs, matrices hash all of v'", b_whole[32])
        print("A, resumptions averaged, and batches of four in which g_4 is found:",
              ", ".join(f"{n}: {sum(right(m[n], 4) == 960 for m in means)}" for n in means[0]))
        report("play", "A, 96 resumptions averaged: all of g_4 in each batch", all(right(m[96], 4) == 960 for m in means))
        report("control", "the same with noise on the attempt's own v', where all answers are equal: a solution", mean_own[32] is not None)
        report("play", "A, matrices hash all of v', 64 resumptions averaged: all of g_4", right(mean_whole[64], 4) == 960)
        report("play", "A, noise on the attempt's own v', 8 crossed and 64 averaged answers: all of g_4", right(climb_own, 4) == 960)
        report("control", "both changes: a solution from the crossed answers, or from the averaged ones, which are equal",
               mean_both[32] is not None or climb_both is not None)
        mean = means[0][96]
        seen = pool.map(later, [({0: a}, top_moved), ({4: mean}, keep), ({0: a_whole}, top_moved), ({4: np.roll(mean, 1)}, keep)])
    for kind, text, (rejected, read) in zip(("play", "play", "control", "control"), (
            "with the found g_0 and a false top digit", "with the found g_4", "with the vector that the control on whole hashes found",
            "with another vector for g_4"), seen):
        report(kind, f"later batches, the coordinator alone, {text}: {read} of {rejected} rejected responses read",
               read == rejected > 0 if kind == "play" else read > 0)
