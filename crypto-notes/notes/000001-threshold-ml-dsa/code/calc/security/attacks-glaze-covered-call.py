"""Glaze on samples with a covered call: a lock on the sums of a proof shows all digits of a verifier, and then it opens on a false score.

Run: python3 attacks-glaze-covered-call.py      (needs the packages of ../requirements.txt; about a minute on four cores)
Models: the proof of a score of proofs/glaze-lasting-samples.md (sections 2 and 6) from one prover to one verifier, on row 142 and at the constants of its Table 1:
20 columns, digits of 11 bits, 577 samples, counters, both hashes, the column test and the check of degree 4. The code is that of variants/_lasting_samples_full.py.
Ideal: the store is dealt, and no session runs, so there is no tag, path, salt, node, window or Check. Each call has a new name, and the net draws its challenge, rotation, shifts and link weights.
The response is a stand-in for the sum of all responses, 1,792 values at the width of the row.
The rule: the verifier compares the hash of the proof with its own sums before its response leaves, and a miss marks the prover.
The idea that drops it: the response leaves with no verdict and no mark, under a pad from a hash of the sums that the verifier expects.
In one form these are all sums of the proof. In the other they are U_0 alone, which the verifier can form before the masks of the column test and their sums have come.
The move. The prover gives one mask a long noise and picks the counters so that in each column the key is one more just if the digit passes a threshold.
It tries all patterns of keys against the lock, and a pad is right if it leaves the response short. So each call halves the range of each digit, on 2^20 tries.
A longer noise would cut each range into more parts, for fewer calls on more tries, which is not played. With the digits the prover runs the code of the verifier on its own secret and tags,
which gives the pad for a proof on a false score. Controls: the same calls under the rule, and the false score with one wrong digit.
"""
import copy
import itertools
from multiprocessing import get_context
from types import SimpleNamespace

from _glaze_samples_quick import *

RULE, CELL, MOST, WIDTH, LAST = "the test before the response", Q2 // P, 1 << 22, 105000, 560
STEP, PUBLIC = CELL // SHIFTS, ("row", "spec", "c", "turn", "o1", "o2", "shift", "c_t", "lam")
pad = lambda x, n: np.frombuffer(hashlib.shake_256(b"lock" + x).digest(4 * n), np.uint32).astype(np.int64) % q
statement = lambda sid, st: flow(64, "statement", sid, st["c"], st["o"], st["l"])
locked = lambda net, first, sums, U0: ("proof", first, sums, U0) if net.all else ("lock", first, U0)
short = lambda z: int((cen(z, q) ** 2).sum()) < len(z) * (1.5 * WIDTH) ** 2


class Verifier(Holder):
    @step("nonce")
    def greet(s, nonce):
        s.need(unmarked=not s.marks)
        own = s.fresh(64)
        s.S, s.sid = [0, 1], H("sid", own, nonce)
        return own

    def expected(s, score, link, pub, y):
        """The hash of the proof and the hash of the lock, from the own keys."""
        st = dict(s.net.public[s.sid], o=score, l=link, z=list(pub[2]))
        name, d = statement(s.sid, st), obj(s.net.samples.digits(1, 0))
        first = flow(64, "first", name, pub)
        st["G"] = projections(name, pub[0], pub[1])
        keys = s.keyed_on(1, P, [("leaf", 0, pub[0]), ("call", 0, pub[1]), ("call", 66, pub[3]), ("masks", 0, y[0])], y[1])
        cw, t = column_weights(first, 1, 0, y[0], y[1], keys.shape[1]), joined(keys)
        U0 = rel.solve(named(t, st), joined(d[:, None])[0], st, obj(small(2000, first)).reshape(400, 5), lifted(t[-20:-5]), y[3])
        sums = (keys.dot(cw.T) - np.outer(d, y[2])) % P
        return flow(64, "proof", first, sums, U0), flow(64, *locked(s.net, first, sums, U0))

    @step("score", "link", "pub", "y")
    def answer(s, score, link, pub, y):
        s.need(counts=[len(v) for v in (*pub, y[0], y[2])] == [400, 66, 59, 91, 20, 5] and y[3].shape == (3, 5) and y[1][0].shape == (COLS, 21),
               ranges=all(below(v, 1 << 59) for v in (pub[0], pub[1], pub[3], y[0])) and below(y[1][0], SHIFTS) and below(y[2], P) and below(y[3], P), z=rel.in_width(pub[2]) and rel.short(pub[2]))
        x, z = s.expected(score, link, pub, y), np.rint(s.net.rng.normal(0, WIDTH, 1792)).astype(np.int64)
        s.net.left.append(z % q)
        if not s.keeps(RULE):
            return (z + pad(x[1], len(z))) % q
        s.marked({1: y[4] == x[0]})
        return z % q


def runs(N, x, lo, hi):
    """The digits from lo to hi in runs of equal key, for a number N and a noise x: (first digit, key less the key at lo)."""
    out, d, base = [], lo, (N + lo * x) // CELL
    while d <= hi:
        at = (N + d * x) // CELL
        out.append((d, at - base))
        edge = (at + (x > 0)) * CELL - N
        d = max(d + 1, -(-edge // x) if x > 0 else edge // x + 1)
    return out


def scene(net, sid):
    """The values of the prover for a call, with the public ones, which the net keeps for the verifier."""
    st = rel.scene(ROW, net.rng)
    net.public[sid] = {n: st[n] for n in PUBLIC}
    return st


class Prover(Holder):
    """It reads its own secret and tags, and no digit."""

    def edge(s, m, ctr, tags, lo, hi):
        """A mask of the last chunk goes to an edge: one of the column test, or one that U_0 reads with no digit. It gives the number of this mask and, by column, the runs of digits with their change of the key."""
        k, part = s.net.samples, [(m["part"][0], 3, 17)]
        N, noise = k.dots(part, k.tags(1, 0)), cen(centre(m["top"][3:], P) - k.dots(part, k.s(1)[None])[0] - CELL * m["w"][3:], Q2)
        shift, size, best = order(np.arange(SHIFTS)), np.array(hi) - lo + 1, None
        pos, x = ((N % CELL).astype(float) / CELL)[:, None, :] + (shift * (STEP / CELL))[None, :, None], noise.astype(float) / CELL
        a, b = (np.array(v, float)[:, None, None] * x for v in (lo, hi))
        still = (np.floor(pos + a + 1e-9) == np.floor(pos + b - 1e-9)) & (np.floor(pos + a - 1e-9) == np.floor(pos + b + 1e-9))
        whole, wide = np.prod(size.astype(object)) <= MOST, 2**15 // max(size)
        for at, move in itertools.product(range(12, 17) if s.net.all else range(2), [2**15] if whole else [v for v in range(-wide, wide + 1) if abs(v) >= wide / 3][::max(1, wide // 24)]):
            y, good = x[at] + move / 2**15, np.delete(still, at, 2).all(2)
            a, b = (pos[:, :, at] + np.array(v)[:, None] * y for v in (lo, hi))
            cuts, low = abs(np.floor(b) - np.floor(a)), np.clip(np.ceil((np.floor(a) + (y > 0) - a) / y), 0, size[:, None]) / size[:, None]
            gain = np.where(good & (cuts == size[:, None] - 1 if whole else cuts <= 1), -abs(low - 0.5) * (cuts == 1) - (cuts == 0), -9)
            if best is None or gain.max(1).sum() > best[0]:
                best = gain.max(1).sum(), at, move, gain.argmax(1)
        _, at, move, t = best
        m["top"][3 + at] += move
        noise[at] += move << CUT[P]
        M = N + obj(shift[t])[:, None] * STEP
        ctr[0][:, 20], tags[:, LAST:] = t, (M + obj(lo)[:, None] * noise) // CELL % P
        assert all((M[c, i] + lo[c] * noise[i]) // CELL == (M[c, i] + hi[c] * noise[i]) // CELL for c in range(COLS) for i in range(17) if i != at)
        return 3 + at, [runs(M[c, at], noise[at], lo[c], hi[c]) for c in range(COLS)]

    def prove(s, h, ranges=None, move=0):
        """A call. It gives the message, the reply, and what the tries on the lock need."""
        rng, nonce, mid = s.net.rng, s.net.rng.bytes(64), {}
        own = h.greet(nonce=nonce)
        if own is None:
            return None
        s.S, s.sid = [0, 1], H("sid", own, nonce)
        st = scene(s.net, s.sid)
        w, _ = rel.witness(st, rng)
        x, name = s.sample(P, obj(v for n in ("a", "kappa", "bits", "E", "mu") for v in w[n]) % P, "leaf"), statement(s.sid, dict(st, o=(st["o"] + move) % P))

        def matrix_(y, w):
            mid.update(s.sample(P, obj([*y, *w["e"], *w["g"]]) % P, "call"))
            return projections(name, x["top"], mid["top"])
        w, _ = rel.witness(st, rng, E=w["E"], mu=w["mu"], r=w["r"][0], o=st["o"], matrix=matrix_)
        st["o"] = (st["o"] + move) % P
        later, m = s.sample(P, obj(v for n in LATER for v in w[n]) % P, "call", 66), s.sample(P, obj(small(20, s.fresh())), "masks")
        pub = x["top"], mid["top"], obj(st["z"]), later["top"]
        first, (ctr, tags) = flow(64, "first", name, pub), s.tagged(0, [x, mid, later, m])
        found = ranges and s.edge(m, ctr, tags, *ranges)
        cw, t = column_weights(first, 1, 0, m["top"], ctr, tags.shape[1]), joined(tags)
        U = rel.prove(w, named(t, st), st, obj(small(2000, first)).reshape(400, 5), lifted(t[-20:-5]), m["w"][:15].reshape(3, 5))
        sums = tags.dot(cw.T) % P
        msg = dict(score=int(st["o"]), link=st["l"], pub=pub, y=(m["top"], ctr, cw.dot(np.concatenate([v["w"] for v in (x, mid, later, m)])) % P, np.array(U[1:]), flow(64, "proof", first, sums, U[0])))
        return msg, h.answer(**msg), (found, first, sums, U[0])


def tries(job):
    """The patterns that begin with these choices. It gives those whose pad leaves the first 16 values short."""
    head, texts, tail, z, begin = job
    got, rest = [], texts[len(begin):]

    def walk(h, c):
        for t in rest[c]:
            g = h.copy()
            g.update(t)
            if c + 1 < len(rest):
                walk(g, c + 1)
            else:
                g.update(tail)
                got.append(hashlib.shake_256(b"lock" + g.digest(64)).digest(64))
    walk(hashlib.shake_256(head + b"".join(t[i] for t, i in zip(texts, begin))), 0)
    v = cen(z - np.frombuffer(b"".join(got), np.uint32).reshape(-1, 16).astype(np.int64) % q, q)
    return [begin + tuple(int(i) for i in np.unravel_index(n, [len(t) for t in rest])) for n in np.flatnonzero(abs(v).max(1) < 6 * WIDTH)]


def unlock(net, reply, found, first, sums, U0, workers):
    """The pattern of keys under which the lock opens, or None. A list of texts holds all values of one column of sums, or of one coefficient of U_0, which four columns move."""
    (mask, parts), last = found, sums if net.all else U0
    head, tail = (x.encode() for x in repr(plain(locked(net, first, sums, U0))).split(", ".join(map(str, last.flat))))
    if net.all:
        groups = [[c] for c in range(COLS)]
        value = lambda g, x: ", ".join(str((v + parts[g][x[0]][1] * (i == mask - 15)) % P) for i, v in enumerate(sums[g]))
    else:
        groups = [list(range(4 * ((e - mask) % 5), 4 * ((e - mask) % 5) + 4)) for e in range(5)]
        value = lambda g, x: str((U0[g] + sum(parts[c][i][1] << 11 * (c % 4) + (c // 4 + mask > 4) for c, i in zip(groups[g], x))) % P)
    picks = [list(itertools.product(*[range(len(parts[c])) for c in cs])) for cs in groups]
    texts = [[(value(g, x) + ", " * (g + 1 < len(groups))).encode() for x in xs] for g, xs in enumerate(picks)]
    for hits in workers.imap(tries, [(head, texts, tail, reply[:16], x) for x in itertools.product(*[range(len(t)) for t in texts[:len(texts) // 4]])]):
        for x in hits:
            if short(reply - pad(hashlib.shake_256(head + b"".join(t[i] for t, i in zip(texts, x)) + tail).digest(64), len(reply))):
                return [i for _, i in sorted((c, i) for g, n in enumerate(x) for c, i in zip(groups[g], picks[g][n]))]


def world(seed, drop, every=True):
    net = Net(seed, drop)
    disk = SimpleNamespace(root=net.rng.bytes(32), name=net.rng.bytes(16), f=SimpleNamespace(Q=CELL))
    net.samples, net.public, net.left, net.all = Quick(disk), {}, [], every
    h, j = Verifier(net, 0, disk), Prover(net, 1, disk)
    j.corrupt = True
    return net, h, j


def search(h, j, workers):
    """Calls until all digits are known or a call is refused. It gives the ranges, the calls and the largest count of patterns."""
    lo, hi, calls, most = [-1024] * COLS, [1023] * COLS, 0, 0
    while lo != hi and calls < 14 and (x := j.prove(h, (lo, hi))):
        calls, parts = calls + 1, x[2][0][1]
        most = max(most, int(np.prod([len(v) for v in parts], dtype=object)))
        for c, i in enumerate(x[1] is not None and unlock(j.net, x[1], *x[2], workers) or ()):
            lo[c], hi[c] = parts[c][i][0], parts[c][i + 1][0] - 1 if i + 1 < len(parts[c]) else hi[c]
    return lo, hi, calls, most


def false_score(net, h, j, digits):
    """Whether the lock opens on a score that lies one nat too high."""
    msg, reply, _ = j.prove(h, move=round(1 / rel.UNIT))
    twin = copy.copy(j)
    twin.i, twin.net = 0, SimpleNamespace(public=net.public, samples=Quick(j.disk), all=net.all)
    twin.net.samples.digits = lambda *_: np.array(digits)
    return ((reply - pad(Verifier.expected(twin, **msg)[1], len(reply))) % q == net.left[-1]).all()


if __name__ == "__main__":
    ok = []

    def check(good, text):
        ok.append(bool(good))
        print("ok  " if good else "FAIL", text, flush=True)
    with get_context("fork").Pool(4) as workers:
        net, h, j = world(1, [])
        check(net.samples.agrees() and j.prove(h)[1] is not None and j.prove(h, move=round(1 / rel.UNIT))[1] is None and h.marks == {1},
              "under the rule an honest proof passes, and a score that is one nat too high is refused with a mark (the slack is %.3f nat)" % (ROW.slack * rel.UNIT))
        for seed, every, text in ((1, True, "all sums"), (2, False, "U_0 alone")):
            net, h, j = world(seed, [RULE], every)
            lo, hi, calls, most = search(h, j, workers)
            check(lo == hi == list(net.samples.digits(1, 0)), "a lock on %s: %d calls show all 20 digits, on 2^%.1f patterns a call at most" % (text, calls, np.log2(most)))
            check(false_score(net, h, j, lo) and not false_score(net, h, j, [lo[0] + 1] + lo[1:]), "with the digits this lock opens on a score that is one nat too high; control, with one wrong digit it stays shut")
        worlds = [world(2, [], every) for every in (True, False)]
        check(all(search(h, j, workers)[2] == 1 and h.marks == {1} and net.refused[0][2] == "column test" for net, h, j in worlds),
              "control, under the rule: with either mask at an edge the first call fails the digit test, with a mark, and no second call is taken")
    print("all checks pass" if all(ok) else "FAILED")
    sys.exit(0 if all(ok) else 1)
