"""Steps 1 to 3 of key generation in the ring (proofs/serac-variants-joined.md, section 3), under a check that runs: the first three rows of Table 2 there.

Run:  python3 serac_ring_lines.py   (about a minute)

Five holders, two of them corrupt, make s1 from trits, mask its 256 lines by numbers of three dealers, and add these in bits. Points, pads, gates, the link, the folds and Verdict are real.
The supply is that of the engine on seeds (_seed_engine.py), where the text has dealt values: dealers enter their numbers as inputs, and a wire holds one bit. Steps 4 to 7 do not run, so a pass here is no stored key (moulin_variants_keys.py runs steps 4 to 6, with the tie tested on values).
A move reads replies and the numbers of the cheaters. The judge reads the points that the holders put out, and for the count of second names all numbers as they were entered.
"""
import sys

from _seed_programs import *

N, f, n, C0, BAD = 5, 2, 256, 2 ** 20 - 8191, (1, 2)
rng, done = np.random.default_rng(8), []
GROUP = [np.flatnonzero(np.arange(n) // 3 % N == t) for t in range(N)]      # three lines have one set of dealers, and the sets turn
DEALERS = [tuple(sorted((t + i) % N + 1 for i in range(f + 1))) for t in range(N)]


def say(text, ok):
    done.append(bool(ok))
    print("ok  " if ok else "FAIL", text, flush=True)


def prog(s):
    c0 = C0 - 2 ** 20 * ("the offset" in s.drop)
    own = lambda d, t: s.entry[d][GROUP[t]] * (d in BAD or "a number from each dealer" not in s.drop)
    s.start_link(s.prep)
    V = {(t, d): s.number(("V", t, d), d, len(GROUP[t]), lambda t=t, d=d: own(d, t), [1 << i for i in range(23)]) for t in range(N) for d in DEALERS[t]}
    a = yield from trits(s, "s1", 10 * n)
    s1 = (3 * a[:5 * n] + a[5 * n:]) % Q
    Y = ((s1.reshape(n, 5) + 4) * 16 ** np.arange(5)).sum(1) % Q
    D = [s.sum(("D", t), len(GROUP[t]), DEALERS[t], lambda j, t=t: -own(j, t), (Y[GROUP[t]] + c0) % Q, Q, lambda d: d, Q, lambda msgs: sum(msgs) % Q) for t in range(N)]
    yield
    ops, reply = np.zeros((f + 2, 25, n), np.uint8), np.zeros(n, np.int64)
    for t in range(N):
        reply[GROUP[t]] = D[t].e
        for i, d in enumerate(DEALERS[t]):
            ops[i][:23, GROUP[t]] = cols(V[t, d])
        if "the tie" not in s.drop:
            s.ties.append((("tie", t), (Y[GROUP[t]] + c0 - D[t].e) % Q, [(V[t, d], lambda lam: lam) for d in DEALERS[t]]))
    ops[-1][:23] = bits(reply, 23)

    def fold():
        T = yield from adder(s, "sum", [list(x) for x in ops], 25)
        top, zero = T[23:], 0 * T[0]
        return (yield from adder(s, "fold", [T[:20], [1 ^ x for x in top] + [zero + 1] * 11 + top + [zero] * 5], 20))
    digits = (yield from par(fold(), s.link()))[0]
    return dict(s1=s1, Y=Y, digits=np.array(digits), reply=reply)


def play(seed, drop=(), shift=0):
    """Gives the honest holders that pass, where the others stop, the lines with false digits, those whose fold is its residue plus q, and the coefficients of s1 that the cheaters read."""
    keys, rng, seen = Keys(N, f, seed), np.random.default_rng(seed), {}
    entry = {j: rng.choice([2 ** 23 - 1, Q, int(rng.integers(2 ** 23))], n) if j in BAD else rng.integers(0, Q, n) for j in keys.all}      # cheaters leave the subset under q

    def move(stage, sent, reply, party):
        for e in reply.values() if isinstance(stage, int) else ():
            if ("D", 0) in e:
                e["D", 0][0] = (e["D", 0][0] + shift) % Q
    out, _ = run(keys, keys.request(keys.all), prog, drop=drop, entry=entry, move=move)
    good = [j for j in keys.all if j not in BAD and not isinstance(out[j], str)]
    if len(good) <= f:
        return len(good), sorted({x for j, x in out.items() if j not in BAD and isinstance(x, str)}), None, None, None
    read = lambda ring, get: value(ring, {j: get(out[j]) for j in good}, good)
    s1, Y, digits, reply = (read(P, lambda o: o.s1) + 4) % Q - 4, read(P, lambda o: o.Y), word(read(B, lambda o: o.digits.ravel()).reshape(20, n)), out[good[0]].reply
    mine, total = np.zeros(n, np.int64), reply.copy()
    for t in range(N):
        mine[GROUP[t]] = sum(entry[d][GROUP[t]] for d in DEALERS[t] if d in BAD)
        total[GROUP[t]] += sum(entry[d][GROUP[t]] * (d in BAD or "a number from each dealer" not in drop) for d in DEALERS[t])
    guess = (reply + mine - C0) % Q
    assert abs(s1).max() <= 4
    return len(good), [], int((digits != Y).sum()), int(((digits != Y) & (total % 2 ** 23 + 8191 * (total >> 23) >= Q)).sum()), int(((guess[:, None] >> 4 * np.arange(5) & 15).ravel() - 4 == s1).sum())


x = [play(seed) for seed in (1, 2, 3)]
say(f"all rules, three runs: {[r[0] for r in x]} of 3 honest holders pass, {[r[2] for r in x]} lines have false digits, and the cheaters' guess from D' meets {[r[4] for r in x]} of 1,280 coefficients of s1 (a fixed guess in [-4, 4] meets about 142)",
    all(r[0] == 3 and r[2] == 0 and r[4] < 190 for r in x))
y = [play(seed, ("a number from each dealer",)) for seed in (1, 2, 3)]
say(f"honest dealers enter zeros for their numbers, and send their terms: {[r[0] for r in y]} pass, {[r[2] for r in y]} lines have false digits, and the same guess meets {[r[4] for r in y]}", all(r[0] == 3 and r[2] == 0 and r[4] == 1280 for r in y))
x, y, z = ([play(seed, drop, shift) for seed in (4, 5, 6)] for drop, shift in (((), 256), (("the tie",), 256), (("the tie",), 0)))
say(f"D' is raised by 256 on one line: under all rules {[r[0] for r in x]} pass (stop at {', '.join(x[0][1])}); with no tie {[r[0] for r in y]} pass, and {[r[2] for r in y]} lines have digits that differ from Y; with no tie and no lie {[r[2] for r in z]}",
    all(r[:2] == (0, ["Verdict"]) for r in x) and all(r[0] == 3 and r[2] == 1 for r in y) and all(r[0] == 3 and r[2] == 0 for r in z))
y = [play(seed, ("the offset",)) for seed in (1, 2, 3)]
say(f"the offset lacks its 2^20, on the seeds of the first line: {[r[0] for r in y]} pass, {[r[2] for r in y]} lines have false digits, {[r[3] for r in y]} of them by a second name of the fold", all(r[0] == 3 and r[3] > 0 for r in y))
print(f"{sum(done)} of {len(done)} checks hold")
sys.exit(not all(done))
