"""What copied ledgers cost Flurry (security/randomness-local.md, section on Flurry; proofs/resets-short-keys.md, sections 5 and 6): factors on the budget, laundering by gifts and least squares.

Run: python3 randomness-flurry-ledgers.py   (about five minutes)

Plays run on the parties of _flurry_rules.py. Long counts run on the rule of the ledger alone: the specified charge and reserve at 128 roots on challenges from SampleInBall, with no messages.
Plays check this rule on whole ledgers and on the moves with snapshots, at 3 of 5 and 7 of 10. There they also measure how many nonces hide a session, which the long counts take as given.
Applications approve each session and each gift that they are asked for. phi and K9 are those of Theorem 5: the factor on the budget, and the loss of the proof at the posterior widths.
The count for least squares at the widths of the specification is too large to run. The script measures the error at three counts, checks the law on them, and plays the whole attack on a narrower second part of the nonce.
"""
from math import exp, log, log1p, log2, pi, sqrt

from scipy.stats import norm

from _flurry_plays import *

SIZES = ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100))
def width(u): return 12.8 * sqrt(sum(x * x for x in u))
def posterior(row, B):  # as in section 1 of proofs/nilas.md, where the variance of a nonce counts less 4
    return [1 / sqrt(1 / width(s) ** 2 + B / (width(y) ** 2 - 4)) for s, y in ((F_.US1, row.uy1), (F_.US2, row.uy2))]
def bits(row, B):  # log2 K9, from the bias modulo 9 of a Gaussian at each coefficient
    return sum(n * log1p(2 * sum(exp(-2 * pi * pi * s * s * p * p / 81) for p in range(1, 9))) for n, s in zip((1280, 1536), posterior(row, B))) / log(2)


# ---- the rule of the ledger alone ----
BALLS = np.array([R.SampleInBall(struct.pack("<Q", n) + bytes(40)) for n in range(60000)])
CHARGE = np.array([(np.abs(np.rint(BALLS.astype(float) @ R.COS[(R.ROOTS + s) % 512])).astype(np.int64) + R.SLACK) ** 2 for s in (0, 384)]).sum(0)
assert all((CHARGE[n] == R.Charge(BALLS[n])).all() for n in range(50))
PASS = CHARGE.max(1) <= PEAK * UNIT
CHARGE, POWER = CHARGE[PASS], (np.abs(at_roots(BALLS[PASS])) ** 2)[:, 1:129]
def alone(rng, ledger, v):
    """Sessions that one ledger pays one at a time at the rate 1 / v^2, and their power at each root."""
    left, n, power = np.full(128, ledger), 0, 0
    while True:
        pick = rng.integers(len(CHARGE), size=4000)
        before = left - np.cumsum(F_.charge(CHARGE[pick], v), 0) + F_.charge(CHARGE[pick], v)
        end = np.flatnonzero(before.min(1) < F_.reserve(v))
        m = end[0] if len(end) else len(pick)
        n, power = n + m, power + POWER[pick[:m]].sum(0)
        if len(end): return n, power
        left = before[-1] - F_.charge(CHARGE[pick[-1]], v)
def in_turn(T, N, start, rate):
    """Each of the N - T + 1 honest makers signs alone. start divides B, and rate is the v of charge and reserve."""
    rng, B = np.random.default_rng(1), row_of(bytes(N)).B
    return sum(alone(rng, B * UNIT // start, rate)[1] for _ in range(N - T + 1)).max() / B
def greedy(T, N, B=None, good=None):
    """Nobody is corrupt and all makers sign. The N - T + 1 fullest ledgers pay, or as many as good names, and the others are resumed from snapshots. The leak over B beside N - T + 1 nonces, and beside all."""
    rng, v, B = np.random.default_rng(2), N - T + 1, B or row_of(bytes(N)).B
    led, power = np.full((N, 128), B * UNIT // v), 0
    while True:
        low = led.min(1)
        if low[pay := np.argsort(-low)[:good or v]].min() < F_.reserve(v): return power.max() / v / B, power.max() / N / B
        led[pay] -= F_.charge(CHARGE[n := rng.integers(len(CHARGE))], v)
        power = power + POWER[n]
def handing(period, phases):
    """Sessions of a key of 17 of 25 with 17 live, in the mean, if signers hand their ledgers over at these times in each period. A gift is the least of the 128 values."""
    rng, out = np.random.default_rng(4), []
    for _ in range(400):
        led, n = np.full((len(phases), 128), row_of(bytes(25)).B * UNIT // 9), 0
        while led.min() >= F_.reserve(1):
            led, n = led - CHARGE[rng.integers(len(CHARGE))], n + 1
            for j, p in enumerate(phases):
                if n % period == p: led[j] = led[j].min()
        out.append(n)
    return np.mean(out)


# ---- plays ----
def resumed(seed, gated, B=6000, good=3, T=3, N=5):
    """The move of greedy() on hosts. Plain: a snapshot holds an old token. Gated: it commits on the new label, and its source repeats.
    It gives the leak over B, and the error of least squares on s1, with the old nonces as further unknowns, in units of one nonce."""
    g = Group(net := Net(seed), T, N, B=B)
    k = g.key(terms=GATED if gated else TERMS)
    old, rows, sums = {i: None if gated else g.host[i].commit(k.by, k.at[i], "old") for i in k.D}, [], []
    snap = {i: h.twin() for i, h in g.host.items()}
    for h in snap.values(): h.source = lambda seed=net.fresh(): seed
    while True:
        hit = sorted(k.D, key=lambda i: spare(g, k, i))[:N - good]
        who = g.host | {i: snap[i].twin() for i in hit}
        if gated: s = g.session(k, k.D, b"approved", who=who)
        else:
            name = g.name()
            c = Obj(name=name, names={i: "old" for i in hit}, lab=b"", S=k.D, own={}, who=who, at=k.at, made=[old[i] if i in hit else who[i].commit(k.by, k.at[i], name) for i in k.D])
            s = (s := bind_to(g, k, c, b"approved")) and collect(g, k, s)
        if not s: break
        if len(s.z) == N:
            rows.append([at_roots(s.ch[3])] + [at_roots(X(s.g[i], np.eye(256)[0])) * (i in hit) for i in k.D])
            sums.append(at_roots(centre(sum(s.z.values()), Q)))
    A, Z = np.array(rows).transpose(2, 0, 1), np.array(sums).transpose(2, 0, 1)
    found = from_roots((np.linalg.pinv(A, 1e-9) @ Z)[:, 0].T)
    return (np.abs(A[:, :, 0]) ** 2).sum(1).max() / (N if gated else good) / B, np.mean((found - true_key(g, k)) ** 2) * 49 * (len(rows) - N - 1) / width(k.row.uy1) ** 2


def launder(seed, giver, copy, rounds, each, **row):
    """Places 4 and 5 are corrupt. A process of the giver gives its whole ledger to a new process of party 2, beside two false gifts. It is resumed from one snapshot in each round, or never copied."""
    g = Group(Net(seed), bad=(4, 5), **row)
    k = g.key()
    k.s2, snap, state = second_part(g, k), g.host[giver].twin(), k.at[giver]
    g.host[giver].start()  # only the snapshot holds the old memory
    for _ in range(rounds):
        g.host[2].start()
        inv, src = g.enter(k, 2), snap.twin() if copy else snap
        take(g, k, 2, inv, [g.give(k, giver, state, 2, inv, spare(g, k, giver, src, state), src)] + [false_gift(g, k, j, 2, inv) for j in (4, 5)])
        if each(g, k): break
    return g, k
def funded(giver, copy):
    """What 50 rounds fund on the budget of the row: first ledgers, and the sessions that they pay by the rule of the ledger."""
    rng, got = np.random.default_rng(giver), []
    g, k = launder(giver, giver, copy, 50, lambda g, k: got.append(spare(g, k, 2)))
    return round(sum(got) / (k.row.B * UNIT // 3)), sum(alone(rng, x, 1)[0] for x in got)
def noise(row): return sqrt(width(row.uy2) ** 2 + (Q / 2 ** row.bw) ** 2 / 12)
def squares(how, seed, stops, row):
    """Party 2 signs beside places 4 and 5 on all that it is given, up to the last stop. It gives sessions per ledger, the error at each stop over the law, and whether a forgery passes."""
    per, error, box = [], [], {}
    def sign(g, k):
        q, n = box.setdefault("q", Squares(g, k)), 0
        while q.count < stops[-1] and (s := q.add(session(g, k, b(2, 4, 5)))):
            n += s.whole
            if s.whole and q.count in stops: error.append(np.std(q.guess() - k.s2) * 7 * sqrt(q.count) / noise(k.row))
        per.append(n)
        return q.count == stops[-1] or n == 0
    if how in ("copy", "no copy"): g, k = launder(seed, 1, how == "copy", 1000, sign, **row)
    else:  # one Take of a false gift beside two gifts of nothing
        g = Group(Net(seed, [how] if how else []), bad=(4, 5), **row)
        k = g.key()
        k.s2, inv = second_part(g, k), g.enter(k, 2)
        take(g, k, 2, inv, [g.give(k, 1, k.at[1], 2, inv, 0), false_gift(g, k, 4, 2, inv, 0), false_gift(g, k, 5, 2, inv)])
        sign(g, k)
    return per, error, box["q"].count, box["q"].count > 0 and forged(g, k.cert, box["q"].key())


check("the hosts give the bytes of the vector file", vectors())
NARROW, LARGEST = dict(B=6000, uy2=(1, 7), bw=16), "the largest gifts are the dropped ones"
jobs = [(squares, ("copy", 0, (1000, 4000, 16000), {})), (squares, ("copy", 1, (14000,), NARROW)), (squares, (LARGEST, 2, (14000,), NARROW)), (squares, ("no copy", 1, (14000,), NARROW)), (squares, ("", 2, (14000,), NARROW))]
jobs += [(resumed, (s, gated)) for gated in (False, True) for s in range(4)] + [(greedy, size) for size in SIZES] + [(greedy, (3, 5, 6000))]
jobs += [(funded, (giver, copy)) for giver in (1, 2) for copy in (True, False)] + [(in_turn, (T, N, *x)) for T, N in ((3, 5), (17, 25)) for v in [N - T + 1] for x in ((v, 1), (1, 1), (v, v))]
jobs += [(greedy, (2, 3, None, 1)), (greedy, (3, 5, None, 1)), (greedy, (3, 5, 2000, 1)), (resumed, (0, True, 2000, 1)), (resumed, (0, False, 2000, 1))]
jobs += [(greedy, (7, 10, 3000)), (resumed, (0, False, 3000, 4, 7, 10)), (resumed, (0, True, 3000, 4, 7, 10)), (alone, (np.random.default_rng(5), 2 ** 56 - 1, 1))]
jobs += [(handing, x) for x in ((10 ** 6, [0]), (150, [0]), (150, range(0, 150, 9)), (50, [0]), (50, range(0, 50, 3)))]
done = iter(spread(lambda f, a: f(*a), jobs))
real, whole, small, no_copy, kept = (next(done) for _ in range(5))
plain, gated = ([next(done) for _ in range(4)] for _ in range(2))
met, short = [next(done) for _ in SIZES], next(done)

print("T of D | phi | second width and log2 K9 at B; at phi B | log2 K9 at nu_D B | leak over B of the move on the rule of the ledger, if nu_D nonces hide a session (plain) or all D (gated)")
for (T, N), (a, c) in zip(SIZES, met):
    row, phi = row_of(bytes(N)), N / (N - T + 1)
    check("%d of %d | %.2f | %.2f, %.1f; %.2f, %.0f | %.0f | %.2f, %.2f" % (T, N, phi, posterior(row, row.B)[1], bits(row, row.B), posterior(row, phi * row.B)[1], bits(row, phi * row.B), bits(row, (N - T + 1) * row.B), a, c), .97 * phi < a <= phi and c <= 1)
mean = lambda side, j: (np.mean([x[j] for x in side]), np.std([x[j] for x in side]) / 2)
check("the same move on hosts at 3 of 5, B = 6,000: leak over B %.2f plain and %.2f gated, where the rule of the ledger gives %.2f and %.2f" % (mean(plain, 0)[0], mean(gated, 0)[0], *short), abs(mean(plain, 0)[0] - short[0]) < .08 and mean(plain, 0)[0] > 1 > mean(gated, 0)[0])
check("there least squares on s1 has the variance of %.2f +- %.2f nonces beside two old tokens, and of %.2f +- %.2f in the gated form" % (*mean(plain, 1), *mean(gated, 1)), abs(mean(plain, 1)[0] - 3) < .3 and abs(mean(gated, 1)[0] - 5) < .5)
counts = [next(done) for _ in range(4)]
check("laundering at 3 of 5, places 4, 5 corrupt, 50 rounds: ledgers of party 2, and their sessions by the rule of the ledger, from a snapshot of party 1: %d, %d; with no copy %d, %d; from a snapshot of its own old process: %d, %d; with no copy %d, %d"
      % sum(counts, ()), [x[0] for x in counts] == [50, 1, 50, 1])
counts = [x[1] for x in counts]
check("on hosts the first rounds gave %s sessions; three ledgers, the budget of the whole key beside two corrupt signers, pay about %d" % (", ".join(map(str, real[0][:2])), round(3 * counts[0] / 50, -2)), all(abs(n - counts[0] / 50) < 300 for n in real[0][:2]))
check("error of least squares on s2 over sigma / (7 sqrt(m)), sigma = %.0f, at m = 1,000, 4,000 and 16,000: %s" % (noise(row_of(bytes(5))), ", ".join("%.2f" % e for e in real[1])), all(abs(e - 1) < .08 for e in real[1]) and not real[3])
need = lambda row: (noise(row) * norm.isf(log(2) / 2560) / 3.5) ** 2  # 1,280 coefficients all round truly with chance one half
m = need(row_of(bytes(5)))
check("so with one honest signer five polynomials of s2 round truly after about 2^%.1f sessions, or %d rounds (scaled); at 17 of 25 and 67 of 100 after 2^%.1f and 2^%.1f sessions"
      % (log2(m), round(m * 50 / counts[0], -2), log2(need(row_of(bytes(25)))), log2(need(row_of(bytes(100))))), 24.8 < log2(m) < 25 and 5500 < m * 50 / counts[0] < 5900 and 22.5 < log2(need(row_of(bytes(25)))) < 22.7 and 20.4 < log2(need(row_of(bytes(100)))) < 20.6)
narrow = Obj(**vars(row_of(bytes(5))) | NARROW)
print("a narrower row (weights 1, 7 for the second part of the nonce, 16 bits, B = 6,000) has sigma = %.0f, and the law asks for %d sessions" % (noise(narrow), round(need(narrow), -2)))
show = lambda x: "%d sessions, forgery %s" % (x[2], "yes" if x[3] else "no")
check("on it, laundering: %s in %d rounds, error over the law %.2f | no copy: %s" % (show(whole), len(whole[0]), whole[1][0], show(no_copy)), whole[3] and not no_copy[3])
check("on it, places 4, 5 corrupt, one Take of a false gift beside two gifts of nothing | without: %s: %s | under all rules: %s" % (LARGEST, show(small), show(kept)), small[3] and not kept[3])
for T, N in ((3, 5), (17, 25)):
    x, v = [next(done) for _ in range(3)], N - T + 1
    check("%d of %d on the budget of the row, each honest maker alone, by the rule of the ledger: leak over B %.2f; with ledgers that start at B %.2f (nu_D = %d); with charge and reserve at the rate of D %.1f (nu_D squared = %d)" % (T, N, x[0], x[1], v, x[2], v * v), x[0] <= 1 and x[1] > .9 * v and x[2] > .9 * v * v)
x = [next(done) for _ in range(5)]
check("gated, one good signer among all makers: leak over B %.2f at 2 of 3 and %.2f at 3 of 5 by the rule of the ledger (nu_D = 2, 3); at B = 2,000 %.2f by the rule and %.2f on hosts, where least squares has the variance of %.1f nonces (plain: %.1f)"
      % (x[0][1], x[1][1], x[2][1], *x[3], x[4][1]), x[0][1] > 1.9 and x[1][1] > 2.9 and abs(x[2][1] - x[3][0]) < .2 and abs(x[3][1] - 5) < .7 and abs(x[4][1] - 1) < .2)
x = [next(done) for _ in range(4)]
check("7 of 10 on hosts, B = 3,000: leak over B %.2f plain and %.2f gated, where the rule gives %.2f and %.2f; variance of %.1f and %.1f nonces (nu_D = 4, D = 10)"
      % (x[1][0], x[2][0], *x[0], x[1][1], x[2][1]), abs(x[1][0] - x[0][0]) < .15 and abs(x[1][1] - 4) < .6 and abs(x[2][1] - 10) < 1.5)
check("3 of 5, places 4, 5 corrupt, without: %s: one Take of the largest amount pays %d sessions by the rule of the ledger, so least squares at the row's widths needs about %d Takes (scaled)"
      % (LARGEST, round(x[3][0], -3), round(m / x[3][0])), 90 < m / x[3][0] < 98)
x = [next(done) for _ in range(5)]
lost = [100 - 100 * y / x[0] for y in x[1:]]
check("17 of 25 with 17 live, by the rule of the ledger: %d sessions; handovers lose %.0f%% (all at once) to %.0f%% (in turn) at one per 150 sessions, and %.0f%% to %.0f%% at one per 50" % (x[0], *lost), 5 < lost[0] < 7.5 and 11 < lost[1] < 13 and 17 < lost[2] < lost[3] < 24)
x = tuple(max(T for T in range(2, N + 1) if row_of(bytes(N)).B * UNIT // (N - T + 1) < F_.reserve(1)) for N in (100, 128))
check("largest T at which exactly T signers open no session on fresh ledgers: %d at 100 makers, %d at 128" % x, x == (39, 82))
end()
