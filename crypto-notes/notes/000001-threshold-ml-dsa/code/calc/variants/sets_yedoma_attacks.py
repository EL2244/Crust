"""Moves against Yedoma on ML-DSA-44 and ML-DSA-87, each under all rules and with its rule dropped, but for the last, which has a control on other labels (proofs/other-sets-yedoma.md).

Run: python3 sets_yedoma_attacks.py        (about ten minutes)
The first two run on real points, as in sets_yedoma_toy.py, where batches run on values. The first picks attempts and messages by their true values, in place of more runs.
The last three run on values: an identity in the check field, the circuit of a digit, and a model that draws what each signature shows.
"""
import copy
import sys
from collections import Counter

from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

from _sets_yedoma_group import *
from sets_yedoma_gates import made

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
low = lambda log: ("low", 0) in log

for name in (87, 44):
    g, runs = Group(name, 4, 1, 5), {"F": [], "K": []}; nk = g.P.parts["K"][0] // 256
    while min(map(len, runs.values())) < 8:      # attempts and messages that the standard refuses, where only this part fails
        for a, x in zip(*g.batch(32, 32)):
            m = g.find(a, "mark F"); part = "F" if m and abs(g.stock(a, m).z[:nk]).max() < g.S.G1 - g.S.BETA else "K"; m = m if part == "F" else g.find(a, "mark K")
            if m: runs[part].append((a, x, m))
    def shifted(part, drop=()):
        """A shift of 250 in the reply to Shift, with true marks. Each run starts from the state after the batch. Gives the openings of Low and the ends of the runs."""
        move, ends = lambda told, log: told.update({k: (e + 250) % p for k, e in told.items() if k == ("shift", part)}), []
        for a, x, m in runs[part][:8]:
            for j in g.all: g.keys.mem[j]["approved"].add(m)
            ends.append(g.run(a, x, m, flat=True, move=move, drop=drop, mem={j: {k: copy.deepcopy(g.keys.mem[j][k]) for k in ("key", "approved", a, x, g.true[a].K)} for j in g.all}))
        return sum(low(log) for _, log, _ in ends), dict(sorted(Counter(out[1] for out, _, _ in ends).items()))
    kept, lost, other = shifted("F"), shifted("F", ("F under check 1",)), shifted("K")
    say(f"{name}, F under check 1 among four", kept[0] == 0 < kept[1].get("check 1", 0) and lost[0] == lost[1].get("check 2", 0) > 0,
        f"after a false Shift on an F that fails, Low opens in {kept[0]} of 8 runs under all rules and in {lost[0]} of 8 without; the runs end at {kept[1]} and at {lost[1]}")
    say(f"{name}, the same on K, which Lemma 4 bears", other[0] == other[1].get("check 2", 0) > 0, f"after a false Shift on a K that fails, Low opens in {other[0]} of 8 runs under all rules; the runs end at {other[1]}")

tables = {}
for k in ((3, 1), (17, 8), (25, 12)): tables[k] = Y.place_counts(Y.Par(44), k)["rounding"]["c"].names
print("tables of names at f = 1, k = 4 and k = 5:", *tables.values())
g = Group(44, 3, 1, 7); seen = {}
def named(att, gate, msg, table, drop):
    """A run whose request names a table. A party reads the table that it keeps with the attempt (row B8), or the named one, which row C1 bars too. Gives the log and the table that was read.
    The named table is that of a code for f = 12. sets_yedoma_inputs.py drops row B8 alone, on a key with two codes."""
    read = set()
    def prog(s, kept, *rest):
        names = s.req["table"] if "table of the batch" in s.drop else kept.names; read.add(tuple(names))
        return signer(Box(**{**vars(g.pub), "names": names}), g.P, g.S.OMEGA, g.S.G2)(s, kept, *rest)
    for j in g.all: g.keys.mem[j]["approved"].add(msg)
    req = dict(kid=g.keys.kid, prep=g.all, outs=(), S=g.all, M=msg, attempt=att, gate=gate, fix={"no fold": False}, table=table)
    return session(g.keys, req, prog, drop=drop)[1], read.pop()
for drop in ((), ("table of the batch",)):
    n = opened = failing = 0
    for _ in range(2):
        atts, gates = g.batch(24, 24)
        for a in atts:
            for j in g.all: g.keys.mem[j][a].names = g.pub.names      # at the pass of the batch
        for a, gate in zip(atts, gates):
            m = b"x%d" % n; n += 1; log, use = named(a, gate, m, tables[25, 12], drop)
            if not low(log): continue
            t = log["top",].reshape(6, -1); c = g.S.sample_in_ball(g.S.challenge(message_rep(g.pub.pk, m), word(t[:2]) + 4 * np.array(use)[word(t[2:])]))
            opened += 1; failing += abs(g.S.low_bits((g.mv(g.true[a].y) - g.S.mul(c, g.s2)) % Q)).max() >= g.S.G2 - g.S.BETA
    seen[bool(drop)] = n, opened, int(failing)
say("44, the table of the batch", seen[False][2] == 0 < seen[True][2] and seen[False][1] > 0, "rows B8 and C1 together, and the request names the table for k = 5; runs, openings of Low, and those on an attempt that fails its low test: %s under all rules, %s without" % (seen[False], seen[True]))

rng, d = np.random.default_rng(1), 21      # X^21 = X + 89: errors in columns 0, 1 and 21 of one dot
def weigh(err, cut): return [sum((lambda v, i: np.roll(np.r_[v, np.zeros(d - 1, int)], i) if i < d else np.roll(np.r_[89 * v, v, np.zeros(d - 2, int)], i - d))(v, i) for i, v in enumerate(part)) % p for part in np.split(err, cut)]
err = np.zeros(28, int); err[[0, 1, 21]] = -89 * 5, -5, 5
say("44, a dot has at most d columns", not weigh(err, 1)[0].any() and weigh(err, 2)[0].any(), "three errors cancel in one dot of 28 columns over a field of degree 21, and do not in two dots of 14")

def digits(win, P=Y.Par(44), code=Y.CODES[25, 12], n=509 * 300):
    """Digits of five bits on the code with Q+ = 16, on all residues. Gives the kept lines, those with a false digit, and those that fold to their second name.
    All dealers enter the largest number on a part of the lanes, so the counts are no rates."""
    S = [(np.arange(n) * (2 * i + 1) + i) % p for i in range(code["k"])]; V = made(code, S, p, 9, n); c, out = Y.Circuit(n), np.zeros(3, int)
    for s, (T, _, _) in zip(S, Y.lines(c, code, [wires(v, 9) for v in V], 511)):
        d, top = Y.digit(c, Y.pad(T, 9), 5, P, win); kept = number(c, top[win - 9:], n) > 0; out += kept.sum(), (kept & (number(c, d, n) != (s + 3) % 32)).sum(), (kept & (number(c, d + top, n) == s)).sum()
    return out.tolist()
six, five = digits(6), digits(5)
say("six digits under the top at Q+ = 16", six[1] == 0 < five[1] == five[2], "kept lines with a false digit: %d of %d under the rule, and %d of %d, each on a second name, if the top starts at digit 5" % (six[1], six[0], five[1], five[0]))

G, W, s = 523776, 60, rng.integers(-2, 3, 256); lam = 1024 * 4 * W / (G - 241); per = lam * np.exp(-lam) / 8      # signatures with one undecided place in this polynomial
def rows(n):
    R = np.zeros((n, 256), np.int8); pos = rng.integers(0, 256, n) | 32
    for k in range(n): ix = rng.choice(256, 60, replace=False); j = pos[k] - ix; R[k, j % 256] = rng.choice([-1, 1], 60) * np.where(j < 0, -1, 1)
    return R
res, n = [], 2**14
for control in (False, True):      # each release shows how many near places have bit 5 of iota set
    R = rows(n); sg, t = rng.choice([-1, 1], n), rng.integers(-W + 1, W + 1, n); y = np.where(sg * ((rows(n) if control else R) @ s) >= t, 1, -1)
    A, b, keep = -(y * sg)[:, None] * R, -y * (t - 0.5), np.abs(t) <= 36
    lp = linprog(np.r_[np.zeros(256), -1], A_ub=hstack([csr_matrix(A[keep].astype(float)), csr_matrix(np.ones((keep.sum(), 1)))]), b_ub=b[keep], bounds=[(-2, 2)] * 256 + [(0, 0.5)], method="highs-ipm")
    res.append((lp.status, int((np.rint(lp.x[:256]) == s).sum()) if lp.status == 0 else 0))
say("87, six hidden bits for a digit of six", res[0][0] == 0 and res[0][1] > 240 and res[1][0] == 2, "if digit 5 is public, 2^%.1f signatures give %d of 256 coefficients of a polynomial of s2; on counts from other challenges the same program has no solution" % (np.log2(n / per), res[0][1]))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
