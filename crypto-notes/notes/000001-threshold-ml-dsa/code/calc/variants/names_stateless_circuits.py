"""The circuits that section 3 of proofs/exact-stateless.md changes: four leaders, fixed lines with all carries kept, the thirteen digits of a gate, and a public operand in the rounding.

Run:  python3 names_stateless_circuits.py       (under a minute)
The circuits run in the clear on bits, with no shares and no messages. Residues lie at the edges or are random, and dealers enter random numbers, the largest, zeros and second names.
Leaders add in one ripple, with the constant 8192 + f (section 3 of proofs/yedoma.md), and codes are those of Table 1 there.
"""
import sys
from pathlib import Path
exec((Path(__file__).parent / "exact_seeds_gates.py").read_text().split("if __name__")[0])
done = []
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
edge = np.unique(np.concatenate([np.arange(90000), np.arange(Q - 20000, Q), np.arange(2**20 - 9000, 2**20 + 600), np.arange(7 * 2**20 - 9000, 7 * 2**20 - 7000), rng.integers(0, Q, 40000)]))
L4 = leaders(4); C = {"one leader": CODES[3, 1], "two leaders": CODES[5, 2], "three leaders": CODES[7, 3], "four leaders": L4} | {"code for %d dealers, f = %d" % x: CODES[x] for x in ((9, 4), (13, 6), (17, 8))}
w = [run_rounding(L4, edge), run_nonce(L4, edge, None, True), sum(run_digit(L4, b) for b in (5, 6)) + run_slot(L4, "w") + run_slot(L4, "y")]
say("four leaders: wrong roundings, nonces, digits and slots %s" % w, not any(w))
def full(c, x, first, keep=23):
    if not first: return fold(c, x[0] + [ZERO] * (24 - len(x[0])), 23, keep), 8191
    ops = x; K = sum(n[1] for n in ops) >> 23
    over = lambda c0: [[n[0][i] for n in ops if i < len(n[0])] for i in range(c0, 30)]
    c0 = max(t for t in range(13, 20) if len(ops) * 2**t + 8191 * (K + 1) + 99 <= 2**20 - 8191)
    R, up = c.add(over(c0)[:23 - c0], 23 - c0, spill=True); high = over(23); high[0] = high[0] + up
    X = [[c.no(z) for z in h] for h in high] + [[]] * 6 + high + [[]] * 3; X[13] = X[13] + [ONE]
    return c.add([([n[0][i] for n in ops] if i < c0 else [R[i - c0]]) + X[i] for i in range(keep)], keep, True), 8192 + sum(len(h) << i for i, h in enumerate(high))
def folded(m, sh, S, n, first):
    """The folds of all lines, on numbers that the dealers draw afresh."""
    V = enter(m, sh["flips"], sh["offs"], S, Q, 23, n); c = Circuit(n)
    return [(number(c, d, n), k) for x in lines(c, m, [wires(v, 23) for v in V], 2**23 - 1, None, sh["flips"], first) for d, k in [full(c, x, first)]]
def rounded(m, sh, S, n, fault=None):
    """Wrong roundings of a line that absorbs 0 and takes D' after its chain, and Q+ without and with this operand."""
    D = rng.integers(0, Q, n); D[:4000] = Q - 1; D[4000:8000] = 0; wr = 0
    V = enter(m, sh["flips"], sh["offs"], [(s - D) % Q for s in S], Q, 23, n); c = Circuit(n, fault); L = lines(c, m, [wires(v, 23) for v in V], 2**23 - 1, None, sh["flips"])
    for s, (T, hi, _) in zip(S, L):
        wd = (hi + Q - 1).bit_length(); T = c.add([T[i:i + 1] + wires(D, 23)[i:i + 1] for i in range(wd)], wd)      # the public operand follows the whole chain
        w1, near, pay = rounding(c, T + [ZERO] * (24 - len(T))); r1, kap = true_rounding(s); lone = s == Q - 1
        isnear = (s < 8192) | (s >= Q - 1 - 8192); dist = np.where(lone, -1, np.where(s < 8192, kap, kap - 2 * G2))
        A = 512 * (1 - number(c, pay[10:], n)) + number(c, pay[:9], n) - number(c, pay[9:10], n)
        wr += int(((number(c, w1, n) != np.where(lone, 15, r1)) | (number(c, [near], n) != isnear) | (isnear & (A - 512 != dist))).sum())
    return wr, max(hi >> 23 for _, hi, _ in L), max(hi + Q - 1 >> 23 for _, hi, _ in L)
for key, m in C.items():
    first = bool(m.get("set")); sh = shape(m, 23); n = len(edge); S = [np.roll(edge, 17 * i) for i in range(m["k"])]; wrong = moved = ctl = 0
    for s, (d, k), (e, _) in zip(S, folded(m, sh, S, n, first), folded(m, sh, S, n, first)):
        for x in (d, e): h, mp = x >> 20, (s + k - 1024 * (x >> 10)) % Q; wrong += int(((h != ((s + k) >> 20 & 7)) | ((h > 0) & ((mp != x % 1024) | (mp > 1023)))).sum())
        moved += int(((h > 0) & (d != e)).sum()); ctl += int(((h == 0) & (d >> 10 != e >> 10)).sum())
    say("fixed lines and gate, %s: wrong %d, constant %d; under other numbers of the dealers %d kept lines change; control: digits 10 to 19 change on %d lines with h = 0" % (key, wrong, k, moved, ctl), wrong == moved == 0 and ctl > 0)
    if not first:
        (wr, was, now), bad_ = rounded(m, sh, S, n), rounded(m, sh, S, n, "t0")[0]
        say("rounding with one more operand, %s: wrong %d, Q+ rises from %d to %d; control: with t0 left out of step 2, wrong %d" % (key, wr, was, now, bad_), wr == 0 and now == was + 1 and bad_ > 0)
sys.exit(not all(done))
