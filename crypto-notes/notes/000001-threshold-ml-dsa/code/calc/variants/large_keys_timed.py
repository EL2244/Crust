"""The moves of Table 1 of proofs/tables-large-keys-adaptive.md in the order of time, with restores and swaps, for its section 3.

Run:  python3 large_keys_timed.py        (about ten minutes on four cores)

Each value is an affine form modulo 11 in all streams, chosen values and draws, so a view and a key are uniform on an affine space, and two games are
compared exactly. Wires have two slots and degree f + 1. Both rings are the integers modulo 11, so all ranges are whole and the ratio of masses is 1.
The run has both batches, with pools under a mix, chosen columns of r and m in two copies, one level and one list of y for each check, and the lists 1, 2
and 4 for the key (s_1, s_2) and t = 3 s_1 + s_2. Parties fall by a fixed plan, at ten times, and show their streams and chosen values as they then stand.
The last two times both lie after list 4, so that falls come in both orders there. The run has no key test, list 3, false points, products, lanes, pads or
MACs, and a sum under pads shows its value alone.
"""
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations, product

import numpy as np

from large_adaptive_exact import P, bad, check, echelon

NV = 400      # room for variables; place 0 is the constant
LEFT_OUT = {"gap": "the move of the masks by the gap", "swap": "the swap", "ring": "the swap in the second ring", "partner": "one partner for the swaps in both rings", "restore 1": "the restore at list 1", "restore 2": "the restore at list 2",
            "m'": "the move of m' at list 4", "first": "the restore of the first batch at list 4", "second": "the restore of the second batch at list 4"}
UNSEEN = {"list 1": "the move at list 1", "list 2": "the move at list 2", "r'": "the move of r' at list 4", "three": "these three moves"}


def inverse(A):
    return echelon(np.c_[A % P, np.eye(len(A), dtype=np.int64)], P)[0][:, len(A):]


@lru_cache(None)
def codes(M, f):
    """Bases of the words of degree f + 1 and of those with equal slots, on the points 1 to M and the slots 0 and -1."""
    W = np.array([[pow(x, k, P) for x in [*range(1, M + 1), 0, P - 1]] for k in range(f + 2)])
    gap = (W[:, M + 1] - W[:, M]) % P
    return {"any": W, "equal": np.array([W[0]] + [(W[k] - gap[k] * pow(int(gap[1]), -1, P) * W[1]) % P for k in range(2, f + 2)])}


@lru_cache(None)
def through(M, f, code, cols):
    """The map from values on these columns to the word of the code that has them."""
    B = codes(M, f)[code]
    return B.T @ inverse(B[:, list(cols)].T) % P


@lru_cache(None)
def frame(M, f, code, p):
    """The first columns after dealer p that fix a word of the code."""
    order = [(p + 1 + i) % M for i in range(M - 1)]
    return tuple(order[i] for i in echelon(codes(M, f)[code][:, order], P)[1])


def run(M, f, fall, seed, planted, out=None):
    """The affine space of view and key. fall: the time at which a party falls. planted: the last game. out: the step that it leaves out."""
    rnd, S0, S1, used = random.Random(seed), M, M + 1, [1]

    def var():
        used[0] += 1
        return np.eye(1, NV, used[0] - 1, dtype=np.int64)[0]

    # pools: code, rows and first dealer. A and B name the rings. Aeq and Beq mask kept values, Aw holds s, b_y and a mask, and Bw1 and Bw2 hold b_y and a mask.
    pools = {"Aeq": ("equal", 2, 0), "Aw": ("any", 3, 1), "Bw1": ("any", 2, 2), "Beq": ("equal", 2, 3), "Bw2": ("any", 2, 4)}
    deal = {k: [(s + i) % M for i in range(R + f)] for k, (_, R, s) in pools.items()}
    mix = {k: np.c_[np.eye(R, dtype=np.int64), [[pow(i - R - J, -1, P) for J in range(f)] for i in range(R)]] for k, (_, R, _) in pools.items()}
    deal |= {k: [(s + i) % M for i in range(f + 1)] for k, s in (("rA", 0), ("rB", 0), ("mA", f + 1), ("mB", f + 1))}
    stream = {(k, p, j): var() for k in deal for p in deal[k] for j in range(M) if j != p}
    chosen = {("rA", p): [var(), var()] for p in deal["rA"]} | {("mA", p): [var()] * 2 for p in deal["mA"]}
    chosen |= {(k[0] + "B", p): list(v) for (k, p), v in chosen.items()}
    C, view, reply, done, mark = [], [], {}, {}, {}

    def word(k, p):
        if k in pools:
            cols = frame(M, f, pools[k][0], p)
            return through(M, f, pools[k][0], cols) @ [stream[k, p, j] for j in cols] % P
        cols = tuple((p + 1 + i) % M for i in range(f))
        return through(M, f, "any", (S0, S1) + cols) @ (chosen[k, p] + [stream[k, p, j] for j in cols]) % P

    row = lambda k, i=None: sum((1 if i is None else mix[k][i, J]) * word(k, p) for J, p in enumerate(deal[k])) % P
    wire = {"s": lambda: row("Aw", 0), "s1": lambda: row("Aeq", 0) + reply["s1"], "s2": lambda: row("Aeq", 1) + reply["s2"], "s1'": lambda: row("Beq", 0) + reply["s1'"], "s2'": lambda: row("Beq", 1) + reply["s2'"]}
    wire |= {k: (lambda k=k: row(k)) for k in ("rA", "mA", "rB", "mB")}
    # checks: pool, rows of b_y and of the mask, wires of the level, wires of y
    checks = {"A1": ("Aw", 1, 2, ["s", "s1", "s2", "rA", "mA"], ["s", "s1", "s2", "rA", "mA"]), "B1": ("Bw1", 0, 1, ["rB", "mB"], ["rB", "mB"]), "B2": ("Bw2", 0, 1, ["s1'", "s2'", "rB"], ["s1'", "s2'"])}
    wt = {(c, u, x): rnd.randrange(1, P) for c in checks for u in "ly" for x in [*wire, "mask"]}
    level = lambda c: (sum(wt[c, "l", x] * wire[x]()[S0 + (x == "rB")] for x in checks[c][3]) - row(checks[c][0], checks[c][2])[S0]) % P
    y = lambda c: (row(checks[c][0], checks[c][1]) + wt[c, "y", "mask"] * row(checks[c][0], checks[c][2]) + sum(wt[c, "y", x] * wire[x]() for x in checks[c][4])) % P

    def delta(a, b):
        """The word with these slots that vanishes on C, padded to f holders."""
        pad = tuple((C + [j for j in range(M) if j not in C])[:f])
        return through(M, f, "any", (S0, S1) + pad)[:, :2] @ [a % P, b % P] % P

    def shift(k, p, D):
        for j in range(M):
            if j != p:
                stream[k, p, j] = (stream[k, p, j] + D[j]) % P
        if (k, p) in chosen:
            chosen[k, p] = [(chosen[k, p][0] + D[S0]) % P, (chosen[k, p][1] + D[S1]) % P]

    def move_row(k, i, D):
        J = [a for a, p in enumerate(deal[k]) if p not in C][:pools[k][1]]
        for a, c in zip(J, inverse(mix[k][:, J])[:, i]):
            shift(k, deal[k][a], c * D % P)

    def restore(skip=()):
        for c in (c for c in done if c not in skip):
            move_row(checks[c][0], checks[c][2], delta(level(c) - done[c][0], 0 * done[c][0]))
            move_row(checks[c][0], checks[c][1], (done[c][1] - y(c)) % P)

    def test(c):
        done[c] = level(c), y(c)
        view.extend([done[c][0], *done[c][1][:M]])

    def lists(*ks):
        for k in ks:
            for p in deal[k]:
                w = word(k, p)
                view.extend((stream[k, p, j] - w[j]) % P for j in range(M) if j != p)

    def falls(t):
        for p in sorted(j for j in fall if fall[j] == t):
            for x in (x for x in mark if mark[x] == p and out != "swap"):
                others = [j for j in deal[x + "A"] if j != p and j not in C]
                for k in (x + "A",) if out == "ring" else (x + "A", x + "B"):
                    o = others[-1] if out == "partner" and k[1] == "B" else others[0]
                    D = delta(*(chosen[k, o][i] - chosen[k, p][i] for i in (0, 1)))
                    shift(k, p, D)
                    shift(k, o, -D % P)
                mark[x] = others[0]
            C.append(p)
            view.extend(v for (_, a, j), v in stream.items() if p in (a, j))
            view.extend(x for (_, a), v in chosen.items() if a == p for x in v)

    def put(x, a, b):
        for k in (x + "A", x + "B"):
            shift(k, mark[x], delta(a - chosen[k, mark[x]][0], b - chosen[k, mark[x]][1]))

    c1, c2, draws = rnd.randrange(1, P), rnd.randrange(1, P), [var() for _ in range(5)]
    falls(0)
    lists("Aeq", "Aw", "Bw1", "rA", "rB", "mA", "mB")
    falls(1)
    for t, x in enumerate(("s1", "s2")):      # s is kept again on equal slots
        reply[x] = (wire["s"]()[S0 + t] - row("Aeq", t)[S0]) % P
        view.append(reply[x])
    falls(2)
    test("A1")
    test("B1")
    falls(3)
    s = wire["s"]()[S0:]
    if planted:
        mark.update({x: next(p for p in deal[x + "A"] if p not in C) for x in "rm"})
        if out not in ("list 1", "three"):
            put("r", draws[0] - s[0], draws[1] - s[1])
        restore(done if out == "restore 1" else ())
    e = (wire["s"]() + wire["rA"]()) % P
    view.extend(e[:M])      # list 1
    falls(4)
    lists("Beq", "Bw2")
    for t, x in enumerate(("s1'", "s2'")):      # e - r is kept in the second ring
        reply[x] = (e[S0 + t] - wire["rB"]()[S0 + t] - row("Beq", t)[S0]) % P
        view.append(reply[x])
    falls(5)
    test("B2")
    falls(6)
    if planted and out not in ("list 2", "three"):
        put("m", *[draws[2] - c1 * s[0] - c2 * s[1]] * 2)
        restore(done if out == "restore 2" else ())
    v2, t = lambda: (c1 * wire["s1'"]() + c2 * wire["s2'"]() + wire["mB"]()) % P, lambda: (3 * wire["s1'"]() + wire["s2'"]()) % P
    view.extend([*((c1 * wire["s1"]() + c2 * wire["s2"]() + wire["mA"]()) % P)[:M], *v2()[:M]])      # list 2
    falls(7)
    key = draws[3:] if planted else list(s)
    if planted:
        xi, old = (3 * key[0] + key[1] - t()[S0]) % P, v2()
        if out != "gap":
            move_row("Beq", 1, delta(xi, xi))
        if out not in ("r'", "three"):
            shift("rB", mark["r"], delta(0 * xi, -xi))
        if out != "m'":
            shift("mB", mark["m"], (old - v2()) % P)
        restore({"first": ("A1", "B1"), "second": ("B2",)}.get(out, ()))
    view.extend(t()[:M])      # list 4
    falls(8)
    falls(9)
    A = np.array(view + key)[:, :used[0]] % P
    B, piv = echelon(A[:, 1:].T, P)
    return B.tobytes(), ((A[:, 0] - A[:, 0][piv] @ B) % P).tobytes()


def equal(job):
    i, case, outs = job
    real = run(*case, i, False)
    return [real == run(*case, i, True, out) for out in outs]


def play(cases, outs):
    with ProcessPoolExecutor(4) as pool:
        return np.array(list(pool.map(equal, [(i, c, outs) for i, c in enumerate(cases)], chunksize=4)))


if __name__ == "__main__":
    five = [(5, 1, {p: t}) for p in range(5) for t in range(10)]
    seven = [(7, 2, dict(zip(pair, times))) for pair in combinations(range(7), 2) for times in product(range(10), repeat=2)]
    outs = (None, *LEFT_OUT, *UNSEEN)
    lost = dict(zip(outs, zip(*((len(c) - play(c, outs).sum(0)).tolist() for c in (five, seven)))))
    print("Plans on which view and key lose the real distribution, of all %d among five holders with one fall and all %d among seven with two" % (len(five), len(seven)))
    check("with all steps: %d and %d" % lost[None], lost[None] == (0, 0))
    for out, name in LEFT_OUT.items():
        check("control, without %s: %d and %d" % (name, *lost[out]), sum(lost[out]) > 0)
    print("Steps that this toy does not need. The moves at lists 1 and 2 serve ranges, which are whole here. Only a sum under pads ties r' to the kept value.")
    for out, name in UNSEEN.items():
        print("     without %s: %d and %d" % (name, *lost[out]))
    sys.exit(1 if bad else 0)
