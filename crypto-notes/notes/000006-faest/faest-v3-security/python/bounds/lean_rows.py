"""The quantum bounds of the Lean development, evaluated with exact square roots.

The formulas are those of lean/Faest/Spec/QReductions.lean and QSUF.lean, and the rows are read
from QStatement.lean. The script checks that each row holds and fails for twice the queries,
compares the first rows with the table in the paper's introduction, finds the largest value of A5
that they allow, and puts the paper's values for an ideal cipher in the place of the assumed ones.
"""

import re
from pathlib import Path

from mpmath import factorial, mpf, sqrt

import paper
from parameters import ETA, SETS, TWO, blocks, lg
from qrom import a1_ideal, a2_ideal, a3_proven, a4, a5_ideal

LEVELS = (128, 192, 256)
STATEMENT = Path(__file__).resolve().parents[3] / "lean/Faest/Spec/QStatement.lean"

# The largest log2 g for which the first three rows hold.
GUESS = {"rand": [-88, -95, -127], "det": [-103, -124, -161], "once": [-74, -87, -119]}

# log2 q up to which the bound from A2 is at most 1/2 for all sets of a level, at 2^64 signatures.
IDEAL = {"rand": [41, 73, 104], "det": [31, 55, 76], "once": [51, 83, 114]}


def read_rows():
    rows = []
    for text in re.findall(r"\{ game := \.(.*?) \}", STATEMENT.read_text()):
        row = dict(game=text.split(",")[0], prp="prp" in text, noA5="noA5" in text)
        for name, default in (("lqs", 64), ("lf", 14), ("lg", 22)):
            found = re.search(name + r" := (\d+)", text)
            row[name] = int(found[1]) if name + " :=" in text else default
        for name, default in (("lq", None), ("lt", "111")):  # as in Lean, only lt has a default
            found = re.search(name + r" := \((?:some )?(\w+), (\d+), (\d+)\)", text)
            values = found.groups() if name + " :=" in text else default
            row[name] = {l: None if x == "none" else int(x) for l, x in zip(LEVELS, values)}
        rows.append(row)
    return rows


def a4_assumed(p, qs):
    return (1 + 2 * p.lam * p.L * p.D * qs) / TWO**p.lam


def bound(p, q, qs, game, mode, strong, eta, g, a1, a2, a3):
    """The bound for q queries to each oracle and qs more to H20 and H4, qs signatures and the
    given advantages."""
    lam, tau, N = p.lam, p.tau, TWO**p.lam
    N1, N2 = TWO ** (8 * lam + 64), TWO ** (3 * lam + 64)  # N1 is also the number of answers
    eps_K = TWO ** (2 * lam + 128) / factorial(lam + 1)

    n0 = q + qs + 2
    n = 3 * n0 + qs
    coll = (n0 + qs) * sqrt(5 * n / N**2) + n0 * (sqrt(5 * n / N1) + sqrt(5 * n / N2))
    coll = (coll + sqrt(n / N1)) ** 2

    n1 = q + (tau + 1) * (qs + 2)
    n = n1 + 3 * q + 5 + (2 * qs if strong else 0)
    d1 = (1 + mpf(p.ell + 6) ** 5 / TWO**64) * TWO ** (-lam - 3 * p.grind) + 2 * n / N1
    d2 = (1 + TWO**-38) / N + 2 * n / N2
    root = n1 * sqrt(15 * n / N**2) + (q + 2) * (sqrt(5 * d1) + sqrt(5 * d2))
    root += (q + 1) * sqrt(35 / N) + sqrt(n / N1)
    if strong:
        eps = qs**2 * (TWO**-p.ell + 1 / N1) + (sqrt(qs * (d1 + d2)) + root) ** 2
        eps += a4_assumed(p, qs)
    else:
        eps = root**2
    if p.em:
        eps += a3
    else:
        leaf = tau / (2 * N)
        eps += eps_K + qs * lam * leaf + ((q + 2) * sqrt(5 * leaf) + sqrt(n0 / N1)) ** 2

    r2 = sqrt((q + 2 * qs) * g / TWO**128) + sqrt((q + 2 * qs) / N1)
    r2 = 2 * qs * (r2 + sqrt((q + TWO**33 * qs) / N2))
    r5 = 2 * qs * sqrt(lam * (q + 4 * p.n_mult * qs) / (TWO**128 * N))
    mult = qs**7 * (lam / TWO**128) ** 6 + eps_K
    per_key = blocks(4 * lam) + p.b_stream + p.b_hi

    def omega(eps):
        w5 = mult + 16 * (lam + 1) * ((1 + eta) * eps + a1) / (3 * (1 - (1 + eta) * p.rho))
        w = eps_K + qs / N + (sqrt(w5) + r5) ** 2
        if mode == "tree":
            w = a2 + (1 + eta) * w
        elif mode == "mu":
            w = (1 + eta) ** p.n_h * (w + p.n_h * a2)
        else:
            factor = (1 + eta) ** (tau * qs) / (1 - tau * qs * per_key**2 / TWO**128)
            w = factor**p.n_h * (w + p.n_h * tau * qs * a2)
        return sqrt(w) + r2

    if game == "rand":
        return coll + (omega(eps) + 2 * q * sqrt(qs / N) * min(1, omega(0))) ** 2
    if game == "det":
        return coll + (omega(eps) + sqrt(q) * omega(0)) ** 2
    return coll + (omega(eps) + 2 * q * sqrt(1 / N)) ** 2


def assumed(p, row, lf, q):
    return (TWO**lf * q**2 + TWO ** (22 + row["lqs"])) / TWO**p.lam


def holds(row, lam, log_q, log_g=None):
    """The row holds at this level, in each of its modes and for both notions of forgery."""
    q, qs = TWO**log_q, TWO ** row["lqs"]
    eta = TWO ** -(row["lqs"] + 14) if row["prp"] else ETA
    g = 1 if row["noA5"] else TWO ** (row["lg"] - lam if log_g is None else log_g)
    for p in (p for p in SETS if p.lam == lam):
        a, a2 = assumed(p, row, row["lf"], q), assumed(p, row, 4 if row["prp"] else row["lf"], q)
        for mode in ("prp",) if row["prp"] else ("tree", "mu"):
            for strong in (False, True):
                value = bound(p, q, qs, row["game"], mode, strong, eta, g, a, a2, a)
                if value > TWO ** -row["lt"][lam]:
                    return False
    return True


def ideal(p, q, qs, game):
    """The paper's values for A1 to A4. The reduction to A1 tests six keys for each gate label."""
    c = (qs + 3) * p.W
    return (
        a1_ideal(p, q, c, qs, 6, game == "det", p.beta),
        a2_ideal(p, q, c, qs),
        a3_proven(p, q, c),
        a4(p, q, c, qs, 2 * p.L * p.D),
    )


def ideal_level(row, lam):
    qs, game = TWO ** row["lqs"], row["game"]

    def ok(q):
        return all(
            bound(p, q, qs, game, "mu", strong, ETA, a5_ideal(p), *ideal(p, q, qs, game)[:3]) <= 0.5
            for p in SETS
            if p.lam == lam
            for strong in (False, True)
        )

    return max(e for e in range(lam // 2) if ok(TWO**e))


def main():
    rows = read_rows()
    for row in rows:
        for lam, e in row["lq"].items():
            if e is None:
                assert not holds(row, lam, 0)
            else:
                assert holds(row, lam, e) and not holds(row, lam, e + 1)
    print(f"All {len(rows)} rows hold, and each entry is the largest that holds.")
    # The introduction lists these games; a secret rho has the entries of distinct messages.
    lean = {row["game"]: [str(row["lq"][lam]) for lam in LEVELS] for row in rows[:3]}
    printed = [row for row in paper.summary(lean=True).values() if row]
    listed = dict(enumerate(lean[game] for game in ("once", "rand", "det", "once")))
    paper.compare("tab:summary (columns of Lean)", listed, dict(enumerate(printed)))

    print("\nThe largest log2 g for which the first three rows hold, at lam = 128, 192, 256")
    for row in rows[:3]:
        most = [max(x for x in range(-l, 0) if holds(row, l, row["lq"][l], x)) for l in LEVELS]
        print(f"{row['game']:5}" + "".join(f"{x:6}" for x in most))
        assert most == GUESS[row["game"]]

    print("\nlog2 of the ideal-cipher value over the assumed one, for A1, A2, A3 (EM) and A4;")
    print("then for A1 with q^2 + (qs + 1) W further classical calls, which is within 9/8")
    for row in rows[:3]:
        for p in SETS:
            q, qs = TWO ** row["lq"][p.lam], TWO ** row["lqs"]
            a = assumed(p, row, row["lf"], q)
            values = zip(ideal(p, q, qs, row["game"]), (a, a, a, a4_assumed(p, qs)))
            ratios = [lg(x / y) for x, y in values]
            further = a1_ideal(p, q, q**2 + (2 * qs + 4) * p.W, qs, 6, True, p.beta) / a
            print(f"{row['game']:5}{p.name:8}" + "".join(f"{x:9.2f}" for x in ratios + [lg(further)]))
            assert ratios[0] < 0.2 and max(ratios[1:]) < 0 and further <= mpf(9) / 8
            assert a5_ideal(p) <= TWO ** (row["lg"] - p.lam)
            assert 1 + 14 * p.beta == (29 if p.beta == 2 else 15) and 128 * 15**2 == 3 * 9600

    print("\nThe numerators of Lean's values for A2 and A2* (QIdealValuesRows) at q = 2^29, over")
    print("W qs; then, in log2, over the numerator of the assumed value")
    for p in (p for p in SETS if p.lam == 128):
        q, qs = TWO**29, TWO**64
        c = q**2 + (2 * qs + 3) * p.W
        mu = mpf("1.001") * p.lam * (q**2 + (c + qs * p.W) / 8) + TWO**41 * q + TWO**30
        tree = mpf("1.001") * (p.lam + 32) * (q**2 + c / 8) + TWO**43 * q + TWO**31
        over = [lg(x / (TWO**14 * q**2 + TWO**22 * qs)) for x in (mu, tree)]
        values = [float(x / (p.W * qs)) for x in (mu, tree)]
        print(f"{p.name:8}" + "".join(f"{x:7.1f}" for x in values + over))
        assert [round(x) for x in values] == [48, 40]
        assert all((x > 0) == p.name.endswith("s") for x in over)

    print("\nlog2 q up to which the bound from A2 with these values and that of A5 is at most 1/2")
    for row in rows[:3]:
        levels = [ideal_level(row, lam) for lam in LEVELS]
        assert all(x >= row["lq"][lam] for x, lam in zip(levels, LEVELS))
        print(f"{row['game']:5}" + "".join(f"{x:6}" for x in levels))
        assert levels == IDEAL[row["game"]]


if __name__ == "__main__":
    main()
