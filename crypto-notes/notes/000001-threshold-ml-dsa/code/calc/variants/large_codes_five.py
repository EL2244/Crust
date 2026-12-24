"""No code with five additions bears 16 on 50 dealers or fewer (proofs/large-lines.md, section 1): a search over all codes of the family.

Run:  python3 large_codes_five.py              (about five minutes on four cores)
A line must read 17 dealers. With n factors and D vectors it takes n + D - 1 additions and reads at most 1 + (D - 1) 2^n dealers, which leaves D = 2 and D = 3.
The form with x1 in the inner sum is searched too, on two vectors. A factor 1 + X^0, or two equal shifts at D = 3, leave a line nine dealers at most.
Since 1 + X^-e is X^-e (1 + X^e), exponents up to half the number of dealers are enough, beside all shifts.
_five_additions.c drops each code that has a word of up to four lines on at most f dealers, and _lines_distance.c searches the others on all sets.
"""
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from math import comb, gcd
from pathlib import Path

import numpy as np

from _large_codes import CODES

HERE, F, STEP = Path(__file__).resolve().parent, 16, 20000
L = {"__file__": str(HERE / "large_codes.py")}
exec((HERE / "large_codes.py").read_text().split("ORDER = ")[0], L)
check, matrix, rank, Q, P = (L[k] for k in ("check", "matrix", "rank", "Q", "P"))
NAMES = ("two vectors, four factors", "three vectors, three factors", "x1 also in the inner sum")
tmp = tempfile.TemporaryDirectory()
for name, more in (("_five_additions", []), ("_lines_distance", ["-ffp-contract=off", "-fno-math-errno", "-fno-trapping-math"])):
    subprocess.run(["cc", "-O3", "-march=native", "-w", *more, "-o", f"{tmp.name}/{name}", str(HERE / f"{name}.c"), "-lm"], check=True)
call = lambda name, *a: subprocess.run([f"{tmp.name}/{name}", *map(str, a)], capture_output=True, text=True).stdout.splitlines()


def sift(M, f, shape):
    """Counts, the codes that are left, and the sample of codes that fell with their words. A code is (M, R, E, shift of x1 in the inner sum)."""
    out, left, words = call("_five_additions", M, f, shape, STEP), [], []
    for x in out[:-1]:
        head, E, *a = x.split("|"); s, r = map(int, head.split()[3:])
        code = (M, (r, s) if shape == 1 else (r,), tuple(map(int, E.split())), s if shape == 2 else None)
        words.append((code, list(map(int, a[0].split())))) if a else left.append(code)
    return list(map(int, out[-1].split()[1:])), left, words


def live(code, word):
    """The dealers on which this sum of lines does not vanish, from the matrix of the code."""
    a = np.zeros(code[0], dtype=np.int64)
    for x in word: a[abs(x) - 1] += np.sign(x)
    assert a.any()
    return int(sum((a @ x != 0).astype(int) for x in matrix(*code)).astype(bool).sum())


def search(code, f, m):
    """The dealers of a word on at most f dealers modulo m, or None. The unit spreads the shifts around the circle."""
    M, R, E, again = code
    gap = lambda u: (lambda p: min((y - x) % M or M for x, y in zip(p, p[1:] + p[:1])))(sorted(r * pow(u, -1, M) % M for r in R))
    out = call("_lines_distance", M, f, m, max((u for u in range(1, M) if gcd(u, M) == 1), key=gap), M, len(R), *R, len(E), *E, *([] if again is None else [again]))
    assert out[-1].split(",")[0] in ("none", "FOUND")
    return set(map(int, out[0].split(":")[1].split())) if out[-1].startswith("FOUND") else None


def loses(code, C, m): return len(C) <= F and rank(np.hstack([x[:, [j for j in range(code[0]) if j not in C]] for x in matrix(*code)]), m) < code[0]


def short(M, R, E, again=None):
    """The same code with exponents up to M / 2, as the search lists it."""
    t = sum(e for e in E if 2 * e > M)
    return M, tuple(sorted((r + t) % M for r in R)), tuple(sorted(min(e, M - e) for e in E)), None if again is None else (again + t) % M


print("1. Five additions: vectors, factors, the most dealers that a line reads:", [(D, 6 - D, 1 + (D - 1) * 2 ** (6 - D)) for D in range(2, 7)], "; with x1 in the inner sum:", [(D, 5 - D, 1 + D * 2 ** (5 - D)) for D in range(2, 6)])
with ThreadPoolExecutor(4) as pool:
    print("2. All codes on 17 to 50 dealers, f = 16: codes; those that fall to a word of one, two, three and four lines; those left")
    jobs = [(M, F, shape) for shape in range(3) for M in range(F + 1, 51)]
    runs = dict(zip(jobs, pool.map(lambda j: sift(*j), jobs)))
    for shape, name in enumerate(NAMES): print("  ", name, [sum(x[0][i] for j, x in runs.items() if j[2] == shape) for i in range(6)])
    want = lambda M, shape: comb(M // 2 + 3, 4) * M if shape == 0 else comb(M // 2 + 2, 3) * (comb(M, 2) if shape == 1 else M * M)
    check("%d codes in all, as the count of exponents times shifts gives for each run, and each falls or is left" % sum(x[0][0] for x in runs.values()), all(x[0][0] == want(M, s) == sum(x[0][1:]) and x[0][5] == len(x[1]) for (M, _, s), x in runs.items()))
    words = [w for x in runs.values() for w in x[2]]
    most = max(live(*w) for w in words)
    check("on a sample of %d codes that fell, the matrix of the code gives the word at most %d dealers" % (len(words), most), most <= F)
    left = [c for x in runs.values() for c in x[1]]
    print("   left, by dealers:", {M: sum(c[0] == M for c in left) for M in sorted({c[0] for c in left})})
    for m, name in ((Q, "q"), (P, "p")):
        sets = list(pool.map(lambda c: search(c, F, m), left))
        check("modulo %s the search on all sets finds a word in each of the %d codes left, and the columns outside its dealers lose rank" % (name, len(left)), all(C is not None and loses(c, C, m) for c, C in zip(left, sets)))
    print("3. Controls on printed codes")
    known = [(f, short(*CODES[N, f])) for N, f in ((25, 10), (34, 11), (25, 12), (40, 13))] + [(11, short(25, (7,), (1, 8, 3), 22))]
    for f, c in known:
        shape = 2 if c[3] is not None else len(c[1]) - 1
        check("control: %s is left at its f = %d with no word on all sets, and falls at %d" % (c, f, f + 1), c in sift(c[0], f, shape)[1] and search(c, f, Q) is None and search(c, f + 1, Q) is not None)
    six = [live(CODES[50, 16] + (None,), a) for c, a in words if c[0] == 48]
    check("control: on the code for 16 with six additions the %d sampled words on 48 dealers read %d dealers or more" % (len(six), min(six)), min(six) > F)
sys.exit(1 if L["bad"] else 0)
