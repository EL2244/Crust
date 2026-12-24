"""Terms of five pages on Frazil at a given advantage of key-only forgery, and prices of their caps.

Run:  python3 frazil_large.py        (seconds)
All terms are base-2 logarithms. The bounds are those of the scripts in ../variants that the pages link, with the last term of Y' put in.
"""
import contextlib
import io
import re
import sys
from math import ceil, comb, log, log2
from pathlib import Path

E, bad = Path(__file__).resolve().parent.parent / "variants", []
up = lambda x, d=1: "%.*f" % (d, ceil(x * 10 ** d - 1e-9) / 10 ** d)
near = lambda x, d=1: "%.*f" % (d, x)


def check(name, got, printed):
    print(("ok   " if got == printed else "FAIL ") + "%s: %s" % (name, got), flush=True)
    bad.extend([] if got == printed else [name])


def load(name, stop, changes):
    """The head of a script, with each listed string, which must occur once, replaced."""
    text, space = (E / name).read_text().split(stop)[0], {"__file__": str(E / name), "__name__": "head"}
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text, space)
    return space


power = lambda adv: log2(2.0 ** adv + 2.0 ** -320) * 255 / 256          # (Adv_KO + 2^-320)^(1 - 1/256)
SEARCH = {int(D): int(x) for D, x in re.findall(r"Q 2\^128, D 2\^(\d+): .* \| (-\d+)", (E / "frazil_quantum_specified.out").read_text())}

print("1. proofs/frazil-large-adaptive-specified.md, limits, at 2^128 calls")
eng = {int(N): (float(a), float(b)) for N, a, b in re.findall(r"of (\d+), \d+: .*?\((-?\d+\.\d+)\);.*\((-?\d+\.\d+)\);", (E / "frazil_large_adaptive_specified.out").read_text())}
count = log2(comb(256, 49)) + 49
guess = 127 - count                                                      # two calls a guess
check("the challenges number 2^225.3 or more, and guesses are worth about", (int(count * 10) / 10, round(guess)), (225.3, -98))
check("sizes at which the check stays under this value, whole and on parts", tuple([N for N in eng if eng[N][i] < guess] for i in (0, 1)), ([7, 13, 25, 50], [7, 13, 25]))
check("bits over it among 100 whole, and among 50 and 100 on parts", [round(x - guess) for x in (eng[100][0], eng[50][1], eng[100][1])], [20, 5, 41])
kem = log2(100 * 99) + 128 - 256
check("ciphertexts of a run among 100, and their price at 2^-128 each", (near(log2(100 * 99)), near(kem)), ("13.3", "-114.7"))
check("least power of two of runs at which it passes 2^-100 and the check on whole lists", [ceil(x - kem) for x in (-100, eng[100][0])], [15, 37])

print("2. proofs/frazil-large-quantum-specified.md, Theorem 1 with the search among challenges for key-only forgery")
check("the search at depths 2^64 and 2^40, from frazil_quantum_specified.out", (SEARCH[64], SEARCH[40]), (-33, -57))
L = load("frazil_large_quantum_specified.py", '\nprint("2. n_F', [("th + DEL, log2((1 + 2 ** -13)", "th + DEL, KEYS + log2((1 + 2 ** -13)"), ("1 + QA - 166, 1 + sw", "1 + QA - 166, END(N, f, D, adaptive), 1 + sw"),
                                                                ('print("1. Controls")', 'KEYS, END = 0, lambda *_: NONE')])
check("control: with no last term the head passes its own checks and gives Table 1 at 17 of 25", (L["bad"], up(L["terms"](25, 8, 64)), up(L["terms"](25, 8, 64, *L["counts"](25, 8, 5), True))), ([], "-54.0", "-45.0"))
L["END"] = lambda N, f, D, adaptive: L["RENYI"] - 128 / 256 + adaptive * log2(comb(N, f)) / 256 + power(SEARCH[D])
check("(a), bits over the search at both depths, rounded up, on all rows", sorted({tuple(up(L["terms"](N, f, D) - SEARCH[D], 2) for D in (64, 40)) for _, N, f, _ in L["ROWS"]}), [("0.35", "0.45")])
check("(b) on whole keys, among 25 and 50", [up(L["terms"](N, f, D, *L["counts"](N, f, k), True) - SEARCH[D], 2) for N, f, k in ((25, 8, 5), (50, 16, 9)) for D in (64, 40)], ["0.44", "0.53", "0.66", "0.74"])


def keys(n, D):
    L["KEYS"] = n
    return max(L["terms"](N, f, D) for _, N, f, _ in L["ROWS"])


check("limit 2, the static bound at 2^20 and 2^30 keys, depth 2^64 and then 2^40", [up(keys(n, D)) for D in (64, 40) for n in (20, 30)], ["-12.6", "-2.6", "-36.5", "-26.5"])
check("least power of two of keys at which it passes 1, and whether 100 caps of 2^27 reach it", (next(n for n in range(99) if keys(n, 64) >= 0), 100 * 2 ** 27 >= 2 ** 33), (33, True))

print("3. proofs/frazil-large-resets.md, after Theorem 1, at 2^128 calls")
check("names at which 99 ciphertexts each, at 2^-128, pass 2^-100", near(-100 - (log2(99) + 128 - 256)), "21.4")

print("4. proofs/frazil-levers.md, after the theorem: the loss of moulin_tables_constants.py at the printed bounds, and the hop of order 4096")
P0, LACK, ERR = 0.588, 2 ** -68.1, 2 ** -39.4 + 2 ** -52 + 2 ** -67.1 + 2 ** -100          # the arguments of frazil_levers_costs.py
lost = lambda mean, level: 2 ** 65 * 1.01 * P0 * (2 * 2 ** mean / 256 + LACK + 256 * ERR ** 2 * (1 + P0 / (2 - 2 * P0))) / log(2) + level / 256
raised = lambda loss, level: loss * (1 - 1 / 4096) + level / 4096 + 2 ** (65 - 71.4) / log(2)
stored = re.search(r"parent loses (\S+) and (\S+), the levers (\S+) and (\S+),", (E / "frazil_levers_costs.out").read_text()).groups()
check("control: the four losses of frazil_levers_costs.out", tuple(near(x, 3) for x in [lost(-61.4, v) for v in (128, 192)] + [raised(lost(-62, v), v) for v in (128, 192)]), stored)
check("the factor and the power at 2^-128 and 2^-192, and the gain from a mean of 2^-62", [up(raised(lost(-62, v), v) - lost(-62, v), 2) for v in (128, 192)] + [near(lost(-61.4, 128) - lost(-62, 128), 2)], ["0.05", "0.07", "0.03"])

print("5. proofs/frazil-quantum-as-specified.md, after Table 1, at Q = 2^128 and depth 2^64")
S = load("frazil_quantum_specified.py", '\nprint("1. Controls', [("y = add(known, ", "y = add(END, known, ")])
FOUR = [r for r in S["ROWS"] if r[:3] in ((3, 4, 1), (9, 13, 4), (17, 17, 8), (17, 25, 8))]
both = lambda i: [sorted({up(S["bound"](N, f, two, 128, 64, row2=two and r)[i]) for two in (False, True)}) for _, N, f, r in FOUR]
S["END"] = S["NONE"]
check("control: with no last term the guess gives Table 1", both(1), [["-53.5"], ["-46.5", "-46.9"], ["-40.3", "-41.1"], ["-35.5", "-36.3"]])
S["END"] = 0.71 - 128 / 256 + power(SEARCH[64])          # 0.71: the loss at 2^-128 in proofs/frazil.md
check("Theorem 1 on the four rows, in both forms", both(0), [["-32.6"]] * 4)
check("the guess on the four rows, in both forms", both(1), [["-30.3"], ["-22.5"], ["-16.6"], ["-11.8"]])
check("the factor with no guess, the most over all rows", up(max(log2(comb(N, f)) / 256 for _, N, f, _ in S["ROWS"]), 2), "0.08")

print("%d checks failed" % len(bad))
sys.exit(bool(bad))
