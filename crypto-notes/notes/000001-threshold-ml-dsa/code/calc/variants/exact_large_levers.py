"""What did not pay, and levers, for Yedoma for large groups (proofs/exact-on-large.md, end of section 5).

Run:  python3 exact_large_levers.py              (under a minute)

Units and gate counts are those of exact_large_costs.py, on pair keys. The forms are priced and not written out, so all figures are estimates.
An AND is a place by elements on bits. Checks keep their printed form, but where a line says that their size moves.
"""
import contextlib
import io
import sys
from math import ceil, comb
from pathlib import Path

import _exact_gates as EG
from _large import Large, blocks

HERE, bad = Path(__file__).resolve().parent, []
R = {"__file__": str(HERE / "exact_large_rounds.py"), "__name__": "rounds"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "exact_large_rounds.py").read_text().split('\nif __name__ == "__main__":')[0], R)
X, SIZES = R["X"], R["SIZES"]
row, RAW, counts, sorting, (A, Y, E1, E2, E3) = X["row"], X["RAW"], X["counts"], X["sorting"], X["wave"](1)
total = lambda part, i, *names: sum(v for (x, j), v in part.items() if j == i and (not names or x in names))
level = lambda n, size: sum(2 * i - 2 for i in blocks(n)) * size


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ahead(N, f, o, **k):
    made = dict(w=A, K=Y / X["filled"]("K"), F=A / X["filled"]("F"))
    return R["ahead"](N, f, 2, o.get("w", 8), o.get("lanes", 4), made, made, E3 * 1.002, (0,) * 5, hot="", **k)


e, c = Large(100, 33), counts((100, 33))
AND, sq, base = e.gate()[0], e.drawn(23, "residue")[0] + e.opened(23, "residue")[0], ahead(100, 33, {}, turn="none")[0]
print("1. What did not pay, among 100; bits sent for a place")
here = 10 * sq + e.gate(23, "residue")[0]
check("a gate from squares takes %.1f bits, as in the row of Table 1" % here, abs(total(base, 0, "gate") * 8 / (1536 * E3 * 1.002) - here) < 1e-9)
bits, rest = 10 * (e.f + 1), e.drawn(23, "residue")[0] + 23 * (e.d + 1) / e.M      # rest: the drawn residue, and the sum place from a panel of f' + 1
print("   a gate of f + 1 summands, beside its ties in the links: %.1f on random bits that its dealers own, %.1f on chosen bits; Band opens at %.3f of the passes, against %.4f" % (bits * e.owned()[0] + rest, bits * e.owned(chosen=True)[0] + rest, X["band"](e.f + 1)[0], X["band"](1)[0]))
places, product = 768 * Y + 512 * A, e.gate(23, "residue")[0]
mean = lambda x: (768 * Y * x["K"] + 512 * A * x["F"]) / places      # over the places of a signature
squares = {sum(2 * (v >> i & 1) - 1 for i in range(11)) ** 2 for v in range(2**11)}      # S^2, for S the sum of the signs of digits 9 to 19
agree = lambda v, roots: all(sum(2 * (v >> i & 1) - 1 for i in range(11)) ** 2 != r for r in roots)
roots = sorted(squares)[:-1]
check("eleven digits agree exactly if a polynomial of degree %d in S^2 is not zero" % len(roots), all(agree(v, roots) == (v in (0, 2**11 - 1)) for v in range(2**11)))
check("control: with one root less it is not zero on other digits too", not all(agree(v, roots[1:]) == (v in (0, 2**11 - 1)) for v in range(2**11)))
flag = 2 + ceil(len(roots) / 2)      # S, the powers of S^2 up to half the degree, and the last place
S = {x: EG.sort_counts(*RAW[x][0:3:2]) for x in "KF"}      # the sorting on kept places alone
width = {x: S[x]["parts"]["slot payload"] / RAW[x][2] / (S[x]["g"] + 1) for x in "KF"}      # bits of the payload
line = total(base, 0, "nonces") * 8 / (912 * Y / X["filled"]("K") + 608 * A / X["filled"]("F"))
sort = mean({x: (S[x]["kept"] - S[x]["parts"]["slot payload"] * (1 - 1 / width[x])) / RAW[x][0] for x in "KF"})      # the payload as one residue
back = mean({x: RAW[x][2] * line / RAW[x][0] for x in "KF"})      # one line for each slot brings the payload back to bits
here_n, here_s = total(base, 0, "nonces") * 8 / places, mean({x: sorting(x)["kept"] * AND / RAW[x][0] for x in "KF"})
print("   a nonce from bits modulo q: %.1f for 20 bits from squares. A product takes %.2f, and there are one for their sum, %d for the flag, one for the payload and %.1f for the sorting. With %.1f for bits of the slots it takes %.0f" % (20 * sq, product, flag, sort, back, 20 * sq + product * (2 + flag + sort) + back))
print("      here %.1f with flags and %.1f for the sorting, in all %.0f" % (here_n, here_s, here_n + here_s))
print("   kept lines: to move them takes one AND for the flag and for each bit of the payload, %d a place. To leave them costs, in ANDs a place:" % (1 + width["K"]))
MOVED, both = {"K": (6, 4), "F": (6, 3)}, {}
for x, used in (("K", 1), ("F", Y / A)):      # used: the share of parts whose Fetch is sent
    n, raw, J, _, dig = RAW[x]
    chosen, sort = raw / n, (sorting(x)["kept"] - S[x]["kept"]) / n
    fetch = J * (ceil(raw / 64) - n // 64) * (10 * used + e.drawn(10, "residue")[0]) / AND / n
    powers = J * (sum(2**i for i in dig) - sum(2**i for i in MOVED[x])) * e.gate(10, "residue")[0] / AND / n
    both[x] = chosen + sort + fetch + powers
    print("      %s: %.2f for the bit chosen, %.2f for the longer sorting, %.2f for the longer Fetch, %.2f for a wider digit, in all %.1f" % (x, chosen, sort, fetch, powers, both[x]))
print("      in the mean over the places of a signature %.1f" % mean(both))

print("\n2. Levers, kB a signature")
pp = lambda w: w + sum(J * ceil(raw / 64) + 64 for x, (_, raw, J, _, _) in RAW.items() if x != "w")      # products of check 1 modulo p, with w of them for the low part
for N, f, T, o in SIZES:
    (u, e_, (_, _, long, _)), v, r = ahead(N, f, o, turn="w"), ahead(N, f, o, turn="none")[0], row(N, f, T, 2, **o)
    more, early = level(pp(26 * 64), 32.5) - level(pp(26 * 24 + 64), 32.5), 65 * (blocks(pp(26 * 64))[0] - blocks(pp(26 * 24 + 64))[0])
    bare = [total(u, i) - total(v, i) - A * 26 * 24 * 10 / 8 for i in (0, 1)]      # the turn, and no Fetch on w
    d = [bare[i] + E3 * more + (Y - E3) * early + A * more * e_.drawn(1, "residue")[i] for i in (0, 1)]      # each slot has 64 products of its own in check 1
    x, y = (R["plan"](N, f, T, 2, 1, "staged", t, chain=False, ride=False, **o) for t in ("w", "none"))
    (l1, o1), (l0, o0) = (R["short"](pp(n), 1, 1, 1) for n in (26 * 64, 26 * 24 + 64))
    theirs = x["up"] - y["up"] - 32.5 * (l1 + o1 - l0 - o0) * (E3 + A * e_.drawn(1, "residue")[0]) / 1e3
    check("among %d the turn less the Fetch sends %.1f kB, as in the staged form with locks beside its short check" % (N, bare[0] / 1e3), abs(theirs - bare[0] / 1e3) < 0.05)
    print("   %d: a half turn of the key for w sends %.1f more, receives %+.1f, and takes %.1f rounds for %.1f, after a batch of %d rounds" % (N, d[0] / 1e3, d[1] / 1e3, r["rounds"] - A + E3 * (len(blocks(pp(26 * 64))) - len(blocks(pp(26 * 24 + 64)))), r["rounds"], long))
least = lambda n, p: next(x for x in range(n, 999) if sum(comb(x, i) * p**i * (1 - p)**(x - i) for i in range(n)) < 1e-4)
check("the rule on stocks gives 123 lines for 104 digits", least(104, EG.KEEP_P) == 123)
stocks = least(52, 896 / 1021) + least(52, EG.KEEP_P)      # two attempts at a position; a digit of seven bits opens three top digits and is kept with chance 896/1021
for N, f, T, o in SIZES:
    e_, c_, r, old = Large(N, f, 2, None, o.get("w", 8), o.get("lanes", 4)), counts((N, f)), row(N, f, T, 2, **o), RAW["w"]
    RAW["w"] = old[:4] + ((7, 4),); seven = row(N, f, T, 2, **o); RAW["w"] = old
    line = 1.02 * (c_["digit"]["kept"] * e_.gate()[0] + 10 * c_["numbers"] * e_.owned(chosen=True)[0] + e_.mixed(c_["numbers"], 10)[0]) + 4 * e_.opened()[0]
    print("   %d: a first digit of seven bits saves %.2f on one stock of 123 lines, and %.2f on two stocks of %d in all" % (N, r["up"] - seven["up"], r["up"] - seven["up"] - A * (stocks - 123) / 2 * line / 8e3, stocks))
    wires = ceil(26 / e_.k)      # the slots of an attempt lie across this many wires, for each of 24 values
    masks = 624 * 10 * (N - f - 1) / e_.out / e_.k - 624 * e_.drawn(10, "residue")[0]      # a cover aims its slots at masks in the slot of the attempt
    print("       Fetch on w by elements saves %.2f, with one more place for each power of the first digit" % (A * (24 * 10 * (26 - wires) - masks - 26 * (2**old[4][0] - 1) * e_.gate(10, "residue")[0]) / 8e3))
sys.exit(1 if bad else 0)
