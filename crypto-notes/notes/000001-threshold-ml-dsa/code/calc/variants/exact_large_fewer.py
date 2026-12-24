"""Yedoma for large groups on the codes with fewer dealers (proofs/large-lines.md, section 1, and the levers of proofs/exact-on-large.md, section 5).

Run:  python3 exact_large_fewer.py              (under a minute)
Rows are those of exact_large_costs.py on pair keys, and the codes those that large_codes_fewer.py tests. Only the code changes. kB are for a later signature, by counts.
Each dealer lists a link whose size follows the depth of a tree on its bits. That script reads the depth at the mean load of a batch of parts. A second count gives such a batch
whole numbers of parts K and F at each position, the two next to the mean at their shares, so that the depth can step. It leaves out how pools move these numbers.
Among 64 one such batch lies within 1% of a step, so a third count takes off the 2% that the script adds for groups that are not full, in the trees only.
"""
import sys
from itertools import product
from pathlib import Path

from _large_codes import CODES, shape

HERE = Path(__file__).resolve().parent


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


X, FEWER = part("exact_large_costs.py", '\nif __name__ == "__main__"'), {c[0]: c[1:4] for c in part("large_codes_fewer.py", "\nwith tempfile")["MORE"]}
SIZES = ((34, 11, 23, dict(w=6, lanes=3)), (50, 16, 34, {}), (64, 21, 43, {}))      # holders, corrupt, approvers, and the widths of that script
Mean, (a, y, *_) = X["Large"], X["wave"](1)
NEED = 2 * y / a / X["filled"]("K"), 2 / X["filled"]("F")      # parts at a position for a batch of two attempts there
BITS = [X["RAW"][p][1] * 23 + X["RAW"][p][2] * 10 * (2 * 123 / 104 + 1) for p in "KF"]      # bits of one number in each line of a part: nonces, digits with their spares, masks


class Noted(Mean):
    whole, depths = 0, []      # whole: 0 for the mean, else a factor on the bits in the trees

    def batch(s, entries, rings, leaves, dealers, primes, **o):
        parts = s.whole and primes[1][1] > 1      # only a batch of parts makes gates, with rows modulo q for their squares
        ways = list(product(*[((int(n), 1 - n % 1), (int(n) + 1, n % 1)) for n in NEED])) if parts else [[(n, 1) for n in NEED]]
        out = []
        for (k, u), (f, v) in ways:
            load = (k * BITS[0] + f * BITS[1]) / (NEED[0] * BITS[0] + NEED[1] * BITS[1])
            out.append((u * v, Mean.batch(s, entries * load, rings, leaves * load * (s.whole or 1), dealers, primes, **o)))
        Noted.depths.append("/".join(str(z["depth"]) for _, z in out))
        return dict(out[0][1], **{x: sum(w * z[x] for w, z in out) for x in ("sent", "down")})


def row(N, f, T, code, whole=0, **o):
    keep, CODES[N, f], Noted.whole, Noted.depths = CODES[N, f], code, whole, []
    X["counts"].cache_clear()
    try: return dict(X["row"](N, f, T, 2, **o), counts=X["counts"]((N, f)), depths=Noted.depths)
    finally: CODES[N, f] = keep


X["Large"] = Noted
old = [row(N, f, T, CODES[N, f], **o) for N, f, T, o in SIZES]
stored = [x.split(") ")[1].split(" |")[0] for x in (HERE / "exact_large_costs.out").read_text().splitlines() if x.startswith(("(34, 11, 2)", "(50, 16, 2)", "(64, 21, 2)"))]
X["check"]("on the codes of Table 1 the rows are those of exact_large_costs.out: %s" % stored, ["%.0f; %.0f" % (r["up"], r["down"]) for r in old] == stored)
X["check"]("the codes on fewer dealers have the same numbers, additions, weights and gates", all(dict(shape(FEWER[f]), dealers=0) == dict(shape(CODES[N, f]), dealers=0) and row(N, f, T, FEWER[f], **o)["counts"] == r["counts"] for (N, f, T, o), r in zip(SIZES, old)))
X["check"]("control: the code for 11 in place of that for 16 has other gates", row(50, 16, 34, CODES[34, 11])["counts"] != old[1]["counts"])
print("parts K and F at a position for a batch of attempts: %.2f and %.2f" % NEED)
print("holders, corrupt; dealers | kB sent; received on the code of Table 1 -> on fewer dealers | kB less received | depths of the trees in a batch of attempts and in one of parts")
for name, whole in (("parts at their mean, as in Table 1 there", 0), ("whole parts: (K, F) = (0, 2), (0, 3), (1, 2), (1, 3)", 1), ("the same, with full groups in the trees", 1 / 1.02)):
    print(name)
    for N, f, T, o in SIZES:
        x, z = (row(N, f, T, c, whole, **o) for c in (CODES[N, f], FEWER[f]))
        print("  ", (N, f), "%d -> %d | %.1f; %.1f -> %.1f; %.1f | %.1f | %s -> %s" % (CODES[N, f][0], FEWER[f][0], x["up"], x["down"], z["up"], z["down"], x["down"] - z["down"], x["depths"], z["depths"]))
sys.exit(1 if X["bad"] else 0)
