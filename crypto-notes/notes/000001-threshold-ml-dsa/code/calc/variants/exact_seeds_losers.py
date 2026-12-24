"""Two forms of Yedoma's slots that send more than the prime p = 1021 (proofs/yedoma.md, section 8).

Run:  python3 exact_seeds_losers.py              (under a minute)
Both are counted on the model of exact_seeds_costs.py. The ring modulo 1,024 checks in a Galois ring of degree 260 on the same levels, and
its digits and masks need no carry above ten bits, no fold, no second draw and no cut of the zone; its codes, one-hot vectors and ties are charged as modulo p, which counts them low. A fetch modulo q takes lines,
powers, Fetch and Shift on 23 bits, tables on ten digits with no cut of the zone, and a check on three levels before each Mark.
"""
from collections import Counter

import _exact_gates as EG
import exact_seeds_costs as X

a, y, _, _, e3 = X.wave(1)


class Ring(EG.Circuit):
    """Adders modulo 1,024."""
    def add(s, cols, width, **k): return super().add(cols, min(width, 10), **k)


def slot_counts(code, form):
    """Digits and masks of a slot: lines of 10 bits with no fold (ring), or of 23 bits (q)."""
    m, width, out = EG.CODES[code], 10 if form == "ring" else 23, {}
    circuit = Ring if form == "ring" else EG.Circuit
    def read(c, extra, keep):
        if form == "ring":
            return [c.add([[n[0][i] for n in ops if i < len(n[0])] for i in range(10)], 10) for ops in EG.lines(c, m, EG.fresh(m, 10), 1023, extra, raw=True)]
        return [EG.fold(c, T + [EG.ZERO] * (24 - len(T)), 23, keep) for T, _, _ in EG.lines(c, m, EG.fresh(m, 23), 2**23 - 1, extra)]
    for key, old in EG.place_counts(*code).items():
        if key[0] == "digit":
            c, keep, first = circuit(1), 1 if form == "ring" else EG.KEEP_Q, 0 if form == "ring" else 3
            read(c, None, 21)
            t = Counter({k: v / keep for k, v in EG.tally(c, m["k"]).items()})
            out[key] = dict(old, kept=t["kept"], products=t["products"], open1=first / keep + width - first - key[1], in_p=width * EG.entered(m) / keep)
        elif key[0] == "mask":
            c, pay, root = circuit(1, "trim"), [(0, 0)] * 9, (0, 0)      # "trim" leaves out the cut, so only the lone point of w is tested
            if key[1] == "w": root, _ = EG.trim(c, root, pay, (0, 0), (0, 0), (0, 0))
            one = EG.tally(c); c.count.clear()
            for eta in read(c, [[(pay + [(0, 0)], 1023)] + [([(0, 0)], 1)] * (key[1] == "w")] * m["k"], 10):
                c.onehot(eta[:5]), c.onehot(eta[5:10], root)
            t = EG.tally(c, m["k"]) + one
            out[key] = dict(old, kept=t["kept"], products=t["products"], in_p=width * EG.entered(m))
    return out


def row(M, f, element, form=None, **o):
    counts, keep = EG.place_counts(M, f), X.EP
    old = dict(counts)
    counts.update(slot_counts((M, f), form) if form else {}); X.EP = element
    try: return X.row(M, f, **o)
    finally: counts.update(old); X.EP = keep


SETS = (("17, f = 8", 17, 8, {}), ("25, f = 12", 25, 12, {}), ("25, f = 8, nine slots", 25, 8, dict(slots=9, approve=True)))
base = [row(M, f, X.EP, **o)["up"] for _, M, f, o in SETS]
print("control, no change returns Tables 3 and 4:", [round(x) for x in base]); assert [round(x) for x in base] == [285, 327, 46]
ring = 260 * 10 / 8
print("the ring modulo 1,024, check elements of %.0f bytes: kB more for the elements; in all, at the same rounds" % ring)
for (name, M, f, o), b in zip(SETS, base):
    print("   %s: %.1f; %.1f" % (name, row(M, f, ring, **o)["up"] - b, row(M, f, ring, "ring", **o)["up"] - b))
late = (y - e3) * (2 * X.blocks(1400, 4)[0] - 2) * ring / 1e3      # no level is sent for an attempt that ends at its last Mark
print("   among 17, with check 1 begun after the last Mark, in one round more: %.1f" % (row(17, 8, ring, "ring")["up"] - base[0] - late))

print("a fetch modulo q among 17: kB more, by lines, powers, Fetch and Shift, checks; rounds")
for J in (X.MAIN, (30, 19, 17, 89)):
    p, q = row(17, 8, X.EP, J=J), row(17, 8, X.EQ, "q", J=J)
    w, kf = J[0] * 24, J[1] * 24 + J[2] * 16                                  # values of Fetch, for the low part and for the nonce
    level = lambda n: X.values(X.blocks(n, 3, 10)) + 1 + 16                   # three levels, Open and Verdict
    b = X.blocks(p["pp"], 4)
    parts = (q["up"] - q["post"] - p["up"] + p["post"], 13 * q["t"]["prod_p"] / 8e3, 13 * (a * (w + J[0]) + y * (kf + J[1] + J[2])) / 8e3,
             (X.EQ * (a * level(w + 64) + y * level(kf + 64)) - X.EP * (e3 * (X.values(b) + 17) + (y - e3) * (2 * b[0] - 2))) / 1e3)
    print("   slots %s: %.0f = %.1f + %.1f + %.1f + %.1f; %.1f for %.1f" % (J[:3], sum(parts), *parts, p["rounds"] + 5 * (a + y), p["rounds"]))
