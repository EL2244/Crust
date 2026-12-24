"""Prints src/tables/data.rs, and checks the levels of src/profile.rs.

Check:  bash check.sh reference frazil-tables   (in code/; it needs mpmath and numpy)
It takes the dealing to rows and the alias rule from the scripts in calc/variants.
"""
import re
import sys
from math import comb, prod
from pathlib import Path

from mpmath import ceil, exp, mp, mpf, sqrt

HERE = Path(__file__).resolve().parent
CALC = HERE.parent.parent / "calc" / "variants"
sys.path.insert(0, str(CALC))
from _shallow import alias  # noqa: E402

exec("def deal" + (CALC / "moulin_variants_table.py").read_text().split("def deal")[1].split("full = table")[0])
mp.prec, q = 400, 8380417
P = 60392640 * q + 1
# n, k_2, v_2, t_1, t_2, G, k_0, level over B, digits of the coin
ROWS = {"Three": (17, 43, "8", 48, 59, 128, 4, "9.13", ((4, 27), (5, 32), (5, 37))),
        "Two": (18, 86, "8", 48, 59, 16, 1, "9.12", ((4, 27), (4, 31), (4, 35), (5, 40))),
        "Small": (17, 44, "6.8", 47, 59, 32, 1, "9.14", ((4, 27), (4, 31), (4, 35), (4, 39)))}


def magnitudes(var, t, index):
    norm = sum(exp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    m = [int((1 + (x > 0)) * exp(-mpf(x * x) / (2 * var)) / norm * 2 ** (t + index)) for x in range(2 << index)]
    m[0] += 2 ** (t + index) - sum(m)
    m = cut(m, next(s for s in range(t + index, 20, -1) if deal(cut(m, s), t, 2 ** index)))
    rows = deal(m, t, 2 ** index)
    assert back(rows, t, len(m)) == m
    return m, [rows[g] for g in range(1, t + 2)]


def constant(name, kind, items):
    out.extend(["#[rustfmt::skip]", "const %s: [%s; %d] = [%s];" % (name, kind, len(items), ", ".join(items))])


def cells(name, masses, t):
    """A full cell has the threshold 0 and is its own alias."""
    keep, to = alias(masses, t)
    constant(name, "(u64, u8)", ["(%d, %d)" % (k % 2 ** t, a) for k, a in zip(keep, to)])
    return "table(%d, &%s)" % (t, name)


def nearest(weights, bits):
    m = [int(v / sum(weights) * 2 ** bits + mpf(1) / 2) for v in weights]
    return [2 ** bits - sum(m[1:])] + m[1:]


out = ["//! Written by vectors/make.py.", "use super::Constants;", "use super::Table;", ""]
out += ["fn table(bits: usize, cells: &[(u64, u8)]) -> Table {", "    Table { bits, cells: cells.to_vec() }", "}", ""]
for name, (n, k2, v2, t1, t2, G, k0, _, digits) in ROWS.items():
    parts, up = [magnitudes(mpf(v2) / 3, t1, 3), magnitudes(mpf(v2), t2, 4)], name.upper()
    for a, (_, rows) in enumerate(parts):
        constant("%s_ROWS_%d" % (up, a + 1), "u8", [str(x) for row in rows for x in row])
    nonce = [cells("%s_CELLS_%d" % (up, a + 1), parts[a][0], (t1, t2)[a] - 1) for a in range(2)]
    u, at, coin = mpf(4) ** n / (mpf(v2) / 3 * 12 * k2 * q) / 2 ** 22, 1, []
    for w, t in digits:
        coin.append(cells("%s_DIGIT_%d" % (up, len(coin) + 1), nearest([exp(-u * 2 ** at * j) for j in range(2 ** w)], w + t), t))
        at += w
    assert 2 ** at * G == 2 ** 22
    r, cap = exp(-u * 2 ** at), G - 1 - k0
    top = nearest([r ** j * (1 - r) for j in range(cap)] + [r ** cap], 44 + G.bit_length() - 1) + [0] * k0
    top = cells(up + "_TOP", top, 44)
    out += ["", "/// Row %s." % name, "#[rustfmt::skip]", "pub fn %s() -> Constants {" % name.lower(), "    Constants {"]
    out += ["        rows: [%s_ROWS_1.to_vec(), %s_ROWS_2.to_vec()]," % (up, up), "        cells: [%s]," % ", ".join(nonce)]
    out += ["        digits: vec!["] + ["            %s," % x for x in coin] + ["        ],", "        top: %s," % top, "    }", "}", ""]
table = re.findall(r"\((\d+), (\d+), (\d+)\) => \(\d+, \[.*?\], \[.*?\], \[(\d+), (\d+)\]\)", (HERE.parent / "src" / "profile.rs").read_text())
assert len(table) == 19
FAMILIES = {("7", "9"): 12, ("21", "25"): 39468, ("5", "9"): 10}
for T, N, f, three, two in table:
    n0 = 24322 if (T, N, f) == ("17", "25", "10") else FAMILIES.get((T, N), comb(int(N), int(f)))
    M0 = prod((31, 37, 41, 43, 47) if n0 < 2 ** 15 else (41, 43, 47, 53, 59))
    assert (n0 < 2 ** 15) == (int(N) < 18 or f == "6" or n0 == 24322)
    for name, printed in (("Three", three), ("Two" if int(N) > 17 else "Small", two)):
        n, _, v2, *_, level, _ = ROWS[name]
        margin = mpf("10.9") * sqrt(n0) / 2 ** 22 + mpf(25 * (n0 + 1)) / P if name == "Three" else mpf("10.9") * sqrt(n0 * (mpf(2) ** -44 + mpf(7450) / M0 ** 2)) + mpf(448) / M0
        assert int(ceil((mpf(level) * 3140 * sqrt(mpf(v2) / 3) / 2 ** n + margin) * 2 ** 40)) == int(printed)
print("\n".join(out[:-1]))
