"""Compares the levels in the Lean certificate (rowsH, rowsL, pairsHH, pairsHL) with those of ../tail_rounds.out."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
folder = here / "../../../../lean/short-proofs/folded-row-per-level"
lean = (folder / "RowLevels/LevelRowDefinitions.lean").read_text()


def rows(name):
    body = lean.split(f"def {name} ")[1].split("]")[0]
    return [tuple(map(int, r.split(","))) for r in re.findall(r"⟨([^⟩]*)⟩", body)]


def lg(x):
    return (x - 1).bit_length()


step_h, step_l, twice, joined = set(), set(), set(), set()
for line in (here / "../tail_rounds.out").read_text().splitlines():
    if m := re.match(r"\S+ (?:3:)?([\d,]+)(?:/(\d+),\d+,(\d+))?.*%\d+,([\d,]+)", line):
        fields = list(map(int, m[1].split(",")))  # seven leading fields, then (kappa, d, t, g) for each level
        points, samples, mus = [fields[9:11], fields[13:15]], m[2], [2 ** int(e) for e in m[4].split(",")]
        level = 0
        # HL: the bits of the rider and of the cube
        riding = (*points[0], fields[0] + 8 - fields[7] - lg(mus[0]), fields[11] + int(m[3] or 0))
        if len(mus) == 2:
            # HH: the bits of the two riders and of the two cubes, as the prover counts them
            kappa, first, second = fields[11], fields[0] + 8 - fields[7] - lg(mus[0]), lg(fields[6]) - lg(mus[1])
            twice.add((*points[0], *points[1], kappa, first - kappa, second, lg(fields[6] + 3 * mus[1] + 3) - second))
    elif m := re.match(r"  n (\d+) k (\d+) N (\d+) A (\d+) j1 (\d+)", line):
        step_h.add((*map(int, m.groups()), mus[level], *points[level]))
        level += 1
    elif m := re.match(r"  n (\d+) k (\d+) A (\d+) r (\d+); samples", line):
        step_l.add((*map(int, m.groups()), int(samples), *points[level]))
        joined.add(riding)

lean_h = {(n, mu * h, big_n, a, j, mu, t, g) for n, mu, h, big_n, a, j, t, g in rows("rowsH")}
lean_l = {(n, mu * k0, a, r, l, t, g) for n, mu, k0, a, r, l, w, t, g in rows("rowsL")}
pairs = (folder / "TailWitness.lean").read_text().split("def pairsHH ")[1].split("theorem")[0]
lean_twice = {
    (*rows("rowsH")[i][6:], *rows("rowsH")[j][6:], *bits)
    for i, j, *bits in (map(int, m) for m in re.findall(r"rowsH\[(\d+)\], rowsH\[(\d+)\], (\d+), (\d+), (\d+), (\d+)", pairs))
}
pairs = (folder / "TailWitness.lean").read_text().split("def pairsHL ")[1].split("theorem")[0]
lean_joined = {
    (*rows("rowsH")[i][6:], lg(rows("rowsH")[i][2]), bits)
    for i, bits in (map(int, m) for m in re.findall(r"rowsH\[(\d+)\], rowsL\[\d+\], (\d+)", pairs))
}
print("step H: levels", len(step_h), "in Lean", len(lean_h), "equal", step_h == lean_h)
print("step L: levels", len(step_l), "in Lean", len(lean_l), "equal", step_l == lean_l)
print("step H twice: pairs", len(twice), "in Lean", len(lean_twice), "equal", twice == lean_twice)
print("steps H and L: pairs", len(joined), "in Lean", len(lean_joined), "equal", joined == lean_joined)
if step_h != lean_h or step_l != lean_l or twice != lean_twice or joined != lean_joined:
    raise SystemExit(1)
