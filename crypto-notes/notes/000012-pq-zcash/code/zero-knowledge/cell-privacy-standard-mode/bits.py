"""Evaluate the heights in Sections 2 to 5 and the bounds in Section 6 of the page."""
import sys
from contextlib import redirect_stdout
from io import StringIO
from math import log2, sqrt
from pathlib import Path
from runpy import run_path

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE / "systems/cell-standard-blake3-mode"))
sys.dont_write_bytecode = True
import figures as standard          # Theorem E in the standard mode

with redirect_stdout(StringIO()):
    base = run_path(str(CODE / "zero-knowledge/cell-privacy-theorem/bits.py"))
p, n, U, l, bits, col = (base[x] for x in "p n U l bits col".split())
honest = l / n                      # the theft game's attacker also runs the hosts


def newest(tip):
    return 8 * ((tip - 10) // 8)


def admitted(h, tip):
    return h % 8 == 0 and h + 11 <= tip + 1 <= h + 64 and newest(tip) - 24 <= h <= newest(tip)


def span(values):
    return f"{min(values)} to {max(values)}"


tips = range(1000, 1008)
print("Heights, over the eight residues of the tip")
print("  admitted anchors, blocks below the tip:",
      span([t - h for t in tips for h in range(900, t + 1) if admitted(h, t)]))
window = [max(u for u in range(t, t + 99) if admitted(newest(t), u)) - t for t in tips]
print("  blocks from Build to the last first relay:", span(window),
      f"({min(window) * 75 / 60:.0f} to {max(window) * 75 / 60:.0f} minutes)")
print("  wait under T0, honest past hosts:",
      span([min(u for u in range(t, t + 99) if newest(u) >= t + 54) - t for t in tips]))
print("  wait under T0, a past host that lied:",
      span([min(u for u in range(t, t + 99) if newest(u) >= t + 64) - t for t in tips]))
print("  blocks after a write until every admitted anchor finds its locks dead:",
      span([min(u for u in range(t, t + 199) if newest(u) - 24 >= newest(t) + 64) - t for t in tips]))
print("  blocks after a write until its group is pruned:", span([newest(t) + 64 + 128 - t for t in tips]))


def guess(loads, T, D):
    """The parts in T of the terms K, with the theorem's factor of two. D = None is classical."""
    if D is None:
        return 2 * T * sum(loads) * p
    return 2 * sum(2 * sqrt(min(D, T) * T * nu * p) for nu in loads)


def loads(n):
    """K(5n), K'(2n), K(n), step 7 as K(2n) + K(U), and e_coin."""
    return [5 * n, 2 * n, n, 2 * n, U, n]


def row(name, classical, quantum):
    print(f"{name:50}" + "".join(f"{bits(f):10.2f}" if f else " " * 10 for f in (classical, quantum)))


print(f"\n{'log2 queries at which a term reaches 1':50}{'classical':>10}{'quantum':>10}")
row("hash terms that face all T queries", lambda T: guess(loads(n), T, None), lambda T: guess(loads(n), T, T))
row("  n = 2^48", None, lambda T: guess(loads(2.0**48), T, T))
row("  D = 2^62", None, lambda T: guess(loads(n), T, 2.0**62))
row("  D = 2^40", None, lambda T: guess(loads(n), T, 2.0**40))
row("  K'(4n) for K'(2n), as in Lemma CK", None, lambda T: guess([5 * n, 4 * n, n, 2 * n, U, n], T, T))
row("four collision terms", lambda T: 2 * (T + l)**2 * p, lambda T: 4 * col(T))
for by_blocks, name in ((False, "at price 1"), (True, "by blocks")):
    f = standard.bound("authority", 12, by_blocks, honest=honest)
    row(f"theft and five collision terms, at 1/2, {name}",
        lambda T: 2 * (f(T, None) + 5 * (T + l)**2 * p / 2), lambda T: 2 * (f(T, T) + 5 * col(T)))

e_C = 4 * sqrt(p / 2) + sqrt(n * p / 2)
print("\nlog2 of 2 e_C, on average over the map a:", round(log2(2 * e_C), 2))
print("  for a map whose five sums in Lemma C are at most 2^-216:", round(log2(2 * e_C * 2**20), 2))
print("  the fraction of other maps:", round(log2(5 * 2.0**-40), 2))
