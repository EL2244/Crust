import Graupel.Proof.HeadLabelTool
namespace Graupel.Proof.Head.Label

def size (k : ℕ) : ℚ := 21021 / 10000 * (if k = 1024 then 1024 else 1) /
  (11337 / 10000 * k * (1 - (31416 / 10000 * k / 4096) ^ 2 / 6) * 769 ^ 4)
def dampedTerm (k : ℕ) : ℚ := size k * drop (1977 / 10 ^ 8 * k ^ 2) * ((1 + 1 / (1 + 2403 / 10 ^ 6 * k ^ 2)) / 2)
def sharpTerm (k : ℕ) : ℚ := size k * (1 / (1 - 26 / 10 ^ 8 * k ^ 2))
def restTerm (k : ℕ) : ℚ := size k ^ 2 * drop (3954 / 10 ^ 8 * k ^ 2) *
  (((1 - max (0 : ℚ) (1 - 2404 / 10 ^ 6 * k ^ 2 / 4) ^ 4) / 2) ^ 2 + (2190 / 10 ^ 6 * k) ^ 2)
def grid (k : ℕ) : ℚ := 32 / 10 * drop (19000000 / (11 / 10 + (11338 / 10000 * k) ^ 2)) +
  22 / 10 * drop (34400000 / (11 / 10 + (11338 / 10000 * k) ^ 2))
def lowTerm (k : ℕ) : ℚ :=
  2 * ((5 / 10 ^ 19 + 1 / (11337 / 10000 * k) * (2 / 10 ^ 18 + grid k)) * drop (1977 / 10 ^ 8 * k ^ 2))

theorem grid_zero : grid 0 ≤ 1 / 10 ^ 18 := by decide +kernel
theorem grid_last : grid 1770 ≤ 3 / 100 := by decide +kernel
end Graupel.Proof.Head.Label
