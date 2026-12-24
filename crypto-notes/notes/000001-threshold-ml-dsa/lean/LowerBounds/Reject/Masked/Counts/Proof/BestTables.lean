import LowerBounds.Reject.Masked.Counts.Statement
/-! # Tables for sets of 16 among 25, checked by computing -/
namespace LowerBounds.Reject.Masked.Counts.BestPart
open Finset

/-- The binomial coefficient, in a form that computes fast. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Row `m` is a function of the overlap with a fixed set of 12, which lies between 3 and 12. -/
def zonal (m i : ℕ) : ℤ :=
  (([[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, -117, -92, -67, -42, -17, 8, 33, 58, 83, 108],
    [0, 0, 0, 234, 138, 65, 15, -12, -16, 3, 45, 110, 198], [0, 0, 0, -936, -384, -85, 30, 30, -16, -39, 30, 260, 720],
    [0, 0, 0, 468, 116, -5, -15, 4, 8, -9, -15, 60, 324], [0, 0, 0, -2574, -264, 121, 6, -39, 24, 24, -96, 44, 1584],
    [0, 0, 0, 36036, -924, -1309, 681, -84, -336, 609, -441, -2156, 19404],
    [0, 0, 0, -10296, 1408, -55, -150, 154, -112, 21, 230, -1100, 4752],
    [0, 0, 0, 2574, -594, 165, -45, 0, 28, -63, 135, -330, 990],
    [0, 0, 0, -1287, 396, -165, 90, -63, 56, -63, 90, -165, 396]] : List (List ℤ)).getD m []).getD i 0

/-- The eigenvalue on row `m` of the matrix that joins two sets with overlap `k`. -/
def eigen (m k : ℕ) : ℤ :=
  (([[0, 0, 0, 0, 0, 0, 0, 11440, 115830, 411840, 672672, 550368, 229320, 47040, 4320, 144, 1],
    [0, 0, 0, 0, 0, 0, 0, -6435, -45045, -88660, -28028, 72618, 70070, 22540, 2820, 119, 1],
    [0, 0, 0, 0, 0, 0, 0, 3432, 14157, 3432, -28028, -15288, 11466, 9016, 1716, 96, 1],
    [0, 0, 0, 0, 0, 0, 0, -1716, -2574, 7293, 5005, -8463, -3003, 2443, 939, 75, 1],
    [0, 0, 0, 0, 0, 0, 0, 792, -693, -2948, 3542, 1512, -2604, -84, 426, 56, 1],
    [0, 0, 0, 0, 0, 0, 0, -330, 990, -330, -1694, 1869, -105, -560, 120, 39, 1],
    [0, 0, 0, 0, 0, 0, 0, 120, -585, 1020, -554, -456, 720, -260, -30, 24, 1],
    [0, 0, 0, 0, 0, 0, 0, -36, 234, -631, 889, -651, 161, 91, -69, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 8, -63, 216, -420, 504, -378, 168, -36, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, -1, 9, -36, 84, -126, 126, -84, 36, -9, 1]] : List (List ℤ)).getD m []).getD k 0

/-- The sum of row `m` over the sets with overlap `k` with a set whose own overlap with the fixed set is `i`. -/
def around (m i k : ℕ) : ℤ :=
  ∑ x ∈ range (i + 1), (ch i x : ℤ) * if x ≤ k then (ch (16 - i) (k - x) : ℤ) *
    ∑ z ∈ range (12 - i + 1), (ch (12 - i) z : ℤ) *
      (if k + z ≤ 16 then (ch (i - 3) (16 - (k + z)) : ℤ) * zonal m (x + z) else 0) else 0

theorem around_eq : ∀ m < 10, ∀ i < 13, 3 ≤ i → ∀ k < 17, around m i k = eigen m k * zonal m i := by decide +kernel

/-- The entry of the matrix of the even split at two sets with overlap `k`. -/
def entry (k : ℕ) : ℚ :=
  ∑ x ∈ range (k + 1), (ch k x : ℚ) * ∑ y ∈ range (16 - k + 1), (ch (16 - k) y : ℚ) *
    ∑ z ∈ range (16 - k + 1), (ch (16 - k) z : ℚ) * if x + y + z ≤ 17 then (ch (k - 7) (17 - (x + y + z)) : ℚ) *
      ((17 - (x + y + z) : ℕ) * (1 / (17 - (x + y) : ℕ) * (1 / (17 - (x + z) : ℕ)))) else 0

/-- The eigenvalues of that matrix. -/
def power (m : ℕ) : ℚ :=
  ([129978275625, 9820580825, 392823233 / 12, 17079271 / 48, 67507 / 8, 30685 / 84, 30685 / 1176, 323 / 112, 17 / 36,
    1 / 9] : List ℚ).getD m 0

theorem power_eq : ∀ m < 10, ∑ k ∈ range 17, eigen m k * entry k = power m := by decide +kernel

theorem zonal_ne : ∀ m < 10, zonal m 12 ≠ 0 := by decide +kernel

/-- The dimensions of the eigenspaces. -/
def dim (m : ℕ) : ℤ := ([1, 24, 275, 2000, 10350, 40480, 123970, 303600, 600875, 961400] : List ℤ).getD m 0

theorem dim_sum : ∀ k < 17, (∑ m ∈ range 10, dim m * eigen m k = if k = 16 then 2042975 else 0) ∧
    ∑ m ∈ range 10, dim m * eigen m 15 * eigen m k = if k = 15 then 2042975 * 144 else 0 := by decide +kernel

end LowerBounds.Reject.Masked.Counts.BestPart
