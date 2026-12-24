import Model.Smooth.Vec
import Model.Smooth.ExpBounds
namespace Sm.W
open Sig

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_step : ∀ n k, choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  intro n
  induction n with
  | zero => intro k; show 0 * (k + 1) = _; rw [Nat.zero_sub, Nat.mul_zero, Nat.zero_mul]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have h : choose n 1 * 1 = choose n 0 * (n - 0) := ih 0
      show (choose n 0 + choose n 1) * 1 = 1 * (n + 1 - 0)
      rw [choose_zero] at h ⊢
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      show (choose n (k + 1) + choose n (k + 1 + 1)) * (k + 1 + 1) = (choose n k + choose n (k + 1)) * (n + 1 - (k + 1))
      rw [Nat.add_mul, Nat.add_mul, h2, Nat.add_sub_add_right, ← h1]
      rcases Nat.lt_or_ge k n with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
        rw [show k + 1 + j - (k + 1) = j by omega, show k + 1 + j - k = j + 1 by omega]
        simp only [Nat.mul_add, Nat.mul_one]; omega
      · have z : choose n (k + 1) = 0 := by
          rw [show n - k = 0 by omega, Nat.mul_zero] at h1
          rcases Nat.mul_eq_zero.1 h1 with e | e <;> omega
        rw [z]; simp

def cF (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => cF n k * (n - k) / (k + 1)

theorem cF_eq (n k : Nat) : cF n k = choose n k := by
  induction k with
  | zero => exact (choose_zero n).symm
  | succ k ih => rw [cF, ih, ← choose_step, Nat.mul_div_cancel _ (by omega)]

def Blist : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8, 9, 10,
  10, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 28, 30, 32, 34, 37, 39, 41, 44, 47, 50, 53, 57, 60,
  64, 69, 73, 78, 83, 88, 94, 100, 106, 113, 120, 128, 136, 145, 155, 165, 175, 186, 198, 211, 225, 239, 255, 271,
  289, 307, 327, 348, 370, 394, 420, 447, 475, 506, 538, 573, 610, 649, 691, 735, 782, 833, 886, 943, 1004, 1068,
  1137, 1210, 1288, 1371, 1459, 1553, 1652, 1759, 1872, 1992, 2120, 2256, 2401, 2555, 2720, 2894, 3080, 3278, 3489,
  3713, 3952, 4206, 4476, 4764, 5070, 5396, 5742, 6111, 6504, 6922, 7367, 7840, 8344, 8880, 9450, 10058, 10704, 11392,
  12123, 12902, 13731, 14614, 15553, 16552, 17616, 18747, 19952, 21234, 22598, 24050, 25596, 27240, 28990, 30853,
  32835, 34945, 37190, 39580, 42123, 44830, 47710, 50775, 54038, 57510, 61205, 65137, 69322, 73777, 78517, 83562,
  88930, 94644, 100725, 107197, 114085, 121415, 129216, 137518, 146354, 155757, 165765, 176415, 187750, 199813,
  212651, 226314, 240855, 256331, 272800, 290328, 308982, 328834, 349962, 372447, 396377, 421845, 448949, 477794,
  508493, 541164, 575934, 612939, 652321, 694233, 738838, 786309, 836830, 890597, 947818, 1008717, 1073528, 1142503,
  1215910, 1294033, 1377175, 1465660, 1559830, 1660051, 1766710, 1880223, 2001029, 2129597, 2266425, 2412045, 2567021,
  2731954, 2907485, 3094293, 3293104, 3504689, 3729868, 3969515, 4224560, 4495992, 4784863, 5092295, 5419479, 5767685,
  6138264, 6532653, 6952381, 7399078, 7874475, 8380417]
def blist : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8,
  9, 9, 10, 10, 11, 11, 12, 13, 14, 15, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 34, 36, 39, 41, 44, 46,
  49, 53, 56, 59, 63, 67, 72, 76, 81, 86, 92, 97, 104, 110, 117, 125, 133, 141, 150, 160, 170, 181, 193, 205, 218,
  232, 247, 263, 280, 298, 317, 337, 359, 382, 406, 433, 460, 490, 521, 555, 590, 628, 669, 712, 757, 806, 858, 913,
  971, 1034, 1100, 1171, 1246, 1326, 1411, 1502, 1598, 1701, 1810, 1926, 2050, 2182, 2322, 2471, 2630, 2799, 2978,
  3170, 3373, 3590, 3821, 4066, 4327, 4605, 4901, 5216, 5551, 5908, 6287, 6691, 7121, 7579, 8066, 8584, 9135, 9722,
  10347, 11012, 11719, 12472, 13273, 14126, 15034, 16000, 17027, 18121, 19286, 20525, 21844, 23247, 24741, 26330,
  28022, 29822, 31738, 33778, 35948, 38257, 40715, 43331, 46115, 49078, 52232, 55588, 59159, 62960, 67005, 71310,
  75892, 80768, 85958, 91480, 97358, 103613, 110271, 117355, 124896, 132920, 141460, 150549, 160222, 170517, 181472,
  193132, 205541, 218747, 232802, 247760, 263678, 280620, 298650, 317838, 338260, 359993, 383123, 407739, 433936,
  461817, 491489, 523068]
def Bt (m : Nat) : Nat := Blist.getD m 1
def bt (m : Nat) : Nat := blist.getD m 1

theorem tabs_ok : ∀ m, m < 257 → 0 < Bt m ∧ 𝐪ₙ ^ m < (Bt m + 1) ^ 256 ∧ 0 < bt m ∧
    2 * (256 * ((bt m - 1) * (bt m - 1))) ^ 256 < 𝐪ₙ ^ (2 * m) := by decide +kernel

def SS : Nat := 2 ^ 48
def S64 : Nat := 2 ^ 64
def DD : Nat := SS ^ 256
theorem SS_pos : 0 < SS := by decide
theorem S64_pos : 0 < S64 := by decide
def nR (σ B : Nat) : Nat := 1287 * max σ ((32 * B + 4) / 5) * SS / (1000 * σ) + 1
def hi1 (σ b : Nat) : Nat := negHi S64 18 (b * b) (8 * (σ * σ))
def hi2 (σ b : Nat) : Nat := negHi S64 18 (b * b) (σ * σ)
def hB (σ b : Nat) : Nat := 2 * hi1 σ b * S64 / (S64 - hi2 σ b) + 1
def nB (σ b : Nat) : Nat := SS * (S64 + hB σ b) * 100000000 / (S64 * σ * 250662827) + 1
def okB (σ b : Nat) : Bool := decide (hi2 σ b < S64) && decide (b * b ≤ σ * σ * 2 ^ 18)
def num (σ mB m : Nat) : Nat := if m < mB then nR σ (Bt m) ^ 256 else 𝐪ₙ ^ m * nB σ (bt m) ^ 256
def okN (σ mB m : Nat) : Bool := decide (m < mB) || okB σ (bt m)
def kS (σ m : Nat) : Nat := min 120 (σ * σ / (256 * (Bt m * Bt m)))
def N2 (σ mB m : Nat) : Nat := if 0 < kS σ m then 2 ^ 14 else num σ mB m ^ 6
def D2 (σ m : Nat) : Nat := if 0 < kS σ m then 2 ^ (27 * kS σ m) else DD ^ 6
def ok2 (σ mB m : Nat) : Bool := decide (0 < kS σ m) || (okN σ mB m && decide (DD ≤ num σ mB m))
def wt (m : Nat) : Nat := if m = 256 then 7680 else 1
def chk (σ₁ m₁ σ₂ m₂ X m : Nat) : Bool := okN σ₁ m₁ m && ok2 σ₂ m₂ m &&
  decide (cF 256 m * num σ₁ m₁ m ^ 5 * N2 σ₂ m₂ m * (2 ^ X * 8192) ≤ wt m * (𝐪ₙ ^ m * DD) ^ 5 * D2 σ₂ m)

theorem chk_whole : ∀ i, i < 256 → chk 11432 177 1809 147 2283 (i + 1) = true := by decide +kernel
end Sm.W
