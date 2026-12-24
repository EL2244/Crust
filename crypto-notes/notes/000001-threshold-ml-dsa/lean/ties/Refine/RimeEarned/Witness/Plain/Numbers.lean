import Refine.RimeEarned.Proof.Math.Rows
import Refine.RimeCapped.Witness.Session.Numbers
/-! # The value and the places of the run

The value is fit at row 10. -/
namespace Refine.RimeEarned.Plain
open Finset Fips204
open RimeCapped.Witness (cosines cosAt cosine_eq)
set_option maxRecDepth 100000

/-- Row 10. -/
def ten : Row := rows[4]'(by decide)
/-- The bytes of SampleInBall, the places of 1 and of -1 in c', and the spectrum. -/
def ballBytes : Bytes := [124, 85, 254, 191, 109, 68, 2, 118, 147, 80, 72, 148, 87, 22, 144, 202, 64, 18, 189, 152, 121, 22, 74, 91, 7,
  104, 108, 196, 186, 185, 98, 93, 83, 149, 44, 209, 17, 121, 77, 172, 24, 202, 144, 119, 21, 211, 146, 38, 67,
  33, 67, 196, 64, 2, 65, 166, 191, 204, 22, 57, 120, 204, 133, 7, 53, 125, 38, 0]
def coef (i : ℕ) : ℤ := (if (0x4840402000001410800000400108002001000000080120010220000200640084 : ℕ).testBit i then 1 else 0) -
  if (0x2018042800a00002600100000350000228011042088050a0000104001020000 : ℕ).testBit i then 1 else 0
def chal : R := .ofFn fun i => coef i
def spec : List ℕ := [21307, 9803, 1571, 739, 4945, 12992, 24208, 17258, 10496, 18415, 26012, 2880, 21498, 16635, 17469, 12681,
  4669, 12683, 7836, 31022, 52575, 1672, 22047, 2159, 7462, 13726, 13417, 10663, 2555, 16930, 9227, 2540,
  22269, 14255, 11721, 4099, 33614, 5458, 6802, 3712, 31469, 12339, 6861, 4013, 2714, 10106, 13207, 10868,
  27000, 11612, 15455, 27408, 19101, 12650, 25699, 25078, 28806, 15966, 4928, 8938, 36285, 6932, 7714, 6122,
  6215, 18417, 18051, 7723, 1123, 35747, 6260, 1557, 41429, 24483, 15888, 8296, 30456, 1922, 4108, 2639, 22408,
  5993, 13442, 8669, 9194, 17973, 1761, 18634, 26752, 3634, 8864, 9585, 28242, 35835, 32647, 22907, 3619,
  14915, 4564, 7633, 19212, 4395, 109, 17238, 3724, 16704, 19334, 13888, 7925, 38058, 49649, 11215, 16826,
  49380, 10258, 26426, 18744, 11229, 5355, 23910, 20377, 33311, 38852, 10518, 3796, 16352, 2853, 18864]
/-- Each sixth place of a scored row, up to 240. -/
def taken (p : ℕ) : Bool := p % 256 % 6 = 0 ∧ p % 256 ≤ 240
def places : List ℕ := (List.range' 256 1792).filter taken
theorem ball_eq : ((sampleInBall ml87 ⟨fun _ i => ballBytes.getD i 0, fun _ i => ballBytes.getD i 0⟩ Mldsa.used (ballBytes.take 64)).filter
    (co · 0 = 1)).map (·.set 0 0) = some chal := by decide +kernel
theorem co_chal {i : ℕ} (h : i < 256) : co chal i = coef i := by simp [co, chal, h]
theorem spec_eq (t : ℕ) (h : t < 128) : Spec chal t = spec.getD t 0 := by
  have key : ∀ t < 128, (((∑ i ∈ range 256, coef i * cosAt cosines (i * (2 * t + 1) % 512)).natAbs + 49) ^ 2 +
    ((∑ i ∈ range 256, coef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512)).natAbs + 49) ^ 2) >>> 40 + 1 = spec.getD t 0 := by
    decide +kernel
  have e (i : Fin 256) : chal.get i = coef i := by simp [chal, Vector.get]; rfl
  rw [← key t h, Spec, Whiteout.spectrum, ← Fin.sum_univ_eq_sum_range (fun i => coef i * cosAt cosines (i * (2 * t + 1) % 512)),
    ← Fin.sum_univ_eq_sum_range (fun i => coef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512))]
  simp only [e, cosine_eq, Fin.val_ofNat, Nat.mod_eq_of_lt h]
theorem passes : Passes ten chal := by
  refine ⟨?_, fun t h => ?_⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, coef a * if j ≤ a then coef (a - j) else -coef (256 + a - j)) ^ 2 ≤ (ten.sq : ℤ) := by
      decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_chal ha, turn]
    split
    · rw [co_chal (by omega)]
    · rw [co_chal (by omega)]
  · rw [spec_eq t h]; revert t; decide +kernel
end Refine.RimeEarned.Plain
