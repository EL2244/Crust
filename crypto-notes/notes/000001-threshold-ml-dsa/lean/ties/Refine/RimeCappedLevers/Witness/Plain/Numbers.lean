import Refine.RimeCappedLevers.Proof.Math.Rows
import Refine.RimeCapped.Witness.Session.Numbers
/-! # The value and the places of the run

One value and one set of places serve the rows 33 and 41. The value is fit. -/
namespace Refine.RimeCappedLevers.Plain
open Finset Fips204
open RimeCapped.Witness (cosines cosAt cosine_eq)
set_option maxRecDepth 100000

/-- The rows 33 and 41. -/
def row₁ : RimeCapped.Row := rows₁.head (by decide)
def row₂ : RimeCappedAny.Row := rows₂.head (by decide)
def both : List Row := [lever row₁ row₁.T, lever row₂ row₂.N]
/-- The bytes of SampleInBall, the places of 1 and of -1 in c', and the spectrum. -/
def ballBytes : Bytes := [68, 32, 130, 60, 253, 230, 240, 194, 202, 54, 25, 125, 8, 100, 111, 156, 196, 197, 1, 179, 115, 69, 185, 206, 59, 152, 27, 82, 8,
  6, 7, 167, 139, 3, 226, 98, 176, 56, 109, 186, 8, 136, 57, 196, 113, 241, 127, 142, 60, 89, 60, 174, 57, 195, 118, 244, 0]
def coef (i : ℕ) : ℤ := (if (0x204800800004420060840001000090020082010000400000a400000080000ca : ℕ).testBit i then 1 else 0) -
  if (0x812000400000018000100800100400080428004020000201100000002000100 : ℕ).testBit i then 1 else 0
def chal : R := .ofFn fun i => coef i
def spec : List ℕ := [1122, 11779, 3700, 2133, 2454, 11311, 1751, 6339, 3576, 18240, 22704, 7796, 12882, 2336, 1210, 16011, 13482, 289, 123, 23070, 771,
  3052, 2786, 5475, 7473, 5897, 2136, 6089, 7570, 4937, 11030, 19110, 26051, 11691, 10988, 8697, 31006, 8261, 6407, 14, 17495, 9503,
  18306, 6502, 23046, 1524, 2685, 26039, 15116, 36603, 4804, 13594, 42926, 28745, 4293, 29481, 1132, 18891, 3555, 8627, 21745, 9146,
  46009, 1801, 13284, 21366, 15199, 17319, 14038, 16296, 19028, 13114, 36650, 3566, 16602, 6574, 2189, 11637, 7366, 10062, 29271, 16,
  39126, 6280, 40512, 15743, 18604, 14518, 13397, 12125, 15249, 17375, 17433, 14571, 8863, 149, 19019, 6907, 10800, 1918, 43921,
  2670, 21779, 5474, 15991, 9225, 23541, 1618, 477, 8333, 7078, 16833, 10704, 11004, 16530, 14092, 2691, 10862, 15757, 9365, 1397,
  8918, 17656, 22734, 3463, 5888, 3126, 2320]
/-- Each seventh place of a scored row, up to 231. -/
def taken (p : ℕ) : Bool := p % 256 % 7 = 0 ∧ p % 256 ≤ 231
def places : List ℕ := (List.range' 256 1280).filter taken
theorem ball_eq : ((sampleInBall ml65 ⟨fun _ i => ballBytes.getD i 0, fun _ i => ballBytes.getD i 0⟩ Mldsa.used (ballBytes.take 48)).filter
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
theorem passes : Passes chal := by
  refine ⟨?_, fun t h => ?_⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, coef a * if j ≤ a then coef (a - j) else -coef (256 + a - j)) ^ 2 ≤ 2048 := by
      decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_chal ha, turn]
    split
    · rw [co_chal (by omega)]
    · rw [co_chal (by omega)]
  · rw [spec_eq t h]; revert t; decide +kernel
end Refine.RimeCappedLevers.Plain
