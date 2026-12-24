import Refine.RimeEarned.Proof.Math.Rows
import Refine.RimeCappedLevers.Witness.Plain.Numbers
/-! # The value and the places of the run at row 5

The value and the places are those of the run in Refine.RimeCappedLevers.Witness.Plain.Numbers. The value is fit at row 5, and is admitted with the places. -/
namespace Refine.RimeEarned.Masked
open Finset Fips204
open RimeCapped.Witness (cosines cosAt cosine_eq every_of)
export RimeCappedLevers.Plain (ballBytes coef chal spec taken places ball_eq co_chal spec_eq)
set_option maxRecDepth 100000

/-- Row 5. -/
def five : Row := rows[2]'(by decide)
theorem passes : Passes five chal := by
  refine ⟨?_, fun t h => ?_⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, coef a * if j ≤ a then coef (a - j) else -coef (256 + a - j)) ^ 2 ≤ (five.sq : ℤ) := by
      decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_chal ha, turn]
    split
    · rw [co_chal (by omega)]
    · rw [co_chal (by omega)]
  · rw [spec_eq t h]; revert t; decide +kernel
def slope (b X : ℕ) : ℕ := (five.chi * b * X) ⌈/⌉ 2 ^ 19
def room' (a s t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - s * (spec.getD t 0 : ℕ)
def y1 := room' five.a1 (slope five.b1 five.X1)
def y0 := room' five.a2 (slope five.bA five.X2)
def yW := room' five.a2 (slope five.bW five.X2)
def gains (t : ℕ) : ℕ := (2 ^ 24 * slope (five.bB - five.bA) five.X2 * spec.getD t 0) ⌈/⌉ (y0 t).toNat
def folded (y : ℕ → ℤ) := product ((List.range 128).map (y · |>.toNat))
/-- The kernel at the distances 0, 7, 14 and so on, and the diagonal of the factor. -/
def kernel : List ℤ := [419769254666043392, -14211275255863744, -23572559646619392, 15443505864790368, 19843820662548256,
  -21234173754394304, 14605013597163648, 24690119831052768, 1646559393384736, 36838437755779296, -16621813255636032,
  23792076452961664, -8279133873299488, -8215560523134752, 19792228540039008, -12812899766471584, 15712178029975296,
  10187612309781344, -51184628875204992, 34669224324046432, 52296310046408640, -1284548238620576, -64074130545261376,
  33111177256702176, 27117647791334720, -447297890646944, -15797900362834144, 894783877175040, 41992542306359584,
  -25299347470164736, -13065754650190304, 3335772748569632, 13858462856244064, -62877294278701696]
def diagonal : List ℕ := [856241737, 856080863, 855648211, 855435142, 855116060, 854692166, 854523871, 853963087, 853962606,
  853005569, 852814327, 852403357, 852354733, 852312575, 852003111, 851923653, 851751420, 851652376, 849732383, 848849351,
  846041856, 845961350, 842041772, 840184711, 839532387, 839423881, 839208116, 839126712, 837325228, 836284624, 836162257,
  836058493, 835805250, 831398877]
theorem rooms : ∀ t < 128, 0 < y1 t ∧ 0 < y0 t ∧ 0 < yW t := by decide +kernel
theorem gains_sum : ∑ t ∈ range 128, gains t < 2 ^ 31 := by decide +kernel
theorem kernel_eq : ∀ j < 34, 32 * ∑ t ∈ range 128, gains t * cosAt cosines (7 * j * (2 * t + 1) % 512) = kernel.getD j 0 := by
  decide +kernel
theorem factor_eq : factor (fun a b => (if a = b then (2 ^ 60 - 34 * 2 ^ 36 : ℤ) else 0) -
    kernel.getD (Nat.dist (if a < 34 then a else 0) (if b < 34 then b else 0)) 0) 34 = some diagonal := by decide +kernel
theorem last : ∀ all ∈ some (product (List.replicate 5 (folded y1).1 ++ List.replicate 5 (folded y0).1 ++ [(folded yW).1] ++
      (List.range 5).flatMap fun _ => diagonal)), (five.fm : ℚ) * 2 ^ (48 * 128 * (five.l + five.k) + 30 * five.nR - five.fe : ℤ) ≤
    all.1 * 2 ^ (all.2 + five.l * (folded y1).2 + (five.k - 1 : ℕ) * (folded y0).2 + (folded yW).2) := by decide +kernel
theorem inRow_places : ∀ s < 5, inRow places (s + 1) = (List.range 34).map (7 * ·) := by decide +kernel
theorem admits : Admits five places chal := by
  unfold Admits
  extract_lets be y z1 z0 zW g kr A P
  have ey (a s : ℕ) {t : ℕ} (ht : t < 128) : y a s t = room' a s t := by simp only [y, room', spec_eq t ht]
  have eg {t : ℕ} (ht : t < 128) : g t = gains t := by simp only [g, z0, ey _ _ ht, spec_eq t ht]; rfl
  have eP (a s : ℕ) : P (y a s) = folded (room' a s) :=
    congrArg product (List.map_congr_left fun t ht => by rw [ey _ _ (List.mem_range.1 ht)])
  have ek (j : ℕ) (hj : j < 34) : kr (7 * j) = kernel.getD j 0 := by
    rw [← kernel_eq j hj]
    exact congrArg (32 * ·) (sum_congr rfl fun t ht => by rw [eg (mem_range.1 ht), cosine_eq])
  have m : five.m = 34 := rfl
  have eA (s : ℕ) (hs : s < 5) : factor (A (s + 1)) five.m = some diagonal := by
    rw [← factor_eq, m]
    refine congrArg (factor · 34) (funext fun a => funext fun b => ?_)
    have e (a : ℕ) : (inRow places (s + 1))[a]! = 7 * if a < 34 then a else 0 := by
      rw [inRow_places s hs]; split <;> simp [*]
    simp only [A, e, Nat.dist_mul_left]
    rw [ek _ (by unfold Nat.dist; split <;> split <;> omega), m]; rfl
  refine ⟨fun t ht => ?_, ?_, _, every_of fun s hs => by rw [eA s hs]; rfl, ?_⟩
  · simp only [z1, z0, zW, ey _ _ ht]; exact rooms t ht
  · rw [sum_congr rfl fun t ht => eg (mem_range.1 ht)]; exact gains_sum
  · rw [List.flatMap_congr (g := fun _ => diagonal) fun s hs => by rw [eA s (List.mem_range.1 hs)]; rfl,
      show P z1 = folded y1 from eP _ _, show P z0 = folded y0 from eP _ _, show P zW = folded yW from eP _ _]
    exact last _ rfl
end Refine.RimeEarned.Masked
