import Refine.RimeEarned.Witness.Plain.Numbers
/-! # The value and the places of the run at row 13

The value is that of the run at row 10. It is fit at row 13, and is admitted with the places. -/
namespace Refine.RimeEarned.Prime
open Finset Fips204
open RimeCapped.Witness (cosines cosAt cosine_eq every_of)
open Plain (coef chal spec co_chal spec_eq)
set_option maxRecDepth 100000

/-- Row 13. -/
def thirteen : Row := rows[6]'(by decide)
/-- Each seventh place of a scored row, up to 231. -/
def taken (p : ℕ) : Bool := p % 256 % 7 = 0 ∧ p % 256 ≤ 231
def places : List ℕ := (List.range' 256 1792).filter taken
theorem passes : Passes thirteen chal := by
  refine ⟨?_, fun t h => ?_⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, coef a * if j ≤ a then coef (a - j) else -coef (256 + a - j)) ^ 2 ≤ (thirteen.sq : ℤ) := by
      decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_chal ha, turn]
    split
    · rw [co_chal (by omega)]
    · rw [co_chal (by omega)]
  · rw [spec_eq t h]; revert t; decide +kernel
def slope (b X : ℕ) : ℕ := (thirteen.chi * b * X) ⌈/⌉ 2 ^ 19
def room' (a s t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - s * (spec.getD t 0 : ℕ)
def y1 := room' thirteen.a1 (slope thirteen.b1 thirteen.X1)
def y0 := room' thirteen.a2 (slope thirteen.bA thirteen.X2)
def yW := room' thirteen.a2 (slope thirteen.bW thirteen.X2)
def gains (t : ℕ) : ℕ := (2 ^ 24 * slope (thirteen.bB - thirteen.bA) thirteen.X2 * spec.getD t 0) ⌈/⌉ (y0 t).toNat
def folded (y : ℕ → ℤ) := product ((List.range 128).map (y · |>.toNat))
/-- The kernel at the distances 0, 7, 14 and so on, and the diagonal of the factor. -/
def kernel : List ℤ := [433853613144539136, -11708793103256928, 65371999480407584, 26797043918940224, 7180942003020576,
  9730896029214208, 16212180299842944, 37345637669588896, 8585386834331648, 69721534315774272, 40203683254099072, 69299596704320704,
  48329963227092896, -25981008139441568, -15616089743552960, -6671156283512000, -17697865296627360, -10500019733346688,
  34014927593358400, 13936408150102976, 27371366356885408, 28092134460062784, -48388026376356448, 4417867711114400,
  -35603641895633216, -25513216431900096, -23636439935031072, -8310183260508192, -1898632800031168, 18476447060627808,
  -15687801449362016, -480536779524416, -4897277323432448, -50559748838545568]
def diagonal : List ℕ := [847977331, 847864904, 844331372, 843829854, 843703793, 843537473, 843249522, 841927939, 841809889,
  836647463, 834963503, 828579175, 824767735, 824765444, 824606510, 824544869, 824544823, 824522189, 821848893, 820848299,
  817685210, 814071724, 813822297, 812764410, 812024022, 811749175, 811270443, 811268560, 811251421, 810232219,
  810132211, 810086406, 810071424, 805976692]
theorem rooms : ∀ t < 128, 0 < y1 t ∧ 0 < y0 t ∧ 0 < yW t := by decide +kernel
theorem gains_sum : ∑ t ∈ range 128, gains t < 2 ^ 31 := by decide +kernel
theorem kernel_eq : ∀ j < 34, 32 * ∑ t ∈ range 128, gains t * cosAt cosines (7 * j * (2 * t + 1) % 512) = kernel.getD j 0 := by
  decide +kernel
theorem factor_eq : factor (fun a b => (if a = b then (2 ^ 60 - 34 * 2 ^ 36 : ℤ) else 0) -
    kernel.getD (Nat.dist (if a < 34 then a else 0) (if b < 34 then b else 0)) 0) 34 = some diagonal := by decide +kernel
theorem last : ∀ all ∈ some (product (List.replicate 7 (folded y1).1 ++ List.replicate 7 (folded y0).1 ++ [(folded yW).1] ++
      (List.range 7).flatMap fun _ => diagonal)), (thirteen.fm : ℚ) * 2 ^ (48 * 128 * (thirteen.l + thirteen.k) + 30 * thirteen.nR - thirteen.fe : ℤ) ≤
    all.1 * 2 ^ (all.2 + thirteen.l * (folded y1).2 + (thirteen.k - 1 : ℕ) * (folded y0).2 + (folded yW).2) := by decide +kernel
theorem inRow_places : ∀ s < 7, inRow places (s + 1) = (List.range 34).map (7 * ·) := by decide +kernel
theorem admits : Admits thirteen places chal := by
  unfold Admits
  extract_lets be y z1 z0 zW g kr A P
  have ey (a s : ℕ) {t : ℕ} (ht : t < 128) : y a s t = room' a s t := by simp only [y, room', spec_eq t ht]
  have eg {t : ℕ} (ht : t < 128) : g t = gains t := by simp only [g, z0, ey _ _ ht, spec_eq t ht]; rfl
  have eP (a s : ℕ) : P (y a s) = folded (room' a s) :=
    congrArg product (List.map_congr_left fun t ht => by rw [ey _ _ (List.mem_range.1 ht)])
  have ek (j : ℕ) (hj : j < 34) : kr (7 * j) = kernel.getD j 0 := by
    rw [← kernel_eq j hj]
    exact congrArg (32 * ·) (sum_congr rfl fun t ht => by rw [eg (mem_range.1 ht), cosine_eq])
  have m : thirteen.m = 34 := rfl
  have eA (s : ℕ) (hs : s < 7) : factor (A (s + 1)) thirteen.m = some diagonal := by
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
end Refine.RimeEarned.Prime
