import Refine.RimeEarned.Witness.Plain.Numbers
/-! # The value is admitted with the places -/
namespace Refine.RimeEarned.Plain
open Finset Fips204
open RimeCapped.Witness (cosines cosAt cosine_eq every_of)
set_option maxRecDepth 100000

def slope (b X : ℕ) : ℕ := (ten.chi * b * X) ⌈/⌉ 2 ^ 19
def room' (a s t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - s * (spec.getD t 0 : ℕ)
def y1 := room' ten.a1 (slope ten.b1 ten.X1)
def y0 := room' ten.a2 (slope ten.bA ten.X2)
def yW := room' ten.a2 (slope ten.bW ten.X2)
def gains (t : ℕ) : ℕ := (2 ^ 24 * slope (ten.bB - ten.bA) ten.X2 * spec.getD t 0) ⌈/⌉ (y0 t).toNat
def folded (y : ℕ → ℤ) := product ((List.range 128).map (y · |>.toNat))
/-- The kernel at the distances 0, 6, 12 and so on, and the diagonal of the factor. -/
def kernel : List ℤ := [353223054467268608, -21701270338929312, -29770673630930528, -19356605272292800, 4703559308668352,
  5770985661354752, 19505077230954336, 12777764025915904, -13282737602317696, 5913249570319072,
  734946073658752, -21276491569177856, -11193712012369088, -1494446083932064, 37943383390578432,
  14346604608305504, -8190896511786752, 37647256118552160, -26630536890587616, 18582981783904064,
  5986959760712448, 25913142906966496, -19702240511970432, -5071779474791264, 13404175310134176,
  -663032348054016, -13762852822347264, 10032202914490176, -23485013184484896, 20911653145163136,
  -6396702912928960, -31635136066884544, -28187540033056, 7220660712873632, -1388201261564832,
  -12537130140019040, -6731749903425888, 7693483282379424, -5861775581123424, 7190112170138080,
  5700849173443264]
def diagonal : List ℕ := [894257028, 893927696, 893331443, 893109557, 893077602, 893044773, 892786023, 892700000, 892529851,
  892512801, 892511708, 892213619, 892143323, 892142656, 891053936, 890942748, 890846546, 890033371,
  889435756, 889181687, 889143874, 888613268, 888231024, 888217827, 888057957, 888051500, 887915455,
  887836163, 887463338, 887104152, 887078681, 886475237, 886466264, 886390402, 886377845, 886222280,
  886206780, 886191311, 886188940, 886158302, 886139632]
theorem rooms : ∀ t < 128, 0 < y1 t ∧ 0 < y0 t ∧ 0 < yW t := by decide +kernel
theorem gains_sum : ∑ t ∈ range 128, gains t < 2 ^ 31 := by decide +kernel
theorem kernel_eq : ∀ j < 41, 32 * ∑ t ∈ range 128, gains t * cosAt cosines (6 * j * (2 * t + 1) % 512) = kernel.getD j 0 := by
  decide +kernel
theorem factor_eq : factor (fun a b => (if a = b then (2 ^ 60 - 41 * 2 ^ 36 : ℤ) else 0) -
    kernel.getD (Nat.dist (if a < 41 then a else 0) (if b < 41 then b else 0)) 0) 41 = some diagonal := by decide +kernel
theorem last : ∀ all ∈ some (product (List.replicate 7 (folded y1).1 ++ List.replicate 7 (folded y0).1 ++ [(folded yW).1] ++
      (List.range 7).flatMap fun _ => diagonal)), (ten.fm : ℚ) * 2 ^ (48 * 128 * (ten.l + ten.k) + 30 * ten.nR - ten.fe : ℤ) ≤
    all.1 * 2 ^ (all.2 + ten.l * (folded y1).2 + (ten.k - 1 : ℕ) * (folded y0).2 + (folded yW).2) := by decide +kernel
theorem inRow_places : ∀ s < 7, inRow places (s + 1) = (List.range 41).map (6 * ·) := by decide +kernel
theorem admits : Admits ten places chal := by
  unfold Admits
  extract_lets be y z1 z0 zW g kr A P
  have ey (a s : ℕ) {t : ℕ} (ht : t < 128) : y a s t = room' a s t := by simp only [y, room', spec_eq t ht]
  have eg {t : ℕ} (ht : t < 128) : g t = gains t := by simp only [g, z0, ey _ _ ht, spec_eq t ht]; rfl
  have eP (a s : ℕ) : P (y a s) = folded (room' a s) :=
    congrArg product (List.map_congr_left fun t ht => by rw [ey _ _ (List.mem_range.1 ht)])
  have ek (j : ℕ) (hj : j < 41) : kr (6 * j) = kernel.getD j 0 := by
    rw [← kernel_eq j hj]
    exact congrArg (32 * ·) (sum_congr rfl fun t ht => by rw [eg (mem_range.1 ht), cosine_eq])
  have m : ten.m = 41 := rfl
  have eA (s : ℕ) (hs : s < 7) : factor (A (s + 1)) ten.m = some diagonal := by
    rw [← factor_eq, m]
    refine congrArg (factor · 41) (funext fun a => funext fun b => ?_)
    have e (a : ℕ) : (inRow places (s + 1))[a]! = 6 * if a < 41 then a else 0 := by
      rw [inRow_places s hs]; split <;> simp [*]
    simp only [A, e, Nat.dist_mul_left]
    rw [ek _ (by unfold Nat.dist; split <;> split <;> omega), m]; rfl
  refine ⟨fun t ht => ?_, ?_, _, every_of fun s hs => by rw [eA s hs]; rfl, ?_⟩
  · simp only [z1, z0, zW, ey _ _ ht]; exact rooms t ht
  · rw [sum_congr rfl fun t ht => eg (mem_range.1 ht)]; exact gains_sum
  · rw [List.flatMap_congr (g := fun _ => diagonal) fun s hs => by rw [eA s (List.mem_range.1 hs)]; rfl,
      show P z1 = folded y1 from eP _ _, show P z0 = folded y0 from eP _ _, show P zW = folded yW from eP _ _]
    exact last _ rfl
end Refine.RimeEarned.Plain
