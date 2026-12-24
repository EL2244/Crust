import Refine.LargeEngine.Statement.Base
import Refine.SeedEngine.Proof.Galois
/-! # Points and their coordinates -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Finset Polynomial Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
variable {ρ : Ring}

theorem size_dvd_pub (ρ : Ring) : size ρ ∣ pub ρ := by cases ρ <;> simp only [size, pub] <;> norm_num
theorem one_lt_pub (ρ : Ring) : 1 < pub ρ := by cases ρ <;> simp only [pub] <;> norm_num
theorem one_lt_size (ρ : Ring) : 1 < size ρ := by cases ρ <;> simp only [size] <;> norm_num
instance pubAbove : Fact (1 < pub ρ) := ⟨one_lt_pub ρ⟩
instance sizeAbove : Fact (1 < size ρ) := ⟨one_lt_size ρ⟩
instance pubDvd : Fact (pub ρ ∣ pub ρ) := ⟨dvd_rfl⟩
instance sizeDvd : Fact (size ρ ∣ pub ρ) := ⟨size_dvd_pub ρ⟩
theorem coords_pos (ρ : Ring) : 0 < coords ρ := by cases ρ <;> simp [coords]
theorem coords_le (ρ : Ring) : coords ρ ≤ 8 := by cases ρ <;> simp [coords]
theorem coords_eq (h : ρ ≠ .Q) : coords ρ = 8 := by cases ρ <;> simp_all [coords]
theorem coords_Q : coords .Q = 1 := rfl

/-! ## The rings of points are the Galois rings -/
theorem pt_bit : Pt .Bit = GR 8 1 := rfl
theorem pt_small : Pt .Small = GR 8 64 := rfl
theorem pt_wide : Pt .Wide = GR 8 64 := rfl
theorem pt_huge : Pt .Huge = GR 8 128 := rfl
theorem zed_bit : zed .Bit = genG 8 1 := rfl
theorem zed_small : zed .Small = genG 8 64 := rfl
theorem zed_wide : zed .Wide = genG 8 64 := rfl
theorem zed_huge : zed .Huge = genG 8 128 := rfl
theorem eight : Degree 8 := .inr (.inr rfl)

theorem modulus_eq (h : ρ ≠ .Q) {R : Type} [CommRing R] (z : R) : modulus ρ z = z ^ 8 + z ^ 4 + z ^ 3 + z + 1 := by
  have := modulusE_eq eight z
  rw [if_pos rfl] at this
  cases ρ <;> first | exact this | exact absurd rfl h
theorem modulus_map (ρ : Ring) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (z : R) : φ (modulus ρ z) = modulus ρ (φ z) := by
  cases ρ <;> first | exact modulusE_map φ 8 z | rfl
theorem monic_modulus (ρ : Ring) : (modulus ρ X : (ZMod (pub ρ))[X]).Monic := by
  by_cases h : ρ = .Q
  · subst h; exact monic_X
  · rw [modulus_eq h]; monicity!
theorem degree_modulus (ρ : Ring) : (modulus ρ X : (ZMod (pub ρ))[X]).natDegree = coords ρ := by
  by_cases h : ρ = .Q
  · subst h; exact natDegree_X
  · rw [modulus_eq h, coords_eq h]; compute_degree!
theorem modulus_zed (ρ : Ring) : modulus ρ (zed ρ) = 0 := by
  rw [zed, ← AdjoinRoot.mk_X, ← modulus_map, AdjoinRoot.mk_self]
theorem zed_Q : zed .Q = 0 := modulus_zed .Q
theorem zed_eight (h : ρ ≠ .Q) : zed ρ ^ 8 = -(zed ρ ^ 4 + zed ρ ^ 3 + zed ρ + 1) := by
  have := modulus_zed ρ
  rw [modulus_eq h] at this
  linear_combination this

/-! ## Integers as points -/
theorem of_int (a : ℤ) : AdjoinRoot.of _ (a : ZMod (pub ρ)) = (a : Pt ρ) := map_intCast _ a
theorem cast_congr {a b : ℤ} (h : (a : ZMod (pub ρ)) = b) : (a : Pt ρ) = b := by rw [← of_int, h, of_int]
theorem pub_zero (ρ : Ring) : ((pub ρ : ℕ) : Pt ρ) = 0 := by
  have := cast_congr (ρ := ρ) (a := (pub ρ : ℕ)) (b := 0) (by simp)
  exact_mod_cast this
/-- An equation modulo the public modulus holds modulo each of its divisors. -/
theorem down {N : ℕ} [h : Fact (N ∣ pub ρ)] {a b : ℤ} (e : (a : ZMod (pub ρ)) = b) : (a : ZMod N) = b := by
  have := congrArg (ZMod.castHom h.out (ZMod N)) e
  rwa [map_intCast, map_intCast] at this
theorem to_size {a b : ℤ} (e : (a : ZMod (pub ρ)) = b) : (a : ZMod (size ρ)) = b := down e

/-! ## elem and coord -/
theorem elem_congr {f g : ℕ → ℤ} (h : ∀ c < coords ρ, (f c : ZMod (pub ρ)) = g c) : elem ρ f = elem ρ g :=
  sum_congr rfl fun c hc => by rw [cast_congr (h c (mem_range.1 hc))]
theorem elem_inj {f g : ℕ → ℤ} (e : elem ρ f = elem ρ g) : ∀ c < coords ρ, (f c : ZMod (pub ρ)) = g c := by
  intro c hc
  refine sub_eq_zero.1 (Rings.coeffs_zero (monic_modulus ρ) (degree_modulus ρ) (fun i => (f i : ZMod (pub ρ)) - g i) ?_ c hc)
  rw [← sub_eq_zero, elem, elem, ← sum_sub_distrib] at e
  rw [← e]
  exact sum_congr rfl fun i _ => by rw [map_sub, of_int, of_int, sub_mul]; rfl
theorem elem_onto (y : Pt ρ) : ∃ f : ℕ → ℤ, (∀ c, 0 ≤ f c ∧ f c < pub ρ) ∧ (∀ c, coords ρ ≤ c → f c = 0) ∧ elem ρ f = y := by
  let b := AdjoinRoot.powerBasis' (monic_modulus ρ)
  have hd : b.dim = coords ρ := degree_modulus ρ
  have pos := one_lt_pub ρ
  refine ⟨fun c => if h : c < b.dim then ((b.basis.repr y ⟨c, h⟩).val : ℕ) else 0, fun c => ?_, fun c hc => dif_neg (by omega), ?_⟩
  · dsimp only
    split
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
    · exact ⟨le_rfl, by omega⟩
  · conv_rhs => rw [← b.basis.sum_repr y]
    rw [elem, ← hd, Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2, PowerBasis.basis_eq_pow, Algebra.smul_def, ← of_int, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
theorem coord_spec (y : Pt ρ) :
    (∀ c, 0 ≤ coord ρ y c ∧ coord ρ y c < pub ρ) ∧ (∀ c, coords ρ ≤ c → coord ρ y c = 0) ∧ elem ρ (coord ρ y) = y :=
  Classical.epsilon_spec (elem_onto y)
@[simp] theorem elem_coord (y : Pt ρ) : elem ρ (coord ρ y) = y := (coord_spec y).2.2
theorem coord_nonneg (y : Pt ρ) (c : ℕ) : 0 ≤ coord ρ y c := ((coord_spec y).1 c).1
theorem coord_lt (y : Pt ρ) (c : ℕ) : coord ρ y c < pub ρ := ((coord_spec y).1 c).2
theorem coord_past (y : Pt ρ) {c : ℕ} (h : coords ρ ≤ c) : coord ρ y c = 0 := (coord_spec y).2.1 c h
theorem coord_elem (f : ℕ → ℤ) {c : ℕ} (h : c < coords ρ) : coord ρ (elem ρ f) c = f c % pub ρ := by
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (elem_inj (elem_coord (elem ρ f)) c h)
  rwa [Int.emod_eq_of_lt (coord_nonneg _ c) (coord_lt _ c)] at this
/-- Two points with the same coordinates modulo the public modulus are equal. -/
theorem point_ext {x y : Pt ρ} (h : ∀ c < coords ρ, (coord ρ x c : ZMod (pub ρ)) = coord ρ y c) : x = y := by
  rw [← elem_coord x, elem_congr h, elem_coord]

theorem elem_zero : elem ρ (fun _ => 0) = 0 := by simp [elem]
theorem elem_add (f g : ℕ → ℤ) : elem ρ (fun c => f c + g c) = elem ρ f + elem ρ g := by
  simp only [elem, Int.cast_add, add_mul, sum_add_distrib]
theorem elem_neg (f : ℕ → ℤ) : elem ρ (fun c => -f c) = -elem ρ f := by simp only [elem, Int.cast_neg, neg_mul, sum_neg_distrib]
theorem elem_sub (f g : ℕ → ℤ) : elem ρ (fun c => f c - g c) = elem ρ f - elem ρ g := by
  simp only [elem, Int.cast_sub, sub_mul, sum_sub_distrib]
theorem elem_scale (a : ℤ) (f : ℕ → ℤ) : elem ρ (fun c => a * f c) = a * elem ρ f := by
  simp only [elem, Int.cast_mul, mul_assoc, mul_sum]
theorem elem_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℤ) : elem ρ (fun c => ∑ k ∈ s, f k c) = ∑ k ∈ s, elem ρ (f k) := by
  simp only [elem, Int.cast_sum, sum_mul]
  exact sum_comm
theorem elem_single (a : ℤ) {k : ℕ} (h : k < coords ρ) : elem ρ (fun c => if c = k then a else 0) = a * zed ρ ^ k := by
  simp [elem, h]
theorem elem_const (a : ℤ) : elem ρ (fun c => if c = 0 then a else 0) = a := by rw [elem_single a (coords_pos ρ), pow_zero, mul_one]
theorem elem_along (f : ℕ → ℕ) : elem ρ (fun c => f c) = along (zed ρ) (coords ρ) f := by simp [elem, along]
theorem elem_Q (f : ℕ → ℤ) : elem .Q f = f 0 := by simp [elem, coords]
theorem elem_digits (h : ρ ≠ .Q) {a : ℕ} (ha : a < 256) : elem ρ (fun c => ((a.testBit c).toNat : ℕ)) = digits (zed ρ) a := by
  rw [elem_along, coords_eq h, digits_along _ (d := 8) ha]

/-! ## Coordinates modulo a divisor N of the public modulus, such as pub ρ or size ρ -/
section
variable {N : ℕ} [Fact (N ∣ pub ρ)]
theorem coord_elem_mod (f : ℕ → ℤ) {c : ℕ} (h : c < coords ρ) : (coord ρ (elem ρ f) c : ZMod N) = f c :=
  down (elem_inj (elem_coord (elem ρ f)) c h)
/-- To find the coordinates of y, write it as elem f. -/
theorem coord_of {y : Pt ρ} {f : ℕ → ℤ} (e : elem ρ f = y) (past : ∀ c, coords ρ ≤ c → (f c : ZMod N) = 0) (c : ℕ) :
    (coord ρ y c : ZMod N) = f c := by
  by_cases h : c < coords ρ
  · rw [← e, coord_elem_mod f h]
  · rw [coord_past y (by omega), past c (by omega), Int.cast_zero]
theorem coord_add (x y : Pt ρ) (c : ℕ) : (coord ρ (x + y) c : ZMod N) = coord ρ x c + coord ρ y c := by
  rw [coord_of (f := fun c => coord ρ x c + coord ρ y c) (by rw [elem_add, elem_coord, elem_coord])
    (fun c h => by simp [coord_past _ h]), Int.cast_add]
theorem coord_scale (a : ℤ) (y : Pt ρ) (c : ℕ) : (coord ρ (a * y) c : ZMod N) = a * coord ρ y c := by
  rw [coord_of (f := fun c => a * coord ρ y c) (by rw [elem_scale, elem_coord]) (fun c h => by simp [coord_past _ h]), Int.cast_mul]
theorem coord_scale_nat (a : ℕ) (y : Pt ρ) (c : ℕ) : (coord ρ (a * y) c : ZMod N) = a * coord ρ y c := by
  exact_mod_cast coord_scale (N := N) a y c
theorem coord_neg (y : Pt ρ) (c : ℕ) : (coord ρ (-y) c : ZMod N) = -coord ρ y c := by simpa using coord_scale (N := N) (-1) y c
theorem coord_sub (x y : Pt ρ) (c : ℕ) : (coord ρ (x - y) c : ZMod N) = coord ρ x c - coord ρ y c := by
  rw [sub_eq_add_neg, coord_add, coord_neg, sub_eq_add_neg]
theorem coord_zero_mod (c : ℕ) : (coord ρ 0 c : ZMod N) = 0 := by simpa using coord_scale (N := N) 0 (0 : Pt ρ) c
theorem coord_sum {ι : Type} (s : Finset ι) (y : ι → Pt ρ) (c : ℕ) : (coord ρ (∑ k ∈ s, y k) c : ZMod N) = ∑ k ∈ s, (coord ρ (y k) c : ZMod N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coord_zero_mod c
  | insert a s h ih => rw [sum_insert h, sum_insert h, coord_add, ih]
theorem coord_int (a : ℤ) (c : ℕ) : (coord ρ a c : ZMod N) = if c = 0 then (a : ZMod N) else 0 := by
  rw [coord_of (elem_const a) (fun c h => by have := coords_pos ρ; rw [if_neg (by omega), Int.cast_zero])]
  split <;> simp
theorem coord_one_mod (c : ℕ) : (coord ρ 1 c : ZMod N) = if c = 0 then 1 else 0 := by simpa using coord_int (ρ := ρ) (N := N) 1 c
theorem coord_power {k : ℕ} (h : k < coords ρ) (c : ℕ) : (coord ρ (zed ρ ^ k) c : ZMod N) = if c = k then 1 else 0 := by
  rw [coord_of (f := fun c => if c = k then 1 else 0) (by rw [elem_single 1 h, Int.cast_one, one_mul])
    (fun c h => by rw [if_neg (by omega), Int.cast_zero])]
  split <;> simp
/-- A product is linear in the coordinates of a factor. -/
theorem coord_mul_elem (y : Pt ρ) (f : ℕ → ℤ) (c : ℕ) :
    (coord ρ (y * elem ρ f) c : ZMod N) = ∑ k ∈ range (coords ρ), (coord ρ (y * zed ρ ^ k) c : ZMod N) * f k := by
  rw [elem, mul_sum, coord_sum]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm, coord_scale, mul_comm]
theorem coord_mul (y x : Pt ρ) (c : ℕ) :
    (coord ρ (y * x) c : ZMod N) = ∑ k ∈ range (coords ρ), (coord ρ (y * zed ρ ^ k) c : ZMod N) * coord ρ x k := by
  rw [← coord_mul_elem, elem_coord]
/-- Points have the same coordinates modulo N exactly if N divides their difference. -/
theorem near_iff (x y : Pt ρ) : (∀ c < coords ρ, (coord ρ x c : ZMod N) = coord ρ y c) ↔ (N : Pt ρ) ∣ x - y := by
  refine ⟨fun h => ?_, fun ⟨t, e⟩ c _ => ?_⟩
  · rw [← elem_coord x, ← elem_coord y, ← elem_sub]
    refine dvd_sum fun c hc => Dvd.dvd.mul_right ?_ _
    obtain ⟨t, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h c (mem_range.1 hc)).symm
    exact ⟨t, by dsimp only; rw [e]; push_cast; rfl⟩
  · rw [← sub_eq_zero, ← coord_sub, e, coord_scale_nat, ZMod.natCast_self, zero_mul]
theorem near_of_dvd {x y : Pt ρ} (h : (N : Pt ρ) ∣ x - y) (c : ℕ) : (coord ρ x c : ZMod N) = coord ρ y c := by
  by_cases hc : c < coords ρ
  · exact (near_iff x y).2 h c hc
  · rw [coord_past x (by omega), coord_past y (by omega)]
theorem elem_near {f g : ℕ → ℤ} (h : ∀ c < coords ρ, (f c : ZMod N) = g c) : (N : Pt ρ) ∣ elem ρ f - elem ρ g :=
  (near_iff _ _).1 fun c hc => by rw [coord_elem_mod f hc, coord_elem_mod g hc, h c hc]
end

theorem coord_zero (c : ℕ) : coord ρ 0 c = 0 := by
  by_cases h : c < coords ρ
  · rw [← elem_zero, coord_elem _ h, Int.zero_emod]
  · exact coord_past _ (by omega)
theorem coord_Q (a : ℤ) : coord .Q a 0 = a % q := by
  have := coord_elem (ρ := .Q) (fun _ => a) (c := 0) Nat.one_pos
  rwa [elem_Q] at this
theorem point_ofPoints (count : ℕ) (y : ℕ → Pt ρ) (i : ℕ) : (Grid.ofPoints ρ count y).point ρ 0 i = y i := by
  simp only [Grid.point, Grid.ofPoints, zero_mul, zero_add]
  exact elem_coord _
/-- The coordinates are those of the Galois ring. -/
theorem coord_wide (y : GR 8 64) {c : ℕ} (h : c < 8) : coord .Wide y c = ((coordsG 8 64 y)[c]! : ℕ) := by
  have s := coordsOn_spec (monic_G eight 64) (degree_G eight (by norm_num)) y
  have e : elem .Wide (fun c => ((coordsG 8 64 y)[c]! : ℕ)) = y := (elem_along _).trans s.2.2
  conv_lhs => rw [← e]
  rw [coord_elem _ h, Int.emod_eq_of_lt (Int.natCast_nonneg _)]
  rw [getElem!_pos (coordsG 8 64 y) c (h.trans_eq s.1.symm)]
  exact_mod_cast s.2.1 _ (List.getElem_mem _)

end Refine.LargeEngine.Proof
