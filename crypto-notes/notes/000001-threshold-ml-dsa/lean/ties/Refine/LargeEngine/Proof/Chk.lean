import Refine.LargeEngine.Statement.Ring
import Refine.LargeEngine.Proof.Pointed.Elems
/-! # General facts on the check rings and their readings -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Rust Finset Polynomial Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)

/-! ## Sums along the powers of a root -/
section
variable {N d : ℕ} {p : (ZMod N)[X]} (hp : p.Monic) (hd : p.natDegree = d)
theorem adjoin_zero (p : (ZMod N)[X]) : ((N : ℕ) : AdjoinRoot p) = 0 := by
  rw [← map_natCast (AdjoinRoot.of p), ZMod.natCast_self, map_zero]
include hp hd
theorem sums_inj {f g : ℕ → ℤ} (e : ∑ i ∈ range d, (f i : AdjoinRoot p) * AdjoinRoot.root p ^ i =
    ∑ i ∈ range d, (g i : AdjoinRoot p) * AdjoinRoot.root p ^ i) : ∀ i < d, (f i : ZMod N) = g i := by
  intro c hc
  refine sub_eq_zero.1 (Rings.coeffs_zero hp hd (fun i => (f i : ZMod N) - g i) ?_ c hc)
  rw [← sub_eq_zero, ← sum_sub_distrib] at e
  rw [← e]
  exact sum_congr rfl fun i _ => by rw [map_sub, map_intCast, map_intCast, sub_mul]
theorem sums_onto (pos : 0 < N) (y : AdjoinRoot p) : ∃ f : ℕ → ℤ, (∀ i, 0 ≤ f i ∧ f i < N) ∧ (∀ i, d ≤ i → f i = 0) ∧
    ∑ i ∈ range d, (f i : AdjoinRoot p) * AdjoinRoot.root p ^ i = y := by
  have : NeZero N := ⟨by omega⟩
  let b := AdjoinRoot.powerBasis' hp
  obtain rfl : b.dim = d := hd
  refine ⟨fun c => if h : c < b.dim then ((b.basis.repr y ⟨c, h⟩).val : ℕ) else 0, fun c => ?_, fun c hc => dif_neg (by omega), ?_⟩
  · dsimp only
    split
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
    · exact ⟨le_rfl, by omega⟩
  · conv_rhs => rw [← b.basis.sum_repr y]
    rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [dif_pos j.2, PowerBasis.basis_eq_pow, Algebra.smul_def, ← map_intCast (algebraMap (ZMod N) (AdjoinRoot p)), Int.cast_natCast,
      ZMod.natCast_zmod_val]
    rfl
end

variable {ρ : Ring}
theorem degree_pos (ρ : Ring) : 0 < degreeOf ρ := by cases ρ <;> simp [degreeOf]
theorem degree_le (ρ : Ring) : degreeOf ρ ≤ 256 := by cases ρ <;> simp [degreeOf]
theorem degree_eq (h : ρ ≠ .Q) : degreeOf ρ = 256 := by cases ρ <;> simp_all [degreeOf]
theorem size_pos (ρ : Ring) : 0 < size ρ := Nat.zero_lt_of_lt (one_lt_size ρ)
theorem size_dvd_wide (q : ρ ≠ .Q) (h : ρ ≠ .Huge) : size ρ ∣ 2 ^ 64 := by
  cases ρ <;> first | exact absurd rfl h | exact absurd rfl q | norm_num [size]
theorem size_le_wide (h : ρ ≠ .Huge) : size ρ ≤ 2 ^ 64 := by cases ρ <;> first | exact absurd rfl h | norm_num [size]

/-! ## ofCoefs -/
theorem ofCoefs_zero : ofCoefs ρ (fun _ => 0) = 0 := by simp [ofCoefs]
theorem ofCoefs_add (f g : ℕ → ℤ) : ofCoefs ρ (fun i => f i + g i) = ofCoefs ρ f + ofCoefs ρ g := by
  simp only [ofCoefs, Int.cast_add, add_mul, sum_add_distrib]
theorem ofCoefs_neg (f : ℕ → ℤ) : ofCoefs ρ (fun i => -f i) = -ofCoefs ρ f := by
  simp only [ofCoefs, Int.cast_neg, neg_mul, sum_neg_distrib]
theorem ofCoefs_sub (f g : ℕ → ℤ) : ofCoefs ρ (fun i => f i - g i) = ofCoefs ρ f - ofCoefs ρ g := by
  simp only [ofCoefs, Int.cast_sub, sub_mul, sum_sub_distrib]
theorem ofCoefs_scale (a : ℤ) (f : ℕ → ℤ) : ofCoefs ρ (fun i => a * f i) = a * ofCoefs ρ f := by
  simp only [ofCoefs, Int.cast_mul, mul_assoc, mul_sum]
theorem ofCoefs_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℤ) : ofCoefs ρ (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, ofCoefs ρ (f k) := by
  simp only [ofCoefs, Int.cast_sum, sum_mul]
  exact sum_comm
theorem ofCoefs_single (a : ℤ) {k : ℕ} (h : k < degreeOf ρ) : ofCoefs ρ (fun i => if i = k then a else 0) = a * ex ρ ^ k := by
  simp [ofCoefs, h]
theorem ofCoefs_const (a : ℤ) : ofCoefs ρ (fun i => if i = 0 then a else 0) = a := by
  rw [ofCoefs_single a (degree_pos ρ), pow_zero, mul_one]
theorem ofCoefs_along (f : ℕ → ℕ) : ofCoefs ρ (fun i => f i) = along (ex ρ) (degreeOf ρ) f := by simp [ofCoefs, along]
theorem ofCoefs_same {f g : ℕ → ℤ} (e : ∀ i < degreeOf ρ, f i = g i) : ofCoefs ρ f = ofCoefs ρ g :=
  sum_congr rfl fun i hi => by rw [e i (mem_range.1 hi)]
/-- Coefficients that stop at n. -/
theorem ofCoefs_short {n : ℕ} (hn : n ≤ degreeOf ρ) (f : ℕ → ℤ) :
    ofCoefs ρ (fun i => if i < n then f i else 0) = ∑ i ∈ range n, (f i : Chk ρ) * ex ρ ^ i := by
  rw [ofCoefs, ← sum_subset (range_subset_range.2 hn) fun i _ hi => by rw [if_neg (by simpa using hi), Int.cast_zero, zero_mul]]
  exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]

section
variable (h : ρ ≠ .Huge)
include h
theorem size_chk : ((size ρ : ℕ) : Chk ρ) = 0 := by
  cases ρ
  · exact adjoin_zero (N := 2) _
  · exact adjoin_zero (N := 2 ^ 32) _
  · exact adjoin_zero (N := 2 ^ 64) _
  · exact adjoin_zero (N := q) _
  · exact absurd rfl h
/-- Integers that agree modulo the size are one element. -/
theorem chk_cast {a b : ℤ} (e : (a : ZMod (size ρ)) = b) : (a : Chk ρ) = b := by
  obtain ⟨t, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← Int.cast_sub, e, Int.cast_mul, Int.cast_natCast, size_chk h, zero_mul]
theorem chk_cast_nat {a : ℕ} {b : ℤ} (e : (a : ZMod (size ρ)) = b) : (a : Chk ρ) = b := by
  rw [← Int.cast_natCast] at e ⊢
  exact chk_cast h e
theorem chk_cast_pub {a b : ℤ} (e : (a : ZMod (pub ρ)) = b) : (a : Chk ρ) = b := chk_cast h (to_size e)
theorem sums_congr {d : ℕ} {f g : ℕ → ℤ} (e : ∀ i < d, (f i : ZMod (size ρ)) = g i) :
    ∑ i ∈ range d, (f i : Chk ρ) * ex ρ ^ i = ∑ i ∈ range d, (g i : Chk ρ) * ex ρ ^ i :=
  sum_congr rfl fun i hi => by rw [chk_cast h (e i (mem_range.1 hi))]
theorem ofCoefs_congr {f g : ℕ → ℤ} (e : ∀ i < degreeOf ρ, (f i : ZMod (size ρ)) = g i) : ofCoefs ρ f = ofCoefs ρ g := sums_congr h e
theorem ofCoefs_inj {f g : ℕ → ℤ} (e : ofCoefs ρ f = ofCoefs ρ g) : ∀ i < degreeOf ρ, (f i : ZMod (size ρ)) = g i := by
  cases ρ
  · exact sums_inj (N := 2) Rings.monic_K Rings.degree_K e
  · exact sums_inj (N := 2 ^ 32) (monic_L 32) (degree_L (by norm_num)) e
  · exact sums_inj (N := 2 ^ 64) (monic_L 64) (degree_L (by norm_num)) e
  · exact sums_inj (N := q) Rings.monic_F Rings.degree_F e
  · exact absurd rfl h
theorem ofCoefs_onto (y : Chk ρ) : ∃ f : ℕ → ℤ, (∀ i, 0 ≤ f i ∧ f i < size ρ) ∧ (∀ i, degreeOf ρ ≤ i → f i = 0) ∧ ofCoefs ρ f = y := by
  cases ρ
  · exact sums_onto (N := 2) Rings.monic_K Rings.degree_K (by norm_num) y
  · exact sums_onto (N := 2 ^ 32) (monic_L 32) (degree_L (by norm_num)) (by norm_num) y
  · exact sums_onto (N := 2 ^ 64) (monic_L 64) (degree_L (by norm_num)) (by norm_num) y
  · exact sums_onto (N := q) Rings.monic_F Rings.degree_F (by norm_num) y
  · exact absurd rfl h

/-! ## coef -/
theorem coef_spec (y : Chk ρ) :
    (∀ i, 0 ≤ coef ρ y i ∧ coef ρ y i < size ρ) ∧ (∀ i, degreeOf ρ ≤ i → coef ρ y i = 0) ∧ ofCoefs ρ (coef ρ y) = y :=
  Classical.epsilon_spec (ofCoefs_onto h y)
theorem ofCoefs_coef (y : Chk ρ) : ofCoefs ρ (coef ρ y) = y := (coef_spec h y).2.2
theorem coef_nonneg (y : Chk ρ) (i : ℕ) : 0 ≤ coef ρ y i := ((coef_spec h y).1 i).1
theorem coef_lt (y : Chk ρ) (i : ℕ) : coef ρ y i < size ρ := ((coef_spec h y).1 i).2
theorem coef_past (y : Chk ρ) {i : ℕ} (hi : degreeOf ρ ≤ i) : coef ρ y i = 0 := (coef_spec h y).2.1 i hi
theorem coef_ofCoefs_mod (f : ℕ → ℤ) {i : ℕ} (hi : i < degreeOf ρ) : (coef ρ (ofCoefs ρ f) i : ZMod (size ρ)) = f i :=
  ofCoefs_inj h (ofCoefs_coef h _) i hi
theorem coef_ofCoefs (f : ℕ → ℤ) {i : ℕ} (hi : i < degreeOf ρ) : coef ρ (ofCoefs ρ f) i = f i % size ρ := by
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (coef_ofCoefs_mod h f hi)
  rwa [Int.emod_eq_of_lt (coef_nonneg h _ i) (coef_lt h _ i)] at this
theorem chk_ext {x y : Chk ρ} (e : ∀ i < degreeOf ρ, (coef ρ x i : ZMod (size ρ)) = coef ρ y i) : x = y := by
  rw [← ofCoefs_coef h x, ofCoefs_congr h e, ofCoefs_coef h]
/-- To find the coefficients of y, write it as ofCoefs f. -/
theorem coef_of {y : Chk ρ} {f : ℕ → ℤ} (e : ofCoefs ρ f = y) (past : ∀ i, degreeOf ρ ≤ i → (f i : ZMod (size ρ)) = 0) (i : ℕ) :
    (coef ρ y i : ZMod (size ρ)) = f i := by
  by_cases hi : i < degreeOf ρ
  · rw [← e, coef_ofCoefs_mod h f hi]
  · rw [coef_past h y (by omega), past i (by omega), Int.cast_zero]
theorem coef_add (x y : Chk ρ) (i : ℕ) : (coef ρ (x + y) i : ZMod (size ρ)) = coef ρ x i + coef ρ y i := by
  rw [coef_of h (f := fun i => coef ρ x i + coef ρ y i) (by rw [ofCoefs_add, ofCoefs_coef h, ofCoefs_coef h])
    (fun i hi => by simp [coef_past h _ hi]), Int.cast_add]
theorem coef_scale (a : ℤ) (y : Chk ρ) (i : ℕ) : (coef ρ (a * y) i : ZMod (size ρ)) = a * coef ρ y i := by
  rw [coef_of h (f := fun i => a * coef ρ y i) (by rw [ofCoefs_scale, ofCoefs_coef h]) (fun i hi => by simp [coef_past h _ hi]),
    Int.cast_mul]
theorem coef_neg (y : Chk ρ) (i : ℕ) : (coef ρ (-y) i : ZMod (size ρ)) = -coef ρ y i := by simpa using coef_scale h (-1) y i
theorem coef_sub (x y : Chk ρ) (i : ℕ) : (coef ρ (x - y) i : ZMod (size ρ)) = coef ρ x i - coef ρ y i := by
  rw [sub_eq_add_neg, coef_add h, coef_neg h, sub_eq_add_neg]
theorem coef_zero_mod (i : ℕ) : (coef ρ 0 i : ZMod (size ρ)) = 0 := by simpa using coef_scale h 0 (0 : Chk ρ) i
theorem coef_zero (i : ℕ) : coef ρ 0 i = 0 := by
  by_cases hi : i < degreeOf ρ
  · rw [← ofCoefs_zero, coef_ofCoefs h _ hi, Int.zero_emod]
  · exact coef_past h _ (by omega)
theorem coef_sum {ι : Type} (s : Finset ι) (y : ι → Chk ρ) (i : ℕ) :
    (coef ρ (∑ k ∈ s, y k) i : ZMod (size ρ)) = ∑ k ∈ s, (coef ρ (y k) i : ZMod (size ρ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coef_zero_mod h i
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coef_add h, ih]
theorem coef_int (a : ℤ) (i : ℕ) : (coef ρ a i : ZMod (size ρ)) = if i = 0 then (a : ZMod (size ρ)) else 0 := by
  rw [coef_of h (ofCoefs_const a) (fun i hi => by have := degree_pos ρ; rw [if_neg (by omega), Int.cast_zero])]
  split <;> simp

/-! ## Nodes and the image of z -/
theorem knot_unit {i j : ℕ} (hi : i < 16) (hj : j < 16) (ne : i ≠ j) : IsUnit (knot ρ i - knot ρ j) := by
  have k : digits gen i - digits gen j ≠ 0 :=
    sub_ne_zero.2 fun e => ne (digits_gen_inj (hi.trans (by decide +kernel)) (hj.trans (by decide +kernel)) e)
  have l (n : ℕ) (hn : 1 ≤ n) : IsUnit (digits (genL n) i - digits (genL n) j) := by rwa [unit_L hn, map_sub, redL_digits, redL_digits]
  cases ρ
  · exact Rings.isUnit_K k
  · exact l 32 (by norm_num)
  · exact l 64 (by norm_num)
  · have := (Rings.isUnit_sub_q (hi.trans (by norm_num)) (hj.trans (by norm_num)) ne).map (AdjoinRoot.of (X ^ 11 - C 2))
    rwa [map_sub, map_natCast, map_natCast] at this
  · exact absurd rfl h
theorem modulus_rootOf : modulus ρ (rootOf ρ) = 0 := by
  cases ρ
  · exact root_E eight
  · exact (zetaL_spec (n := 32) eight (by norm_num)).1
  · exact (zetaL_spec (n := 64) eight (by norm_num)).1
  · rfl
  · exact absurd rfl h
end
theorem knot_eq (h : ρ ≠ .Q) (m : ℕ) : knot ρ m = digits (ex ρ) m := by cases ρ <;> first | rfl | exact absurd rfl h
theorem knot_Q (m : ℕ) : knot .Q m = m := rfl
theorem knot_zero (ρ : Ring) : knot ρ 0 = 0 := by
  by_cases h : ρ = .Q
  · subst h; exact Nat.cast_zero
  · rw [knot_eq h, digits_zero]
theorem knot_one (ρ : Ring) : knot ρ 1 = 1 := by
  by_cases h : ρ = .Q
  · subst h; exact Nat.cast_one
  · rw [knot_eq h, digits_one]

/-! ## Words as elements -/
section
variable {ty : UScalarTy} {l : List (UScalar ty)}
theorem lane_of_see (r : Reduced ρ l) {i : ℕ} {x : ℤ} (e : see ρ l i = x) : (lane ρ l i : ℤ) = x % size ρ := by
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 ((Int.cast_natCast _).trans e)
  rwa [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r i)] at this
theorem isChk_unique {d : ℕ} {x y : Chk ρ} (a : IsChk ρ d l x) (b : IsChk ρ d l y) : x = y := a.2.symm.trans b.2
theorem isChk_self {d : ℕ} (r : Reduced ρ l) : IsChk ρ d l (along (ex ρ) d (lane ρ l)) := ⟨r, rfl⟩
theorem shows_congr {count : ℕ} {f g : ℕ → ℤ} (s : Shows ρ count l f) (e : ∀ t < count, (f t : ZMod (size ρ)) = g t) : Shows ρ count l g :=
  ⟨s.1, fun t ht => by rw [s.2 t ht]; split <;> simp [*]⟩
theorem shows_of_plane {count : ℕ} {f : ℕ → ℤ} (p : Plane ρ count l f) : Shows ρ count l f :=
  ⟨p.reduced, fun t _ => by
    split
    · exact p.inside t ‹_›
    · rw [see, p.outside t (by omega), Nat.cast_zero]⟩
theorem shows_at {count : ℕ} {f : ℕ → ℤ} (s : Shows ρ count l f) {t : ℕ} (ht : t < count) (hl : count ≤ per ρ * l.length) : see ρ l t = f t := by
  rw [s.2 t (by omega), if_pos ht]
variable (h : ρ ≠ .Huge)
include h
theorem along_see {d : ℕ} {f : ℕ → ℤ} (e : ∀ i < d, see ρ l i = f i) : along (ex ρ) d (lane ρ l) = ∑ i ∈ range d, (f i : Chk ρ) * ex ρ ^ i :=
  sum_congr rfl fun i hi => by rw [chk_cast_nat h (e i (mem_range.1 hi))]
theorem isChk_sum {d : ℕ} {f : ℕ → ℤ} (r : Reduced ρ l) (e : ∀ i < d, see ρ l i = f i) :
    IsChk ρ d l (∑ i ∈ range d, (f i : Chk ρ) * ex ρ ^ i) := ⟨r, along_see h e⟩
theorem isChk_of {f : ℕ → ℤ} (r : Reduced ρ l) (e : ∀ i < degreeOf ρ, see ρ l i = f i) : IsChk ρ (degreeOf ρ) l (ofCoefs ρ f) :=
  isChk_sum h r e
theorem isChk_of_coef {y : Chk ρ} (r : Reduced ρ l) (e : ∀ i < degreeOf ρ, see ρ l i = coef ρ y i) : IsChk ρ (degreeOf ρ) l y := by
  have := isChk_of h r e
  rwa [ofCoefs_coef h] at this
theorem see_of_isChk {y : Chk ρ} (a : IsChk ρ (degreeOf ρ) l y) {i : ℕ} (hi : i < degreeOf ρ) : see ρ l i = coef ρ y i := by
  rw [← a.2, ← ofCoefs_along, coef_ofCoefs_mod h _ hi, Int.cast_natCast, see]
theorem lane_of_isChk {y : Chk ρ} (a : IsChk ρ (degreeOf ρ) l y) {i : ℕ} (hi : i < degreeOf ρ) : (lane ρ l i : ℤ) = coef ρ y i := by
  rw [lane_of_see a.1 (see_of_isChk h a hi), Int.emod_eq_of_lt (coef_nonneg h _ _) (coef_lt h _ _)]
theorem isChk_of_shows {count : ℕ} {f : ℕ → ℤ} (s : Shows ρ count l f) (hl : degreeOf ρ ≤ per ρ * l.length) :
    IsChk ρ (degreeOf ρ) l (ofCoefs ρ fun t => if t < count then f t else 0) :=
  isChk_of h s.1 fun i hi => by rw [s.2 i (by omega)]; split <;> simp
end

/-! ## Values -/
theorem value_congr {a : U64} {x y : ℤ} (v : IsValue ρ a x) (e : (x : ZMod (size ρ)) = y) : IsValue ρ a y := ⟨v.1, v.2.trans e⟩
theorem values_congr {a : Element} {f g : ℕ → ℤ} (v : AreValues ρ a f) (e : ∀ c < coords ρ, (f c : ZMod (size ρ)) = g c) : AreValues ρ a g :=
  fun c hc => value_congr (v c hc) (e c hc)
theorem value_self {a : U64} (v : ρ = .Q → a.val < q) : IsValue ρ a a.val := ⟨v, by simp⟩
theorem value_zero (ρ : Ring) : IsValue ρ 0#u64 0 := ⟨fun _ => by simp, by simp⟩
section
variable (h : ρ ≠ .Huge)
include h
theorem value_of_scalar {a : U64} {x : ℤ} (s : IsScalar ρ a x) : IsValue ρ a x :=
  ⟨fun e => by subst e; exact s.1, by rw [← to_size s.2, scalar_eq h, Int.cast_natCast]⟩
theorem values_of_row {a : Element} {f : ℕ → ℤ} (r : IsRow ρ a.val f) : AreValues ρ a f :=
  fun c hc => value_of_scalar h (row_eight.1 r c (hc.trans_le (coords_le ρ)))
theorem values_of_elem {a : Element} {y : Pt ρ} (e : IsElem ρ a y) : AreValues ρ a (coord ρ y) := values_of_row h e
theorem value_chk {a : U64} {x : ℤ} (v : IsValue ρ a x) : (a.val : Chk ρ) = x := chk_cast_nat h v.2
/-- What get returns. -/
theorem got_lane {ty : UScalarTy} {l : List (UScalar ty)} (r : Reduced ρ l) {a : U64} {i : ℕ} (e : a.val = lane ρ l i % 2 ^ 64) :
    a.val = lane ρ l i := by rw [e, Nat.mod_eq_of_lt ((r i).trans_le (size_le_wide h))]
theorem value_of_lane {ty : UScalarTy} {l : List (UScalar ty)} (r : Reduced ρ l) {a : U64} {i : ℕ} (e : a.val = lane ρ l i % 2 ^ 64)
    {x : ℤ} (s : see ρ l i = x) : IsValue ρ a x :=
  ⟨fun z => by subst z; rw [got_lane h r e]; exact r i, by rw [got_lane h r e]; exact s⟩
end

/-! ## Grids that show the same points -/
theorem same_refl (g : Grid) : Grid.Same ρ g g := ⟨rfl, fun _ _ _ _ => rfl⟩
theorem same_symm {g k : Grid} (s : Grid.Same ρ g k) : Grid.Same ρ k g := ⟨s.1.symm, fun c hc t ht => (s.2 c hc t (s.1 ▸ ht)).symm⟩
theorem same_trans {g k m : Grid} (s : Grid.Same ρ g k) (u : Grid.Same ρ k m) : Grid.Same ρ g m :=
  ⟨s.1.trans u.1, fun c hc t ht => (s.2 c hc t ht).trans (u.2 c hc t (s.1 ▸ ht))⟩
theorem point_zero (g : Grid) (t : ℕ) : g.point ρ 0 t = elem ρ (g.val · t) := by simp [Grid.point]
theorem coord_point (g : Grid) (t : ℕ) {c : ℕ} (hc : c < coords ρ) : (coord ρ (g.point ρ 0 t) c : ZMod (size ρ)) = g.val c t := by
  rw [point_zero, coord_elem_mod _ hc]
theorem same_point {g k : Grid} (s : Grid.Same ρ g k) {t : ℕ} (ht : t < g.count) : (size ρ : Pt ρ) ∣ g.point ρ 0 t - k.point ρ 0 t := by
  rw [point_zero, point_zero]
  exact elem_near fun c hc => s.2 c hc t ht
theorem same_ofPoints {count : ℕ} {x y : ℕ → Pt ρ} (e : ∀ t < count, (size ρ : Pt ρ) ∣ x t - y t) :
    Grid.Same ρ (.ofPoints ρ count x) (.ofPoints ρ count y) := ⟨rfl, fun c _ t ht => near_of_dvd (e t ht) c⟩
theorem same_points (g : Grid) : Grid.Same ρ (.ofPoints ρ g.count (g.point ρ 0)) g := ⟨rfl, fun _ hc t _ => coord_point g t hc⟩
theorem same_times {g k : Grid} (s : Grid.Same ρ g k) {x y : Pt ρ} (e : (size ρ : Pt ρ) ∣ x - y) :
    Grid.Same ρ (g.times ρ x) (k.times ρ y) := by
  rw [Grid.times, Grid.times, ← s.1]
  refine same_ofPoints fun t ht => ?_
  rw [show ∀ a b : Pt ρ, a * x - b * y = (a - b) * x + b * (x - y) from fun a b => by ring]
  exact ((same_point s ht).mul_right _).add (e.mul_left _)
theorem same_mul {g k g' k' : Grid} (s : Grid.Same ρ g k) (u : Grid.Same ρ g' k') (hc : g'.count = g.count) :
    Grid.Same ρ (g.mul ρ g') (k.mul ρ k') := by
  rw [Grid.mul, Grid.mul, ← s.1]
  refine same_ofPoints fun t ht => ?_
  rw [show ∀ a b x y : Pt ρ, a * x - b * y = (a - b) * x + b * (x - y) from fun a b x y => by ring]
  exact ((same_point s ht).mul_right _).add ((same_point u (hc ▸ ht)).mul_left _)
theorem same_part {g k : Grid} (s : Grid.Same ρ g k) {a len : ℕ} (hl : a + len ≤ g.count) : Grid.Same ρ (g.part a len) (k.part a len) :=
  ⟨rfl, fun c hc t ht => s.2 c hc (a + t) (by simp only [Grid.part] at ht; omega)⟩
theorem same_turned {g k : Grid} (s : Grid.Same ρ g k) (c d : ℕ) {t : ℕ} (ht : t < g.count) :
    (turned ρ g c d t : ZMod (size ρ)) = turned ρ k c d t := near_of_dvd (by rw [← mul_sub]; exact (same_point s ht).mul_left _) d
theorem turned_zero (g : Grid) {d : ℕ} (hd : d < coords ρ) (t : ℕ) : (turned ρ g 0 d t : ZMod (size ρ)) = g.val d t := by
  rw [turned, pow_zero, one_mul, coord_point g t hd]
/-- One more turn. -/
theorem turned_succ (h : ρ ≠ .Q) (g : Grid) (c t : ℕ) {d : ℕ} (hd : d < 8) :
    (turned ρ g (c + 1) d t : ZMod (size ρ)) = twice (turned ρ g c · t) d := by
  rw [turned, pow_succ', mul_assoc, ← elem_coord (zed ρ ^ c * _), ← elem_twice h, coord_elem_mod _ (coords_eq h ▸ hd)]
  rfl
/-- A product of points from the turns of one factor. -/
theorem coord_turns (g : Grid) (f : ℕ → ℤ) (t d : ℕ) : (coord ρ (g.point ρ 0 t * elem ρ f) d : ZMod (size ρ)) =
    ∑ c ∈ range (coords ρ), (turned ρ g c d t : ZMod (size ρ)) * f c := by
  rw [coord_mul_elem]
  exact sum_congr rfl fun c _ => by rw [turned, mul_comm (zed ρ ^ c)]

/-! ## The tensor product -/
theorem pairing_congr {a a' b b' : Ten ρ} (e : ∀ c < coords ρ, a c = a' c) (e' : ∀ c < coords ρ, b c = b' c) : pairing ρ a b = pairing ρ a' b' :=
  sum_congr rfl fun c hc => by rw [e c (mem_range.1 hc), e' c (mem_range.1 hc)]
theorem pairing_comm (a b : Ten ρ) : pairing ρ a b = pairing ρ b a := sum_congr rfl fun _ _ => mul_comm _ _
theorem pairing_zero_left (b : Ten ρ) : pairing ρ 0 b = 0 := by simp [pairing]
theorem pairing_zero_right (a : Ten ρ) : pairing ρ a 0 = 0 := by simp [pairing]
theorem pairing_add_left (a a' b : Ten ρ) : pairing ρ (a + a') b = pairing ρ a b + pairing ρ a' b := by
  simp [pairing, add_mul, sum_add_distrib]
theorem pairing_add_right (a b b' : Ten ρ) : pairing ρ a (b + b') = pairing ρ a b + pairing ρ a b' := by
  simp [pairing, mul_add, sum_add_distrib]
theorem pairing_smul_left (x : Chk ρ) (a b : Ten ρ) : pairing ρ (x • a) b = x * pairing ρ a b := by simp [pairing, mul_sum, mul_assoc]
theorem pairing_smul_right (x : Chk ρ) (a b : Ten ρ) : pairing ρ a (x • b) = x * pairing ρ a b := by
  rw [pairing_comm, pairing_smul_left, pairing_comm]
theorem pairing_total (a b : Ten ρ) : ∑ c ∈ range (coords ρ), (a * b) c = pairing ρ a b := rfl
theorem applied_eq (a : Ten ρ) (f : ℕ → ℤ) : applied ρ a f = ∑ c ∈ range (coords ρ), a c * f c := rfl
theorem applied_left {a a' : Ten ρ} (e : ∀ c < coords ρ, a c = a' c) (f : ℕ → ℤ) : applied ρ a f = applied ρ a' f :=
  pairing_congr e fun _ _ => rfl
theorem scaled_congr {a a' : Ten ρ} (e : ∀ c < coords ρ, a c = a' c) (y : Pt ρ) : scaled ρ a y = scaled ρ a' y :=
  funext fun _ => sum_congr rfl fun c hc => by rw [e c (mem_range.1 hc)]
theorem scaled_add (a b : Ten ρ) (y : Pt ρ) : scaled ρ (a + b) y = scaled ρ a y + scaled ρ b y :=
  funext fun _ => by simp [scaled, add_mul, sum_add_distrib]
theorem scaled_smul (x : Chk ρ) (a : Ten ρ) (y : Pt ρ) : scaled ρ (x • a) y = x • scaled ρ a y :=
  funext fun _ => by simp [scaled, mul_sum, mul_assoc]
theorem scaled_zero (y : Pt ρ) : scaled ρ 0 y = 0 := funext fun _ => by simp [scaled]
theorem tensor_short {g : Grid} (hg : g.count ≤ degreeOf ρ) (c : ℕ) : tensor ρ g c = ∑ t ∈ range g.count, (g.val c t : Chk ρ) * ex ρ ^ t :=
  ofCoefs_short hg _
theorem tensor_zero (planes count : ℕ) : tensor ρ (.zero planes count) = 0 := funext fun _ =>
  (ofCoefs_same fun _ _ => ite_self _).trans ofCoefs_zero
section
variable (h : ρ ≠ .Huge)
include h
theorem applied_congr (a : Ten ρ) {f g : ℕ → ℤ} (e : ∀ c < coords ρ, (f c : ZMod (size ρ)) = g c) : applied ρ a f = applied ρ a g :=
  pairing_congr (fun _ _ => rfl) fun c hc => chk_cast h (e c hc)
theorem scaled_near (a : Ten ρ) {x y : Pt ρ} (e : (size ρ : Pt ρ) ∣ x - y) : scaled ρ a x = scaled ρ a y :=
  funext fun d => sum_congr rfl fun c _ => by rw [chk_cast h (near_of_dvd (by rw [← sub_mul]; exact e.mul_right _) d)]
theorem tensor_congr {g k : Grid} (s : Grid.Same ρ g k) {c : ℕ} (hc : c < coords ρ) : tensor ρ g c = tensor ρ k c :=
  ofCoefs_congr h fun t _ => by
    rw [← s.1]
    split
    · exact s.2 c hc t ‹_›
    · rfl
theorem coef_tensor (g : Grid) (c : ℕ) {t : ℕ} (ht : t < degreeOf ρ) :
    (coef ρ (tensor ρ g c) t : ZMod (size ρ)) = if t < g.count then (g.val c t : ZMod (size ρ)) else 0 := by
  rw [tensor, coef_ofCoefs_mod h _ ht]
  split <;> simp
/-- The points times y. -/
theorem scaled_tensor (g : Grid) (y : Pt ρ) : scaled ρ (tensor ρ g) y = tensor ρ (g.times ρ y) := by
  funext d
  simp only [scaled, tensor, mul_comm (ofCoefs ρ _), ← ofCoefs_scale, ← ofCoefs_sum]
  refine ofCoefs_congr h fun t _ => ?_
  show _ = ((if t < g.count then coord ρ (g.point ρ 0 t * y) d else 0 : ℤ) : ZMod (size ρ))
  split
  · rw [mul_comm, point_zero, coord_mul_elem]
    push_cast; rfl
  · simp
end

end Refine.LargeEngine.Proof
