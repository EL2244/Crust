import SeedEngine.Statement.Check
import Common.Tools.Given

/-! # Tools for the check: roots and interpolation at points with unit differences, and images of uniform values -/
noncomputable section
namespace SeedEngine.Proof.Check
open Finset Function Classical Common Polynomial
open scoped ENNReal

section Roots
variable {R ι : Type} [CommRing R]

/-- The points `v i` for `i` in `s` have unit differences. -/
def Apart (s : Finset ι) (v : ι → R) : Prop := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (v i - v j)

/-- A polynomial with more roots than its degree is zero, if the roots have unit differences. -/
theorem eq_zero_of_roots {s : Finset ι} {v : ι → R} (hv : Apart s v) {g : R[X]} (hd : g.natDegree < #s)
    (h0 : ∀ i ∈ s, g.eval (v i) = 0) : g = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp at hd
  | insert a s ha ih =>
    nontriviality R
    have ra := h0 a (mem_insert_self _ _)
    by_cases hg : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hg] at ra ⊢
      rw [eval_C] at ra; rw [ra, C_0]
    have hr : (X - C (v a)) * (g /ₘ (X - C (v a))) = g := mul_divByMonic_eq_iff_isRoot.2 ra
    have q0 : g /ₘ (X - C (v a)) = 0 := by
      refine ih (fun i hi j hj => hv i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_ fun i hi => ?_
      · rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
        rw [card_insert_of_notMem ha] at hd; omega
      · have h := h0 i (mem_insert_of_mem hi)
        rw [← hr, eval_mul, eval_sub, eval_X, eval_C] at h
        exact (hv i (mem_insert_of_mem hi) a (mem_insert_self _ _) fun e => ha (e ▸ hi)).mul_right_eq_zero.1 h
    rw [← hr, q0, mul_zero]

variable [DecidableEq ι]

/-- The Lagrange weight of the point `i` at `z`. -/
def wt (s : Finset ι) (v : ι → R) (i : ι) (z : R) : R := ∏ j ∈ s.erase i, (z - v j) * Ring.inverse (v i - v j)

/-- The weight as a polynomial. -/
def basis (s : Finset ι) (v : ι → R) (i : ι) : R[X] := ∏ j ∈ s.erase i, (X - C (v j)) * C (Ring.inverse (v i - v j))

theorem eval_basis (s : Finset ι) (v : ι → R) (i : ι) (z : R) : (basis s v i).eval z = wt s v i z := by
  simp [basis, wt, eval_prod]

theorem natDegree_basis (s : Finset ι) (v : ι → R) {i : ι} (hi : i ∈ s) : (basis s v i).natDegree ≤ #s - 1 := by
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_)
  · exact (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)
  · simp [card_erase_of_mem hi]

theorem wt_self {s : Finset ι} {v : ι → R} (hv : Apart s v) {i : ι} (hi : i ∈ s) : wt s v i (v i) = 1 :=
  prod_eq_one fun j hj => Ring.mul_inverse_cancel _ (hv i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)

theorem wt_other {s : Finset ι} (v : ι → R) {i k : ι} (hk : k ∈ s) (h : k ≠ i) : wt s v i (v k) = 0 :=
  prod_eq_zero (mem_erase.2 ⟨h, hk⟩) (by simp)

/-- At a point of the set, the weighted sum of any values is the value of this point. -/
theorem sum_wt_at {s : Finset ι} {v : ι → R} (hv : Apart s v) {k : ι} (hk : k ∈ s) (y : ι → R) :
    ∑ i ∈ s, wt s v i (v k) * y i = y k := by
  rw [sum_eq_single k (fun i _ h => by rw [wt_other v hk h.symm, zero_mul]) (fun h => absurd hk h), wt_self hv hk, one_mul]

/-- A weight is a unit at a point that differs from all points by units. -/
theorem isUnit_wt {s : Finset ι} {v : ι → R} (hv : Apart s v) {i : ι} (hi : i ∈ s) {z : R}
    (hz : ∀ j ∈ s, IsUnit (z - v j)) : IsUnit (wt s v i z) :=
  IsUnit.prod_iff.2 fun j hj => (hz j (mem_of_mem_erase hj)).mul
    (hv i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).ringInverse

/-- The polynomial of degree under `#s` through given values. -/
def through (s : Finset ι) (v y : ι → R) : R[X] := ∑ i ∈ s, basis s v i * C (y i)

theorem eval_through (s : Finset ι) (v y : ι → R) (z : R) : (through s v y).eval z = ∑ i ∈ s, wt s v i z * y i := by
  simp [through, eval_finsetSum, eval_basis]

theorem natDegree_through (s : Finset ι) (v y : ι → R) : (through s v y).natDegree ≤ #s - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi => (natDegree_mul_C_le _ _).trans (natDegree_basis s v hi)

/-- Lagrange interpolation over a commutative ring. -/
theorem interpolate {s : Finset ι} {v : ι → R} (hv : Apart s v) {g : R[X]} (hd : g.natDegree < #s) (z : R) :
    ∑ i ∈ s, wt s v i z * g.eval (v i) = g.eval z := by
  have h : through s v (fun i => g.eval (v i)) - g = 0 := by
    refine eq_zero_of_roots hv ((natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_through ..).trans_lt ?_) hd)) fun i hi => ?_
    · omega
    · rw [eval_sub, eval_through, sum_wt_at hv hi, sub_self]
  rw [← eval_through, sub_eq_zero.1 h]
end Roots

section Uniform
variable {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

/-- An additive map onto a finite group keeps the uniform distribution. -/
theorem unif_map_onto (φ : A →+ B) (h : Surjective φ) : (unif A).map φ = unif B := by
  refine ext_mean fun g => ?_
  have shift (b : B) : mean (unif A) (fun a => g (φ a)) = mean (unif A) fun a => g (φ a + b) := by
    obtain ⟨a₀, rfl⟩ := h b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]
    simp
  calc mean ((unif A).map φ) g = mean (unif B) fun b => mean (unif A) fun a => g (φ a + b) := by
        rw [mean_map]; simp only [← shift, mean_const]
    _ = mean (unif A) fun a => mean (unif B) fun b => g (φ a + b) := mean_comm ..
    _ = mean (unif B) g := by
        have e (a : A) : mean (unif B) (fun b => g (φ a + b)) = mean (unif B) g := mean_unif_equiv (Equiv.addLeft (φ a)) g
        simp only [e, mean_const]

omit [Fintype B] in
/-- The mass of each value of an additive map on a uniform argument. -/
theorem unif_map_apply (φ : A →+ B) (y : B) :
    (unif A).map φ y = if y ∈ φ.range then (Nat.card φ.range : ℝ≥0∞)⁻¹ else 0 := by
  have e : (unif A).map φ = (unif φ.range).map Subtype.val := by
    rw [← unif_map_onto φ.rangeRestrict φ.rangeRestrict_surjective, PMF.map_comp]; rfl
  rw [e, ← mean_ind_eq, mean_map]
  split_ifs with h
  · have : (fun a : φ.range => ind (a.1 = y)) = fun a => ind (a = ⟨y, h⟩) := 
      funext fun a => ind_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    rw [this, mean_ind_eq, unif_apply, Nat.card_eq_fintype_card]
  · exact (mean_ind_eq_zero _ _).2 fun a _ e => h (e ▸ a.2)

/-- An additive map sends a uniform argument to a uniform element of its range. -/
theorem unif_map_range (φ : A →+ B) : (unif A).map φ = given (unif B) (· ∈ φ.range) := by
  have hm : (unif B).toOuterMeasure {x | x ∈ φ.range} = Nat.card φ.range / Fintype.card B := by
    rw [unif, PMF.toOuterMeasure_uniformOfFintype_apply, ← Nat.card_eq_fintype_card]; rfl
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := by simp
  ext y
  rw [unif_map_apply, given_apply (by rw [hm]; simp), hm, unif_apply]
  split_ifs
  · rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl hB), div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hB (by simp), one_mul]
  · simp

/-- An additive map takes each value with chance at most one over the size of its range. -/
theorem mean_hom_le (φ : A →+ B) (y : B) : mean (unif A) (fun a => ind (φ a = y)) ≤ 1 / Nat.card φ.range := by
  rw [← mean_map (unif A) φ fun b => ind (b = y), mean_ind_eq, unif_map_apply, one_div]
  split_ifs <;> simp
end Uniform
end SeedEngine.Proof.Check
