import Ml87.Glaze.Groups.Renewal.Proof.Field
import Mathlib.LinearAlgebra.Lagrange
/-! # Interpolation, and the dual of the code of low degree -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Finset Polynomial
variable {N N' n d T : ℕ} {D A : Finset (Fin N)}

theorem pt_ne (h : N < 1048573) (i : Fin N) : pt i ≠ 0 := fun e => by
  have := (ZMod.natCast_eq_zero_iff (i.val + 1) 1048573).1 (by push_cast; exact e)
  have := Nat.le_of_dvd (Nat.succ_pos _) this; have := i.2; omega
theorem pt_inj (h : N < 1048573) : Function.Injective (pt (N := N)) := fun i j e => by
  have := (ZMod.natCast_eq_natCast_iff' i.val j.val 1048573).1 (add_right_cancel e)
  have := i.2; have := j.2
  exact Fin.ext (by omega)

theorem at_zero {K : Type} [Field K] {x : Fin N → K} (inj : Function.Injective x) {f : K[X]} (hf : f.degree < #D) :
    ∑ i ∈ D, (∏ u ∈ D.erase i, x u * (x u - x i)⁻¹) * f.eval (x i) = f.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate inj.injOn hf, Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_sub, eval_X]
  refine sum_congr rfl fun i _ => (mul_comm ..).trans (congrArg _ (prod_congr rfl fun j _ => ?_))
  rw [zero_sub, ← neg_sub (x j), inv_neg, neg_mul_neg, mul_comm]
theorem lam_zero (h : N < 1048573) {f : Fp[X]} (hf : f.degree < T) (hT : T ≤ #D) : ∑ i ∈ D, lam D i * f.eval (pt i) = f.eval 0 :=
  at_zero (pt_inj h) (hf.trans_le (by exact_mod_cast hT))
theorem lam_zero_ext (h : N < 1048573) {f : Ext[X]} (hf : f.degree < T) (hT : T ≤ #D) :
    ∑ i ∈ D, lam D i • f.eval (algebraMap Fp Ext (pt i)) = f.eval 0 := by
  rw [← at_zero (D := D) ((algebraMap Fp Ext).injective.comp (pt_inj h)) (hf.trans_le (by exact_mod_cast hT))]
  simp [lam, Algebra.smul_def, map_prod]

/-- The denominator of `η_i`. -/
def gap (D : Finset (Fin N)) (i : Fin N) : Fp := ∏ u ∈ D.erase i, (pt i - pt u)
theorem gap_ne (h : N < 1048573) (i : Fin N) : gap D i ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hu => sub_ne_zero.2 fun e => (mem_erase.1 hu).1 (pt_inj h e).symm
theorem moment (h : N < 1048573) {f : Fp[X]} {k : ℕ} (hf : f.degree + k < #D) :
    ∑ i ∈ D, (gap D i)⁻¹ * pt i ^ k * f.eval (pt i) = (f * X ^ k).coeff (#D - 1) := by
  rw [Lagrange.coeff_eq_sum (pt_inj h).injOn (by rwa [degree_mul, degree_X_pow])]
  exact sum_congr rfl fun i _ => by rw [eval_mul, eval_pow, eval_X, gap]; ring
theorem moment_zero (h : N < 1048573) {f : Fp[X]} (hf : f.degree < T) {k : ℕ} (hk : k + T < #D) :
    ∑ i ∈ D, (gap D i)⁻¹ * pt i ^ k * f.eval (pt i) = 0 := by
  by_cases z : f = 0
  · simp [z]
  rw [degree_eq_natDegree z, Nat.cast_lt] at hf
  rw [moment h (by rw [degree_eq_natDegree z]; exact_mod_cast (by omega : f.natDegree + k < #D)), coeff_mul_X_pow', if_pos (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega)]
/-- If the first `b` moments vanish, the degree is under `|D| - b`. -/
theorem low_of_moments (h : N < 1048573) {f : Fp[X]} (hf : f.degree < #D) {a b : ℕ} (ab : a + b = #D)
    (z : ∀ k < b, ∑ i ∈ D, (gap D i)⁻¹ * pt i ^ k * f.eval (pt i) = 0) : f.degree < a := by
  by_cases f0 : f = 0
  · simp [f0]
  rw [degree_eq_natDegree f0, Nat.cast_lt] at hf ⊢
  by_contra c
  have := z (#D - 1 - f.natDegree) (by omega)
  rw [moment h (by rw [degree_eq_natDegree f0]; exact_mod_cast (by omega : f.natDegree + (#D - 1 - f.natDegree) < #D)), coeff_mul_X_pow', if_pos (by omega),
    show #D - 1 - (#D - 1 - f.natDegree) = f.natDegree by omega] at this
  exact f0 (leadingCoeff_eq_zero.1 this)

theorem sum_eta {M : Type} [AddCommGroup M] [Module Fp M] (θ : Fin d → M) (w : Fin N → Fp) :
    ∑ i ∈ D, w i • dualWeight D θ i = ∑ k, (∑ i ∈ D, (gap D i)⁻¹ * pt i ^ k.val * w i) • θ k := by
  simp only [dualWeight, smul_sum, smul_smul, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [gap]; congr 1; ring
theorem eta_kills {M : Type} [AddCommGroup M] [Module Fp M] (h : N < 1048573) (θ : Fin (#D - T) → M) {f : Fp[X]} (hf : f.degree < T) :
    ∑ i ∈ D, f.eval (pt i) • dualWeight D θ i = 0 := by
  rw [sum_eta]
  exact sum_eq_zero fun k _ => by rw [moment_zero h hf (by have := k.2; omega), zero_smul]
theorem eta_eq (θ : Fin d → Fp) (i : Fin N) : dualWeight D θ i = (gap D i)⁻¹ * (∑ k, monomial k.val (θ k)).eval (pt i) := by
  simp only [dualWeight, gap, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

theorem dual : Dual := fun N T D h hT => by
  refine ⟨fun θ f hf => ?_, fun w hw => ?_, fun A sub hA f hf => ?_⟩
  · simpa only [smul_eq_mul, mul_comm] using eta_kills h θ hf
  · set P := Lagrange.interpolate D pt fun i => gap D i * w i
    have val : ∀ i ∈ D, P.eval (pt i) = gap D i * w i := fun i hi => Lagrange.eval_interpolate_at_node _ (pt_inj h).injOn hi
    have low : P.degree < (#D - T : ℕ) := low_of_moments h (Lagrange.degree_interpolate_lt _ (pt_inj h).injOn) (Nat.sub_add_cancel hT) fun k hk => by
      rw [← hw (X ^ k) (by rw [degree_X_pow]; exact_mod_cast hk)]
      exact sum_congr rfl fun i hi => by have := gap_ne (D := D) h i; rw [val i hi, eval_pow, eval_X]; field_simp
    have whole : ∑ k : Fin (#D - T), monomial k.val (P.coeff k) = P := by
      rw [Fin.sum_univ_eq_sum_range (fun k => monomial k (P.coeff k))]
      by_cases z : P = 0
      · simp [z]
      · exact (P.as_sum_range' _ (by rwa [degree_eq_natDegree z, Nat.cast_lt] at low)).symm
    refine ⟨fun k => P.coeff k, fun i hi => by rw [eta_eq, whole, val i hi, inv_mul_cancel_left₀ (gap_ne h i)], fun θ hθ => funext fun k => ?_⟩
    have deg : (∑ k : Fin (#D - T), monomial k.val (θ k)).degree < #D := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => (degree_monomial_le _ _).trans_lt ?_)
      exact_mod_cast (by have := k.2; omega : k.val < #D)
    rw [← eq_of_degrees_lt_of_eval_index_eq (g := P) D (pt_inj h).injOn deg (Lagrange.degree_interpolate_lt _ (pt_inj h).injOn) fun i hi => by
      rw [val i hi, ← hθ i hi, eta_eq, mul_inv_cancel_left₀ (gap_ne h i)]]
    simp [coeff_monomial, Fin.val_inj]
  · simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 sub, lam_zero h hf hT, lam_zero h hf hA, sub_self]

/-- Shares are true if each `T` of them give the key. -/
theorem onKey_of (h : N < 1048573) (hT : 1 ≤ T) {B : Finset (Fin N)} (hB : T ≤ #B) {s : Fin n → Fp} {y : Fin N → Fin n → Fp}
    (all : ∀ B' ⊆ B, #B' = T → ∀ c, ∑ j ∈ B', lam B' j * y j c = s c) : OnKey T s B y := fun c => by
  have fit : ∀ B' ⊆ B, #B' = T → ∃ f : Fp[X], f.degree < T ∧ f.eval 0 = s c ∧ ∀ j ∈ B', f.eval (pt j) = y j c := fun B' sub e => by
    have deg : (Lagrange.interpolate B' pt (y · c)).degree < T := e ▸ Lagrange.degree_interpolate_lt _ (pt_inj h).injOn
    have val : ∀ j ∈ B', (Lagrange.interpolate B' pt (y · c)).eval (pt j) = y j c := fun j hj => Lagrange.eval_interpolate_at_node _ (pt_inj h).injOn hj
    exact ⟨_, deg, by rw [← lam_zero h deg e.ge, ← all B' sub e c]; exact sum_congr rfl fun j hj => by rw [val j hj], val⟩
  obtain ⟨B₀, sub, e⟩ := exists_subset_card_eq hB
  obtain ⟨f, deg, zero, val⟩ := fit B₀ sub e
  refine ⟨f, deg, zero, fun j hj => ?_⟩
  by_cases m : j ∈ B₀
  · exact val j m
  obtain ⟨a, ha⟩ := card_pos.1 (e ▸ hT : 0 < #B₀)
  obtain ⟨g, deg', zero', val'⟩ := fit (insert j (B₀.erase a)) (insert_subset hj ((erase_subset ..).trans sub))
    (by rw [card_insert_of_notMem fun c => m (mem_of_mem_erase c), card_erase_add_one ha, e])
  have card : #(insert 0 ((B₀.erase a).image pt)) = T := by
    rw [card_insert_of_notMem (by simpa using fun x _ _ => pt_ne h x), card_image_of_injective _ (pt_inj h), card_erase_add_one ha, e]
  rw [eq_of_degrees_lt_of_eval_finset_eq (f := f) (g := g) _ (card ▸ deg) (card ▸ deg') fun x hx => ?_, val' j (mem_insert_self ..)]
  rcases mem_insert.1 hx with rfl | hx
  · rw [zero, zero']
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [val i (mem_of_mem_erase hi), val' i (mem_insert_of_mem hi)]

end Glaze.Game.Joined.Renewal
