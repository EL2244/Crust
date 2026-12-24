import Quantum.Proof.Joint
import Quantum.Proof.BaseForm
import Common.Prog
/-! # Small facts on the mean squared norm of joint states -/
noncomputable section
namespace Quantum.Joint
open Classical Common Finset Matrix
variable {C Y Q ι : Type} {R : Q → Type} {S : Regs}

/-! ## The steps are linear in the state -/
theorem cut_add (c : C) (y : Y) (Ψ Φ : State C Y S) : cut c y (Ψ + Φ) = cut c y Ψ + cut c y Φ := by
  funext h; simp only [cut, Pi.add_apply]; split <;> simp
theorem cut_sub (c : C) (y : Y) (Ψ Φ : State C Y S) : cut c y (Ψ - Φ) = cut c y Ψ - cut c y Φ := by
  funext h; simp only [cut, Pi.sub_apply]; split <;> simp
theorem cut_zero (c : C) (y : Y) : cut c y (0 : State C Y S) = 0 := by
  funext h; simp [cut]
theorem cut_sum (c : C) (y : Y) (s : Finset ι) (Ψ : ι → State C Y S) : cut c y (∑ i ∈ s, Ψ i) = ∑ i ∈ s, cut c y (Ψ i) := by
  funext h; simp only [cut, Finset.sum_apply]; split <;> simp
theorem cut_smul (c : C) (y : Y) (a : ℂ) (Ψ : State C Y S) : cut c y (a • Ψ) = a • cut c y Ψ := by
  funext h; simp only [cut, Pi.smul_apply]; split <;> simp
section Lay
variable (rd : (C → Y) → (x : Q) → Option (R x)) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
theorem lay_add (Ψ Φ : State C Y S) : lay rd l f (Ψ + Φ) = lay rd l f Ψ + lay rd l f Φ := rfl
theorem lay_sub (Ψ Φ : State C Y S) : lay rd l f (Ψ - Φ) = lay rd l f Ψ - lay rd l f Φ := rfl
theorem lay_zero : lay rd l f (0 : State C Y S) = 0 := rfl
theorem lay_smul (a : ℂ) (Ψ : State C Y S) : lay rd l f (a • Ψ) = a • lay rd l f Ψ := rfl
theorem lay_sum (s : Finset ι) (Ψ : ι → State C Y S) : lay rd l f (∑ i ∈ s, Ψ i) = ∑ i ∈ s, lay rd l f (Ψ i) := by
  funext h z; simp [lay, shift, Finset.sum_apply]
end Lay
/-- An operation on the registers, at each table. -/
def app (A : Matrix S.Basis S.Basis ℂ) (Ψ : State C Y S) : State C Y S := fun h => A.mulVec (Ψ h)
theorem app_add (A : Matrix S.Basis S.Basis ℂ) (Ψ Φ : State C Y S) : app A (Ψ + Φ) = app A Ψ + app A Φ := by
  funext h; simp [app, Matrix.mulVec_add]
theorem app_sub (A : Matrix S.Basis S.Basis ℂ) (Ψ Φ : State C Y S) : app A (Ψ - Φ) = app A Ψ - app A Φ := by
  funext h; simp [app, Matrix.mulVec_sub]
theorem app_smul (A : Matrix S.Basis S.Basis ℂ) (a : ℂ) (Ψ : State C Y S) : app A (a • Ψ) = a • app A Ψ := by
  funext h; simp [app, Matrix.mulVec_smul]
theorem app_sum (A : Matrix S.Basis S.Basis ℂ) (s : Finset ι) (Ψ : ι → State C Y S) :
    app A (∑ i ∈ s, Ψ i) = ∑ i ∈ s, app A (Ψ i) := by
  funext h; simp [app, Finset.sum_apply, Matrix.mulVec_sum]
/-- The state read at tables whose cells in L come from u. -/
def pull (L : Finset C) (u : C → Y) (Ψ : State C Y S) : State C Y S := fun h => Ψ (reset L u h)
theorem pull_add (L : Finset C) (u : C → Y) (Ψ Φ : State C Y S) : pull L u (Ψ + Φ) = pull L u Ψ + pull L u Φ := rfl
theorem pull_sub (L : Finset C) (u : C → Y) (Ψ Φ : State C Y S) : pull L u (Ψ - Φ) = pull L u Ψ - pull L u Φ := rfl
theorem pull_smul (L : Finset C) (u : C → Y) (a : ℂ) (Ψ : State C Y S) : pull L u (a • Ψ) = a • pull L u Ψ := rfl
theorem pull_sum (L : Finset C) (u : C → Y) (s : Finset ι) (Ψ : ι → State C Y S) :
    pull L u (∑ i ∈ s, Ψ i) = ∑ i ∈ s, pull L u (Ψ i) := by
  funext h z; simp [pull, Finset.sum_apply]
theorem reset_reset (L : Finset C) (u u' h : C → Y) : reset L u (reset L u' h) = reset L u h := by
  funext c; simp only [reset]; split <;> rfl
theorem reset_union (A B : Finset C) (u u' h : C → Y) : reset B u (reset A u' h) = reset (A ∪ B) (reset B u u') h := by
  funext c; by_cases a : c ∈ A <;> by_cases b : c ∈ B <;> simp [reset, a, b]

variable [Fintype C] [Fintype Y]
theorem avg_add (L : Finset C) (Ψ Φ : State C Y S) : avg L (Ψ + Φ) = avg L Ψ + avg L Φ := by
  funext h z; simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_sub (L : Finset C) (Ψ Φ : State C Y S) : avg L (Ψ - Φ) = avg L Ψ - avg L Φ := by
  funext h z; simp [avg, Finset.sum_sub_distrib, sub_div]
theorem avg_zero (L : Finset C) : avg L (0 : State C Y S) = 0 := by
  funext h z; simp [avg]
theorem avg_smul (L : Finset C) (a : ℂ) (Ψ : State C Y S) : avg L (a • Ψ) = a • avg L Ψ := by
  funext h z; simp only [avg, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
theorem avg_sum (L : Finset C) (s : Finset ι) (Ψ : ι → State C Y S) : avg L (∑ i ∈ s, Ψ i) = ∑ i ∈ s, avg L (Ψ i) := by
  funext h z; simp only [avg, Finset.sum_apply, ← Finset.sum_div]; rw [Finset.sum_comm]
/-- The mean over L is the mean of the states read at new values on L. -/
theorem avg_eq_sum (L : Finset C) (Ψ : State C Y S) :
    avg L Ψ = ((Fintype.card (C → Y) : ℂ)⁻¹) • ∑ u, pull L u Ψ := by
  funext h z; simp [avg, pull, Finset.sum_apply, div_eq_inv_mul]
theorem avg_reset (L : Finset C) (Ψ : State C Y S) (u h : C → Y) : avg L Ψ (reset L u h) = avg L Ψ h := by
  funext z; simp only [avg, reset_reset]

/-! ## Norms -/
theorem nrm_nonneg (Ψ : State C Y S) : 0 ≤ nrm Ψ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg _) (Nat.cast_nonneg _)
theorem nrm_zero : nrm (0 : State C Y S) = 0 := by simp [nrm, mass]
theorem rough_nonneg (L : Finset C) (Ψ : State C Y S) : 0 ≤ rough L Ψ := nrm_nonneg _
theorem nrm_smul (a : ℂ) (Ψ : State C Y S) : nrm (a • Ψ) = ‖a‖ ^ 2 * nrm Ψ := by
  simp only [nrm, Pi.smul_apply, mass_smul, ← Finset.mul_sum, mul_div_assoc]
theorem nrm_sub_comm (Ψ Φ : State C Y S) : nrm (Ψ - Φ) = nrm (Φ - Ψ) := by
  simp only [nrm, Pi.sub_apply]; congr 1; exact Finset.sum_congr rfl fun h _ => mass_sub_comm _ _
theorem sum_nrm_op [Fintype ι] {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (Ψ : State C Y S) :
    ∑ i, nrm (fun g => (op i).mulVec (Ψ g) : State C Y S) = nrm Ψ := by
  simp only [nrm, ← Finset.sum_div]; rw [Finset.sum_comm]
  exact congrArg (· / _) (Finset.sum_congr rfl fun g _ => sum_mass_op h _)
theorem nrm_lay (rd : (C → Y) → (x : Q) → Option (R x)) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (Ψ : State C Y S) :
    nrm (lay rd l f Ψ) = nrm Ψ := by
  simp only [nrm, lay]; congr 1
  exact Finset.sum_congr rfl fun h _ => Equiv.sum_comp (shiftPerm l fun x => value (rd h) (f x)) fun z => ‖Ψ h z‖ ^ 2
theorem sum_nrm_cut (c : C) (Ψ : State C Y S) : ∑ y, nrm (cut c y Ψ) = nrm Ψ := by
  simp only [nrm, ← Finset.sum_div]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h c)]
  · simp [cut]
  · intro y _ hy; simp [cut, hy.symm, mass]
  · simp
/-- A linear inequality on masses at each table passes to nrm. -/
theorem nrm_le_of_mass {Ψ Φ Χ : State C Y S} {a b : ℝ} (H : ∀ h, mass (Ψ h) ≤ a * mass (Φ h) + b * mass (Χ h)) :
    nrm Ψ ≤ a * nrm Φ + b * nrm Χ := by
  simp only [nrm, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => H h) (Nat.cast_nonneg _)
theorem nrm_add_le (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) : nrm (Ψ + Φ) ≤ (1 + t) * nrm Ψ + (1 + 1 / t) * nrm Φ :=
  nrm_le_of_mass fun _ => mass_add_le _ _ ht
theorem nrm_add_le_two (Ψ Φ : State C Y S) : nrm (Ψ + Φ) ≤ 2 * nrm Ψ + 2 * nrm Φ := by
  have := nrm_add_le Ψ Φ one_pos; norm_num at this; linarith
theorem nrm_parallelogram (Ψ Φ : State C Y S) : nrm (Ψ + Φ) + nrm (Ψ - Φ) = 2 * nrm Ψ + 2 * nrm Φ := by
  simp only [nrm, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun h _ => mass_parallelogram _ _
theorem mass_sub_le (ψ φ : S.Basis → ℂ) {t : ℝ} (ht : 0 < t) :
    mass ψ - mass φ ≤ (t * mass (ψ + φ) + mass (ψ - φ) / t) / 2 := by
  have h1 := mass_add (ψ + φ) (ψ - φ)
  have h2 := mass_add (ψ + φ) (-(ψ - φ))
  have e1 : ψ + φ + (ψ - φ) = (2 : ℂ) • ψ := by funext z; simp; ring
  have e2 : ψ + φ + -(ψ - φ) = (2 : ℂ) • φ := by funext z; simp; ring
  rw [e1, mass_smul] at h1
  rw [e2, mass_smul, dotProduct_neg, Complex.neg_re, mass_neg] at h2
  have n2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  rw [n2] at h1 h2
  have h3 := (Complex.re_le_norm _).trans (norm_dot_le (ψ + φ) (ψ - φ))
  have a := Real.sq_sqrt (mass_nonneg (ψ + φ))
  have b := Real.sq_sqrt (mass_nonneg (ψ - φ))
  generalize √(mass (ψ + φ)) = x at *
  generalize √(mass (ψ - φ)) = y at *
  rw [← a, ← b]
  have : x * y ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by
    have e : (t * x ^ 2 + y ^ 2 / t) / 2 - x * y = (t * x - y) ^ 2 / (2 * t) := by field_simp; ring
    have : 0 ≤ (t * x - y) ^ 2 / (2 * t) := by positivity
    linarith
  linarith
theorem nrm_sub_le (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) :
    nrm Ψ - nrm Φ ≤ (t * nrm (Ψ + Φ) + nrm (Ψ - Φ) / t) / 2 := by
  have e : nrm Ψ - nrm Φ = (∑ h, (mass (Ψ h) - mass (Φ h))) / Fintype.card (C → Y) := by
    simp only [nrm, Finset.sum_sub_distrib, sub_div]
  have e' : (t * nrm (Ψ + Φ) + nrm (Ψ - Φ) / t) / 2 =
      (∑ h, (t * mass (Ψ h + Φ h) + mass (Ψ h - Φ h) / t) / 2) / Fintype.card (C → Y) := by
    simp only [nrm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Pi.sub_apply]; ring
  rw [e, e']
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => mass_sub_le _ _ ht) (Nat.cast_nonneg _)
variable [Nonempty Y]
theorem card_pos : (0 : ℝ) < Fintype.card (C → Y) := Nat.cast_pos.2 Fintype.card_pos
theorem card_ne : (Fintype.card (C → Y) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
theorem nrm_const (ψ : S.Basis → ℂ) : nrm (fun _ : C → Y => ψ : State C Y S) = mass ψ := by
  simp only [nrm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_pos.ne'
/-- The states read at new values on L sum to the mean, times the number of tables. -/
theorem sum_pull_sub (L : Finset C) (Ψ : State C Y S) : ∑ u, (pull L u Ψ - avg L Ψ) = 0 := by
  rw [Finset.sum_sub_distrib, avg_eq_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ card_ne, one_smul, sub_self]
end Quantum.Joint
