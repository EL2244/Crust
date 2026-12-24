import Graupel.Proof.HeadDefs
import Graupel.Proof.HeadFourBase
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Four
open Finset Real

section
variable {α β ι 𝕜 : Type} [Fintype α] [Fintype β] [Field 𝕜]
theorem mean_congr {f g : α → 𝕜} (h : ∀ a, f a = g a) : uniformMean f = uniformMean g := congrArg uniformMean (funext h)
theorem mean_equiv (e : α ≃ β) (f : β → 𝕜) : uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean; rw [Equiv.sum_comp e f, Fintype.card_congr e]
theorem mean_prod (f : α × β → 𝕜) : uniformMean f = uniformMean fun a => uniformMean fun b => f (a, b) := by
  unfold uniformMean; rw [Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div, Nat.cast_mul, mul_comm]
theorem mean_mul (c : 𝕜) (f : α → 𝕜) : uniformMean (fun a => c * f a) = c * uniformMean f := by
  unfold uniformMean; rw [← mul_sum, mul_div_assoc]
theorem mean_mul' (f : α → 𝕜) (c : 𝕜) : uniformMean (fun a => f a * c) = uniformMean f * c := by
  unfold uniformMean; rw [← sum_mul, mul_div_right_comm]
theorem mean_sub (f g : α → 𝕜) : uniformMean (fun a => f a - g a) = uniformMean f - uniformMean g := by
  unfold uniformMean; rw [sum_sub_distrib, sub_div]
theorem mean_sum (s : Finset ι) (f : ι → α → 𝕜) : uniformMean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, uniformMean (f i) := by
  unfold uniformMean; rw [sum_comm, sum_div]
theorem mean_one [Nonempty α] [CharZero 𝕜] : uniformMean (fun _ : α => (1 : 𝕜)) = 1 := by
  unfold uniformMean; rw [sum_const, card_univ, nsmul_one, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem mean_pi [Fintype ι] [DecidableEq ι] (f : ι → α → 𝕜) :
    uniformMean (fun φ : ι → α => ∏ i, f i (φ i)) = ∏ i, uniformMean (f i) := by
  unfold uniformMean
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, prod_const, card_univ, Nat.cast_pow]
theorem mean_ofReal (f : α → ℝ) : ((uniformMean f : ℝ) : ℂ) = uniformMean fun a => (f a : ℂ) := by
  unfold uniformMean; push_cast; rfl
theorem mean_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f :=
  div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)
end

theorem table_neg (rows : List (ℕ × ℕ)) (φ : ZP) : stepMap rows (-φ) = -stepMap rows φ := by
  have h : (-φ).valMinAbs = -φ.valMinAbs := ZMod.valMinAbs_neg_of_ne_half (by show 2 * φ.val ≠ 769; omega)
  rw [stepMap, stepMap, h, Int.natAbs_neg, Int.sign_neg]
  split_ifs <;> simp
theorem unit_neg (φ : ZP × ZP) : unitValue (-φ) = -unitValue φ := by
  show stepMap _ (-φ.1) + stepMap _ (-φ.2) = -(stepMap _ φ.1 + stepMap _ φ.2)
  rw [table_neg, table_neg, neg_add]

theorem mean_cis_unit (x : ℝ) : uniformMean (fun φ => cis (x * unitValue φ)) = unitTransform x := by
  have odd : uniformMean (fun φ => sin (x * unitValue φ)) = 0 := by
    have h := mean_equiv (Equiv.neg (ZP × ZP)) fun φ => sin (x * unitValue φ)
    have e : uniformMean (fun φ => sin (x * unitValue (Equiv.neg (ZP × ZP) φ))) = -1 * uniformMean fun φ => sin (x * unitValue φ) := by
      rw [← mean_mul]
      exact mean_congr fun φ => by rw [Equiv.neg_apply, unit_neg, Int.cast_neg, mul_neg, sin_neg, neg_one_mul]
    linarith
  have e (φ : ZP × ZP) : cis (x * unitValue φ) = (cos (x * unitValue φ) : ℝ) - -Complex.I * (sin (x * unitValue φ) : ℝ) := by
    apply Complex.ext
    · rw [cis_re]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · rw [cis_im]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [mean_congr e, mean_sub, mean_mul, ← mean_ofReal, ← mean_ofReal, odd, Complex.ofReal_zero, mul_zero, sub_zero, unitTransform]

def weight (i : ℕ) : ℤ := if i < 40 then 1 else if i < 80 then 300 else if i < 120 then 90000 else 385727
theorem prod_weight (g : ℤ → ℝ) :
    ∏ i : Fin 219, g (weight i) = g 1 ^ 40 * g 300 ^ 40 * g 90000 ^ 40 * g 385727 ^ 99 := by
  have e (n m : ℕ) (w : ℤ) (h : ∀ i < m, weight (n + i) = w) : ∏ i ∈ range m, g (weight (n + i)) = g w ^ m := by
    rw [prod_eq_pow_card fun i hi => congrArg g (h i (mem_range.1 hi)), card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i => g (weight i)) 219, show 219 = 0 + 40 + 40 + 40 + 99 from rfl, prod_range_add,
    prod_range_add, prod_range_add, prod_range_add, prod_range_zero, one_mul, e _ _ 1, e _ _ 300, e _ _ 90000, e _ _ 385727]
  all_goals intro i hi; unfold weight; split_ifs <;> omega
theorem mean_cis_smooth (x : ℝ) : uniformMean (fun φ => cis (x * smooth φ)) = smoothingTransform x := by
  have e (φ : UnitDraws 219) : cis (x * smooth φ) = ∏ i : Fin 219, cis ((weight i * x) * unitValue (φ i)) := by
    rw [← cis_sum, smooth, Int.cast_sum, mul_sum]
    refine congrArg cis (sum_congr rfl fun i _ => ?_)
    rw [Int.cast_mul, ← mul_assoc, mul_comm x]; rfl
  rw [mean_congr e, mean_pi fun (i : Fin 219) φ => cis ((weight i * x) * unitValue φ)]
  simp only [mean_cis_unit]
  rw [← Complex.ofReal_prod, prod_weight fun w => unitTransform (w * x), smoothingTransform]
  simp only [Int.cast_one, one_mul, Int.cast_ofNat]
theorem Rhat_zero : smoothingTransform (angleOf 0) = 1 := by
  apply Complex.ofReal_injective
  rw [← mean_cis_smooth, mean_congr (g := fun _ => 1) fun φ => by rw [angleOf, Nat.cast_zero, mul_zero, zero_div, zero_mul, cis_zero],
    mean_one, Complex.ofReal_one]
theorem Rhat_flip {k : ℕ} (hk : k ≤ P4) : smoothingTransform (angleOf (P4 - k)) = smoothingTransform (angleOf k) := by
  have even (x : ℝ) : unitTransform (-x) = unitTransform x := mean_congr fun φ => by rw [neg_mul, cos_neg]
  have e : smoothingTransform (-angleOf k) = smoothingTransform (angleOf k) := by simp only [smoothingTransform, mul_neg, even]
  apply Complex.ofReal_injective
  rw [← e, ← mean_cis_smooth, ← mean_cis_smooth]
  exact mean_congr fun φ => by rw [th_eq, th_eq, cis_flip tt_pos hk, neg_mul]
end Graupel.Proof.Head.Four
