import Common.Regularity.Proof.Plan
import Common.Regularity.Proof.Ring

/-! # The count of nonces whose image lies in a product of sets

A primitive character of a finite ring writes the indicator of a set as a sum over frequencies. So the number of y in a
product of sets with L y in another product of sets is a sum over vectors v of products of character sums. The term at
v = 0 is the product's share, and the other terms bound the error. -/

noncomputable section
namespace Common.Regularity
open Finset

namespace Chars

variable {F I K : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] {ψ : AddChar F ℂ}

/-- The character sum of S at x. -/
def sumAt (ψ : AddChar F ℂ) (S : Finset F) (x : F) : ℂ := ∑ s ∈ S, ψ (x * s)

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem char_sum (s : Finset I) (f : I → F) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

omit [Fintype F] [DecidableEq F] in
theorem sumAt_zero (S : Finset F) : sumAt ψ S 0 = #S := by simp [sumAt]

omit [DecidableEq F] in
theorem norm_sumAt_neg (S : Finset F) (x : F) : ‖sumAt ψ S (-x)‖ = ‖sumAt ψ S x‖ := by
  rw [← RCLike.norm_conj (sumAt ψ S x), sumAt, sumAt, map_sum]
  simp only [neg_mul, AddChar.map_neg_eq_conj]

theorem indicator_eq (hψ : ψ.IsPrimitive) (S : Finset F) (w : F) :
    ∑ v, sumAt ψ S v * ψ (-(v * w)) = if w ∈ S then (Fintype.card F : ℂ) else 0 := by
  have : ∀ v, sumAt ψ S v * ψ (-(v * w)) = ∑ s ∈ S, ψ (v * (s - w)) := fun v => by
    rw [sumAt, sum_mul]
    exact sum_congr rfl fun s _ => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp only [this]
  rw [sum_comm]
  simp only [AddChar.sum_mulShift _ hψ, sub_eq_zero, Nat.cast_ite, Nat.cast_zero, sum_ite_eq']

variable {L : (I → F) → K → F} {L' : (K → F) → I → F}

theorem count_eq (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i)
    (Y : I → Finset F) (W : K → Finset F) :
    (#{y ∈ Fintype.piFinset Y | ∀ k, L y k ∈ W k} : ℂ) * (Fintype.card F : ℂ) ^ Fintype.card K =
      ∑ v : K → F, (∏ k, sumAt ψ (W k) (v k)) * ∏ i, sumAt ψ (Y i) (-L' v i) := by
  have one : ∀ y, (if ∀ k, L y k ∈ W k then (Fintype.card F : ℂ) ^ Fintype.card K else 0) =
      ∑ v : K → F, (∏ k, sumAt ψ (W k) (v k)) * ∏ i, ψ (-L' v i * y i) := by
    intro y
    have h := prod_univ_sum (fun _ : K => (univ : Finset F)) fun k v => sumAt ψ (W k) v * ψ (-(v * L y k))
    rw [Fintype.piFinset_univ] at h
    simp only [indicator_eq hψ, Fintype.prod_ite_zero, prod_const, card_univ] at h
    refine Eq.trans (by congr) (h.trans (sum_congr rfl fun v _ => ?_))
    rw [prod_mul_distrib, ← char_sum, ← char_sum, sum_neg_distrib, adjoint]
    simp only [neg_mul, sum_neg_distrib]
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_congr rfl fun y _ => one y, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum, ← prod_univ_sum Y fun i s => ψ (-L' v i * s)]
  rfl

/-- The count differs from the share of the product by at most the sum over the other frequencies. -/
theorem count_le (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (Y : I → Finset F) (W : K → Finset F) :
    |(#{y ∈ Fintype.piFinset Y | ∀ k, L y k ∈ W k} : ℝ) - (∏ k, (#(W k) / Fintype.card F : ℝ)) * ∏ i, (#(Y i) : ℝ)| ≤
      ∑ v ∈ univ.erase 0, (∏ k, ‖sumAt ψ (W k) (v k)‖ / Fintype.card F) * ∏ i, ‖sumAt ψ (Y i) (L' v i)‖ := by
  have hc : (Fintype.card F : ℂ) ^ Fintype.card K ≠ 0 := pow_ne_zero _ (by simp)
  have h := count_eq hψ adjoint Y W
  rw [← add_sum_erase _ _ (mem_univ (0 : K → F))] at h
  simp only [h0, Pi.zero_apply, neg_zero, sumAt_zero] at h
  have e : (((#{y ∈ Fintype.piFinset Y | ∀ k, L y k ∈ W k} : ℝ) -
      (∏ k, (#(W k) / Fintype.card F : ℝ)) * ∏ i, (#(Y i) : ℝ) : ℝ) : ℂ) =
      ∑ v ∈ univ.erase 0, (∏ k, sumAt ψ (W k) (v k) / Fintype.card F) * ∏ i, sumAt ψ (Y i) (-L' v i) := by
    push_cast
    simp only [prod_div_distrib, prod_const, card_univ, div_mul_eq_mul_div, ← sum_div]
    rw [eq_div_iff hc, sub_mul, div_mul_cancel₀ _ hc, h, add_sub_cancel_left]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_)
  simp only [norm_mul, norm_prod, norm_div, Complex.norm_natCast, norm_sumAt_neg]

end Chars

open Chars

/-- The dot product of v with A y is the dot product of the adjoint image of v with y. -/
theorem adj_dot (A : Mat) (v : Vec 6 Fq) (y : Vec 5 Fq) : ∑ k, v k * A.app y k = ∑ i, adj A v i * y i := by
  have hy : A.app y = ∑ i, y i • A.app (Pi.single i (1 : Fq)) := by
    conv_lhs => rw [← univ_sum_single y]
    rw [app_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← app_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [hy, adj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem adj_zero (A : Mat) : adj A 0 = 0 := by
  funext i
  simp only [adj, Pi.zero_apply, zero_mul, sum_const_zero]

theorem hat_eq (S : Finset Fq) (x : Fq) : hat S x = sumAt ZMod.stdAddChar S x := rfl

theorem oneMatrix : OneMatrix := by
  intro A Y W hY
  have h := count_le (ZMod.isPrimitive_stdAddChar q) (adj_dot A) (adj_zero A) Y W
  have hp : (0 : ℝ) < ∏ i, (#(Y i) : ℝ) := prod_pos fun i _ => by exact_mod_cast (hY i).card_pos
  rw [ZMod.card] at h
  simp only [prod_div_distrib (s := (univ : Finset (Fin (5 * 256)))), hat_eq, ← mul_div_assoc, ← sum_div]
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  convert h <;> rfl

end Common.Regularity
