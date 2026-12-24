import Ml87.Common.Regularity.Proof.Plan
import Ml87.Common.Regularity.Proof.Ring
-- A copy of `Common.Regularity.Proof.FourierCount` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The count of nonces whose image lies in a product of sets -/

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

end Chars

open Chars

/-- The dot product of v with A y is the dot product of the adjoint image of v with y. -/
theorem adj_dot (A : Mat) (v : Vec 8 Fq) (y : Vec 7 Fq) : ∑ k, v k * A.app y k = ∑ i, adj A v i * y i := by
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

end Common.Regularity
