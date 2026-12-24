import GyreHelped.Engine.Proof.Deal.Points
/-! # The masks of setting B

A mask is the interpolation of the points that its seeds take from streams. So the holders' shares lie on the sum of the
helpers' values at 0 and of the masks less their values at 0, and a move of a mask by a polynomial of degree below `T` is a
shift of the seeds' points by its values and of the pads by their negatives. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace Masks

/-- Values that differ from `r` on `s` by those of a polynomial of degree below `#s` interpolate to the sum. -/
theorem interpolate_add {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Fq) (hx : Set.InjOn x s) (P : Fq[X])
    (hP : P.degree < #s) {r r' : ι → Fq} (h : ∀ i ∈ s, r' i = r i + P.eval (x i)) :
    Lagrange.interpolate s x r' = Lagrange.interpolate s x r + P := by
  have e : (fun i => r i + P.eval (x i)) = r + fun i => P.eval (x i) := rfl
  rw [interpolate_congr s x h, e, map_add, interpolate_eval_self s x hx P hP]

variable {N : ℕ}

theorem natDegree_maskPoly (hN : N ≤ 1024) {T : ℕ} (hT : 1 ≤ T) {S : Finset (Fin N)} (hS : #S = T) (st : Fin N → ℕ → Fq)
    (v : ℕ) : (maskPoly S st v).natDegree ≤ T - 1 :=
  natDegree_interpolate_le S helperPt (helper_inj hN).injOn _ (by omega)

/-- A holder takes its point of each mask when the values reach it as sent. -/
theorem maskTaken_sent (hN : N ≤ 1024) (S : Finset (Fin N)) (st : Fin N → ℕ → Fq) {n v : ℕ} (hv : v < n) (j : Fin N) :
    maskTaken S st j (maskSent S st n j) v = (maskPoly S st v).eval (helperPt j) := by
  unfold maskTaken maskSent
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    exact (Lagrange.eval_interpolate_at_node (fun j => st j (place .mask v)) (helper_inj hN).injOn hj).symm
  · rw [if_neg hj, if_neg hj]
    simp [List.getD_eq_getElem?_getD, hv]

/-- The shift of the streams for a move `Q` of the masks: `Q v` at a mask's place and its negative at the pad's. -/
def shift (n : ℕ) (Cs : Finset (Fin N)) (Q : ℕ → Fq[X]) (j : Fin N) (x : ℕ) : Fq :=
  if j ∈ Cs ∨ x ∉ maskPlaces n then 0
  else if x.unpair.1 = 5 then (Q x.unpair.2).eval (helperPt j) else -(Q x.unpair.2).eval (helperPt j)

theorem shift_mask {n : ℕ} {Cs : Finset (Fin N)} {Q : ℕ → Fq[X]} (hQ : ∀ v, ∀ j ∈ Cs, (Q v).eval (helperPt j) = 0) {v : ℕ}
    (hv : v < n) (j : Fin N) : shift n Cs Q j (place .mask v) = (Q v).eval (helperPt j) := by
  have hx : place .mask v ∈ maskPlaces n := mem_union_left _ (mem_image_of_mem _ (mem_range.2 hv))
  unfold shift
  by_cases hj : j ∈ Cs
  · rw [if_pos (Or.inl hj), hQ v j hj]
  · rw [if_neg (by simp [hj, hx])]
    simp [place, Use.tag]

theorem shift_pad {n : ℕ} {Cs : Finset (Fin N)} {Q : ℕ → Fq[X]} (hQ : ∀ v, ∀ j ∈ Cs, (Q v).eval (helperPt j) = 0) {v : ℕ}
    (hv : v < n) (j : Fin N) : shift n Cs Q j (place .maskPad v) = -(Q v).eval (helperPt j) := by
  have hx : place .maskPad v ∈ maskPlaces n := mem_union_right _ (mem_image_of_mem _ (mem_range.2 hv))
  unfold shift
  by_cases hj : j ∈ Cs
  · rw [if_pos (Or.inl hj), hQ v j hj, neg_zero]
  · rw [if_neg (by simp [hj, hx])]
    simp [place, Use.tag]

end Masks
open Masks

theorem holderShares : HolderShares := by
  intro M N T n S st w hT hN hS v hv
  refine ⟨C (∑ a, helperWeight univ a 0 * w a v) +
    ∑ a, C (helperWeight univ a 0) * (maskPoly (S a) (st a) v - C ((maskPoly (S a) (st a) v).eval 0)), ?_, ?_, fun j => ?_⟩
  · refine lt_of_le_of_lt (b := T - 1) ((natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)) (by omega)
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_maskPoly hN hT (hS a) _ _) (by simp))
  · simp [eval_finsetSum]
  · simp only [holderShare, masked, maskTaken_sent hN _ _ hv, eval_add, eval_C, eval_finsetSum, eval_mul, eval_sub,
      ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

theorem maskMoves : MaskMoves := by
  intro N T n S Cs Q hN hS hQ
  have hz : ∀ v, ∀ j ∈ Cs, (Q v).eval (helperPt j) = 0 := fun v => (hQ v).2
  have hp : ∀ (st : Fin N → ℕ → Fq), ∀ v < n, maskPoly S (st + shift n Cs Q) v = maskPoly S st v + Q v := fun st v hv =>
    interpolate_add S helperPt (helper_inj hN).injOn (Q v) (degree_lt_of_natDegree_le le_rfl (hS ▸ (hQ v).1))
      fun j _ => by simp only [Pi.add_apply, shift_mask hz hv]
  refine ⟨shift n Cs Q, fun j x h => if_pos h, fun st w => ⟨fun v hv => ?_, fun j => ?_, fun j _ got v hv => ?_⟩⟩
  · simp only [masked, hp st v hv, Pi.add_apply, eval_add]
    ring
  · unfold maskSent
    split_ifs
    · rfl
    · refine List.map_congr_left fun v hv => ?_
      have hv' : v < n := List.mem_range.1 hv
      simp only [hp st v hv', Pi.add_apply, eval_add, shift_pad hz hv']
      ring
  · unfold maskTaken
    split_ifs
    · simp only [Pi.add_apply, shift_mask hz hv]
    · simp only [Pi.add_apply, shift_pad hz hv]
      ring

end GyreHelped.Engine.Deal
