import Stateless.Proof.Cover
import Common.Tools.Given
import Common.Laws
/-! # A draw by coefficients is a draw given the whole rounding -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (NoncePiece)
open scoped BigOperators ENNReal

/-- Independent draws, each given its own test, are one draw given all tests. -/
theorem each_given {α : Type} {n : ℕ} (p : Fin n → PMF α) (P : Fin n → α → Prop) (h : ∀ i, ∃ x, P i x ∧ x ∈ (p i).support) :
    (each n fun i => given (p i) (P i)) = given (each n p) fun v => ∀ i, P i (v i) := by
  have hi (i : Fin n) : (p i).toOuterMeasure {x | P i x} ≠ 0 := event_ne_zero_iff.2 (h i)
  choose v0 h0 using h
  have hall : (each n p).toOuterMeasure {v | ∀ i, P i (v i)} ≠ 0 :=
    event_ne_zero_iff.2 ⟨v0, fun i => (h0 i).1, by
      rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => (h0 i).2⟩
  let w (v : Fin n → α) : ℝ≥0∞ := if ∀ i, P i (v i) then each n p v else 0
  have e1 (v : Fin n → α) : (each n fun i => given (p i) (P i)) v = w v * ∏ i, ((p i).toOuterMeasure {x | P i x})⁻¹ := by
    rw [each_apply, prod_congr rfl fun i _ => given_apply (hi i) (v i), prod_mul_distrib]
    congr 1
    by_cases hv : ∀ i, P i (v i)
    · simp only [w, if_pos hv, each_apply]; exact prod_congr rfl fun i _ => if_pos (hv i)
    · simp only [w, if_neg hv]
      obtain ⟨i, hn⟩ := not_forall.1 hv
      exact prod_eq_zero (mem_univ i) (if_neg hn)
  have e2 (v : Fin n → α) : (given (each n p) fun v => ∀ i, P i (v i)) v =
      w v * ((each n p).toOuterMeasure {v | ∀ i, P i (v i)})⁻¹ := by
    rw [given_apply hall]; congr
  have s1 := (each n fun i => given (p i) (P i)).tsum_coe
  have s2 := (given (each n p) fun v => ∀ i, P i (v i)).tsum_coe
  simp only [e1, e2, ENNReal.tsum_mul_right] at s1 s2
  rw [mul_comm] at s1 s2
  ext v
  rw [e1, e2, ENNReal.eq_inv_of_mul_eq_one_left s1, ENNReal.eq_inv_of_mul_eq_one_left s2]

/-- The lacking piece drawn by coefficients is a uniform piece given the rounding. -/
theorem drawGiven_given (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) :
    drawGiven J X g = given (unif NoncePiece) fun x => gOf (update X J x) = g := by
  have e : (fun x : NoncePiece => gOf (update X J x) = g) =
      fun x => ∀ i, roundNonce (update (fun j => X j i) J (x i)) = g i := by
    funext x
    have c (i : Fin (5 * 256)) : (fun j => update X J x j i) = update (fun j => X j i) J (x i) := by
      funext j
      by_cases h : j = J
      · subst h; simp
      · simp [h]
    simp only [funext_iff, gOf, c]
  rw [drawGiven, each_given, e, ← unif_pi]
  intro i
  obtain ⟨a0, -, -, -, h⟩ := coversNonce J fun j => X j i
  obtain ⟨x, hx, -⟩ := h (g i) a0 le_rfl (by simp)
  exact ⟨x, hx.1, by simp⟩
end Stateless
