import Mathlib
import FewBad
import Reconciliation
open Finset
namespace BroadcastKeyShift

/-- A parameter set of Section J. br2 is the integer part of b_r^2. -/
structure Params where
  (κ γ E n n' nb br2 By B : ℕ)

def sets : List Params :=
  [⟨43, 16, 16384, 2432, 2672, 1600, 297159, 20680020965, 21318171490⟩,
   ⟨44, 16, 16384, 2448, 2736, 1576, 584823, 35324629015, 36226860194⟩,
   ⟨49, 10, 256, 2800, 3040, 792, 334529, 373742095, 385145736⟩,
   ⟨50, 10, 256, 2816, 3088, 784, 652186, 633575199, 649584742⟩,
   ⟨55, 16, 16384, 3152, 3392, 1400, 370027, 26331007062, 27137334290⟩,
   ⟨56, 16, 16384, 3168, 3456, 1392, 718940, 44596839754, 45727623890⟩]

theorem sets_ok : ∀ z ∈ sets, 2 * (z.E + 2) < 2 ^ z.γ ∧ z.γ < z.κ ∧ z.nb ≤ z.n ∧ 4 * z.B < 2 ^ (z.κ - 1) ∧ z.By ≤ z.B ∧
    z.br2 * ((z.n + z.n') * (z.E + 2) ^ 2) ≤ (z.B - z.By) ^ 2 ∧
    deltaA z.κ z.γ (z.E + 2) z.nb z.n' ≤ 1 / 2 ^ 256 := by decide +kernel

open Classical in
/-- In each set, at most a fraction 2^-256 of all matrices have a bad pair on their n_b rows. -/
theorem sets_bind : ∀ z ∈ sets,
    (#{A : Matrix (Fin z.nb) (Fin z.n') (ZMod (2 ^ z.κ)) | ¬ NoShort (lift A) (2 ^ z.κ) (z.E + 2 : ℕ)} : ℚ)
      ≤ 1 / 2 ^ 256 * Fintype.card (Matrix (Fin z.nb) (Fin z.n') (ZMod (2 ^ z.κ))) := fun z hz => by
  obtain ⟨h1, h2, -, -, -, -, h⟩ := sets_ok z hz
  exact (few_bad _ _ _ _ _ h1 h2.le).trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- So the hypotheses of bind_chain on the parameters and the matrix can be met in each set, with the first n_b rows opened. -/
theorem sets_witness : ∀ z ∈ sets, ∃ (h : z.nb ≤ z.n) (A : Matrix (Fin z.n) (Fin z.n') ℤ),
    2 * ((z.E : ℤ) + 2) < 2 ^ z.γ ∧ NoShort (A.submatrix (Fin.castLE h) id) (2 ^ z.γ * 2 ^ (z.κ - z.γ)) (z.E + 2) := by
  classical
  intro z hz
  obtain ⟨h1, h2, h3, -⟩ := sets_ok z hz
  have ex : ∃ A : Matrix (Fin z.nb) (Fin z.n') ℤ, NoShort A (2 ^ z.κ) (z.E + 2 : ℕ) := by
    by_contra c
    have h := sets_bind z hz
    rw [filter_true_of_mem (p := fun A => ¬ NoShort (lift A) _ _) fun A _ k => c ⟨_, k⟩, card_univ] at h
    have p : (0 : ℚ) < Fintype.card (Matrix (Fin z.nb) (Fin z.n') (ZMod (2 ^ z.κ))) := by exact_mod_cast Fintype.card_pos
    have : (1 : ℚ) / 2 ^ 256 < 1 := by norm_num
    nlinarith
  obtain ⟨A, hA⟩ := ex
  refine ⟨h3, Matrix.of fun r k => if c : r.val < z.nb then A ⟨r, c⟩ k else 0, by exact_mod_cast h1, ?_⟩
  rw [← pow_add, Nat.add_sub_cancel' h2.le]
  convert hA using 1
  · ext r k; simp
  · simp

/-- Theorem 2 for one row, in each set: only the key's norm and the checks of the hop relation are assumed. -/
theorem sets_follow : ∀ z ∈ sets, ∀ (A : Matrix (Fin z.n) (Fin z.n') ℤ) (r f p : Fin z.n → ℤ) (e s u : Fin z.n' → ℤ)
    (y c v w T : ℤ), |y| ≤ z.By → (∀ i, |f i| ≤ z.E + 2) → (∀ j, |s j| ≤ z.E + 2) → r ⬝ᵥ r + e ⬝ᵥ e ≤ z.br2 →
    (∀ i, 2 ^ (z.κ - 1) * 2 ∣ (p - (A.mulVec s + f)) i) → (∀ j, 2 ^ (z.κ - 1) * 2 ∣ (u - (Matrix.vecMul r A + e)) j) →
    2 ^ (z.κ - 1) * 2 ∣ v - (r ⬝ᵥ p + y + c) → 2 ^ (z.κ - 1) * 2 ∣ w - (u ⬝ᵥ s + c) →
    (dist (2 ^ (z.κ - 1)) v ≤ 2 * z.B → T = bit (2 ^ (z.κ - 1)) v) →
    recon (2 ^ (z.κ - 1)) z.B w T % 2 = (v / 2 ^ (z.κ - 1)) % 2 := by
  intro z hz A r f p e s u y c v w T hy hf hs hr hp hu hv hw hT
  obtain ⟨-, -, -, h4, hB, hb, -⟩ := sets_ok z hz
  zify [hB] at h4 hb
  zify at hB
  exact follow_row A r f p e s u (G := z.B - z.By) (by linarith) hy (by linarith) h4 hf hs hr hb hp hu hv hw hT
end BroadcastKeyShift
#print axioms BroadcastKeyShift.sets_bind
#print axioms BroadcastKeyShift.sets_witness
#print axioms BroadcastKeyShift.sets_follow
