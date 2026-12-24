import Moulin.Proof.Renyi.KhinSpec
import Moulin.Proof.Renyi.KhinTropp

open Matrix Finset
open scoped Nat

namespace Moulin.Proof.Renyi.Khin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rows (U : Matrix ι ι ℝ) (S : Finset ι) : ι → S → ℝ := fun a i => U a i

theorem frame_rows {U : Matrix ι ι ℝ} (hU : Flat U) (S : Finset ι) : Frame (rows U S) := by
  ext i j
  have := congrFun (congrFun hU.orth i) j
  simp only [mul_apply, transpose_apply, one_apply] at this
  simp only [X, rows, of_apply, one_mul, one_apply, this, Subtype.ext_iff]

theorem rows_norm {U : Matrix ι ι ℝ} (hU : Flat U) (S : Finset ι) (a : ι) :
    rows U S a ⬝ᵥ rows U S a = (S.card : ℝ) / Fintype.card ι := by
  simp only [dotProduct, rows, ← sq, hU.flat]
  simp [div_eq_mul_inv]

theorem opnLeOne : OpnLeOne ι := fun U hU S η =>
  (spX (rows U S) η).opn_le zero_le_one (abs_lam_le (frame_rows hU S) η _)

theorem betaAnti : BetaAnti ι := fun U hU S _ _ h =>
  avg_mono fun η => pow_le_pow_of_le_one (norm_nonneg _) (opnLeOne U hU S η) h

theorem betaLeOne : BetaLeOne ι := fun U hU S K =>
  (betaAnti U hU S 0 K (Nat.zero_le _)).trans (by simp [betaS, avg_const])

theorem khintchine : Khintchine ι := fun U hU S p hp => by
  have := khintchine_frame (frame_rows hU S) (by positivity) (fun a => (rows_norm hU S a).le) hp
  rwa [Fintype.card_coe] at this

theorem tropp : Tropp ι := fun U hU S hS K hK θ hθ => by
  have h1 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h2 : (0 : ℝ) < Fintype.card ι := by
    obtain ⟨i, -⟩ := hS; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := tropp_frame (frame_rows hU S) (div_pos h1 h2) (fun a => (rows_norm hU S a).le) hK hθ
  rwa [Fintype.card_coe, one_div_div, ← mul_div_assoc] at this

theorem beta_le_of_le {U : Matrix ι ι ℝ} (hU : Flat U) (S : Finset ι) {K p : ℕ} (hp : 1 ≤ p)
    (h : 2 * p ≤ K) :
    betaS U S K ≤ (S.card : ℝ) * ((2 * p - 1)‼ : ℝ) * ((S.card : ℝ) / Fintype.card ι) ^ p :=
  (betaAnti U hU S _ _ h).trans (khintchine U hU S p hp)

end Moulin.Proof.Renyi.Khin
