import Glaze.Game.Proof.Fixed.Centre
import Pingo.Scores.Proof.Fixed.Join

/-! # Samplers in fixed point: what the key check gives the nonce and the score -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Real Matrix Glaze.Proof JointTest JointTest.Proof Prem

theorem len_le {ρ : Row} (h : ρ ∈ rows) : ρ.B ≤ 0.157 := by
  have s := (rowFacts h).scale
  have b : (ρ.bt : ℝ) ≤ 157 := by exact_mod_cast (rows_nat ρ h).2.2.1.2
  rw [Row.B, Row.b, div_le_iff₀ s]
  nlinarith [Int.floor_le (ρ.scale * ρ.bt / 1000)]

theorem devs_ge {ρ : Row} (h : ρ ∈ rows) (i : Fin (11 * 256)) : 1000 ≤ ρ.devs i := by
  obtain ⟨-, -, l1, l2⟩ := dev_sq h
  simp only [Row.devs, Row.checked]
  split_ifs <;> exact le_sqrt_of_sq_le (by linarith)

theorem keyPart : KeyPart := by
  intro ρ row x κ pass
  have range := inRange (x := x) (κ := κ) row
  refine ⟨fun v => ?_, fun c fit => ?_, fun A M even fills => ?_⟩
  · obtain ⟨V, -, hV⟩ := Centre.dev_mem (x := x) (κ := κ) row
    set K := ρ.checked x κ
    have a := weighted_le range pass.2 ((times K.kappa)⁻¹ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_kappa pass.2), one_mulVec] at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (sub_le_self _ range.2.1))) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have p := range.1 i.divNat
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos p 2), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (hV _).2.2 2) (sq_nonneg _)
  · have ok := (keyCheck' _ _ _ _ _ _ range pass.2 (fit_admissible fit)).1
    exact (abs_le_of_sq_le_sq' ((Party.norm_key_sq _ ok).trans_le (pow_le_pow_left₀ range.2.2.2 (len_le row) 2)) (by norm_num)).2
  · obtain ⟨c, fit⟩ := exists_fit
    have h := (signer row (by rwa [inv_pow, ← one_div]) pass.2 fit).honest
    rw [inv_pow, ← one_div] at h
    exact ⟨⟨le_rfl, devs_ge row, rfl, fills.1, fills.2, h.2.2, Pingo.Scores.Fixed.share_ge A⟩, h.2.1⟩

end Glaze.Game.Fixed
