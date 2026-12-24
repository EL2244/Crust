import Graupel.Proof.IdealKeygen.LowJoin
import Graupel.Proof.Tamper.Release.Core
import Graupel.Proof.Tamper.Release.Ending
import Graupel.Turns.Keys.Proof.Tokens.Plan
open Common Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the last hops, as after the two earlier games -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Common (Game)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eCell eSmooth phi_nonneg)
open Graupel.Tamper (any)
/-- A draw from a point is no draw. -/
theorem unflagged_dealer (m B) : Game.chance (unflagged .dealer m) B = (Tamper.Release.tried m).chance B := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Alike.fixed_eq ?_ _)
  refine ((Alike.bind_right _ fun y => (Alike.serve_host _ (fun x s => ?_) _).bind_left _).serve_left ..).fmap _
  rcases x with x | d
  · exact .refl _
  · obtain ⟨_ | b, s⟩ := s
    exacts [Alike.sure .., .refl _]
/-- Three hops and a bound y on the last game, joined. -/
theorem folded {a b c d y : ℝ} (c0 : 0 ≤ c) (h₁ : a ≤ phi ^ caps.tries * b + eSmooth)
    (h₂ : b ≤ proved.CG * c ^ (1 - 1 / 450 : ℝ) + proved.est) (h₃ : c ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * d) (h₄ : d ≤ y) :
    0 ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y ∧
      a ≤ phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est) + eSmooth := by
  obtain ⟨cg, -, -, fρ, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have u := h₃.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₄ (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  exact ⟨c0.trans u, h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow c0 u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _)⟩
set_option exponentiation.threshold 600 in
theorem ending : Ending := fun o B v p b few => by
  have e := (p 1 (Sign.own caps) caps.tries eCell (by unfold eCell; positivity)).2.1
  cases o
  · rw [unflagged_dealer]
    exact folded (Sign.chance_nonneg ..) (Tamper.Release.hop13 B) (Tamper.Release.hop14 B) (Tamper.Release.hop15 B)
      ((Tamper.Release.ending B v p b few).trans
        (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e) _) (add_assoc ..)))
  · exact folded (Sign.chance_nonneg ..) (IdealKeygen.hop13 B) (IdealKeygen.hop14 B) (IdealKeygen.hop15 B)
      ((IdealKeygen.ending B v p b few).trans
        (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e) _) (add_assoc ..)))
end Graupel.Turns.Keys.WithTokens
