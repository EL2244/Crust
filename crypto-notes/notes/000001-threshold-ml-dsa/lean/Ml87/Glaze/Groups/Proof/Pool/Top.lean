import Ml87.Glaze.Centred.Game.Proof.Pool.Top
import Ml87.Glaze.Groups.Proof.Pool.Flat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Top` for keys on small groups.
/-! # The hops give the claim -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid (odds_or)

theorem realizes_of (h₁ : Layered) (h₂ : Costs) (h₃ : Private) (h₄ : Tosses) (h₅ : Split) (h₆ : Clash) (h₇ : Reused) (h₈ : Tied)
    (h₉ : Early) (h₁₀ : Dup) (h₁₁ : Simulated) (h₁₂ : Counts) : Realizes := by
  intro Γ ν C n A row sound few cnt
  refine ⟨?_, h₁₂ Γ ν C n A row sound few cnt⟩
  have paid := h₂ Γ ν C n A row sound few cnt
  have a₁ := h₁ Γ ν C n A row sound few cnt
  have a₁₁ := h₁₁ Γ ν C n A row sound few cnt
  have a₃ := h₃ Γ ν C n.Qa _ _ row few paid
  have a₄ := h₄ Γ ν C n.Qa _ _ row few paid
  have a₅ := h₅ Γ ν C n.Qa _ _ row few paid fun e => e.1.1 ∨ e.2.2.early ∨ e.2.2.reused
  have a₆ := h₆ Γ ν C n.Qa _ _ row few paid
  have a₇ := h₇ Γ ν C n.Qa _ _ row few paid
  have a₈ := h₈ Γ ν C n.Qa _ _ row few paid
  have a₉ := h₉ Γ ν C n.Qa _ _ row few paid
  have a₁₀ := h₁₀ Γ ν C n.Qa _ _ row few paid
  set p := run ν C n.Qa true true true (caller ν C n.Qa n.Qs A)
  have b₁ := odds_or p (E := fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused) (A := fun e => e.1.1.1 ∧ ¬ e.Bad) (B := End.Bad)
    fun e h => by unfold End.Bad; tauto
  have b₂ := odds_or p (E := End.Bad) (A := (·.1.1.2.clash)) fun e h => h
  have b₃ := odds_or p (A := (·.2.2.1.dup)) (B := fun e => e.2.2.2.early ∨ e.2.2.2.reused ∨ e.2.2.2.tied) fun e h => h
  have b₄ := odds_or p (A := (·.2.2.2.early)) (B := fun e => e.2.2.2.reused ∨ e.2.2.2.tied) fun e h => h
  have b₅ := odds_or p (A := (·.2.2.2.reused)) (B := (·.2.2.2.tied)) fun e h => h
  have five : (5 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast N_ge row
  have eq : calls Γ.ρ.N n.Qa (n.q + 2 ^ 10 * n.qM) = n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by
    unfold calls; push_cast; ring
  simp only [eq] at a₃ a₆ a₇ a₉ a₁₀
  unfold poolLoss
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
  generalize (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 : ℝ) = Q at *
  have u : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  simp only [mul_div_assoc] at *
  generalize Q / 2 ^ 256 = x at *
  generalize Q ^ 2 / 2 ^ 513 = y at *
  generalize Q ^ 2 / 2 ^ 384 = z at *
  nlinarith [mul_le_mul_of_nonneg_right five u]

end Glaze.Game.Joined.Hybrid
