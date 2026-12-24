import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftRealizesLayered
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftRealizesSim
import Ml87.Glaze.Centred.Game.Proof.Pool.Most
import Ml87.Glaze.Centred.Game.Proof.Pool.Unready
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftRealizes` at the constants of ML-DSA-87.
/-! # The pool realizes the check under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Classical JointTest Hybrid Pooled
open Finset hiding image

theorem realizesLate : RealizesLate := by
  intro Γ pass C n Qr V A row sized few cnt
  refine ⟨?_, counts_late C Qr row sized cnt⟩
  have paid := costs_late pass C n.Qa n.Qs Qr V row sized cnt
  have a₁ := layered_late (pass := pass) (C := C) (Qr := Qr) (V := V) n A
  have a₁₁ := simulated_late pass C Qr n V A sized few
  have a₃ := privatePads Γ C n.Qa Qr _ _ row few paid
  have a₄ := Hybrid.tossed Γ C n.Qa Qr _ _ row few paid
  have a₅ := split Γ C n.Qa Qr _ _ row few paid fun e => e.1.1 ∨ e.2.2.early ∨ e.2.2.reused
  have a₆ := clash Γ C n.Qa Qr _ _ row few paid
  have a₇ := reused Γ C n.Qa Qr _ _ row few paid
  have a₈ := Hybrid.total Γ C n.Qa Qr _ _ row few paid
  have a₉ := Hybrid.early Γ C n.Qa Qr _ _ row few paid
  have a₁₀ := unready Γ C n.Qa Qr _ _ row few paid
  set p := run C n.Qa Qr true true true (callerLate pass C n.Qa n.Qs Qr V A)
  have b₁ := odds_or p (E := fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused) (A := fun e => e.1.1.1 ∧ ¬ e.Bad) (B := End.Bad)
    fun e h => by unfold End.Bad; tauto
  have b₂ := odds_or p (E := End.Bad) (A := (·.1.1.2.clash)) fun e h => h
  have b₃ := odds_or p (A := (·.2.2.2.early)) (B := fun e => e.2.2.2.reused ∨ e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₄ := odds_or p (A := (·.2.2.2.reused)) (B := fun e => e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₅ := odds_or p (A := (·.2.2.2.total)) (B := (·.2.2.2.unready)) fun e h => h
  have five : (5 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast rows_five row
  have eq : Hybrid.calls Γ.ρ.N n.Qa (n.q + 2 ^ 10 * n.qM) = n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by
    unfold Hybrid.calls; push_cast; ring
  simp only [eq] at a₃ a₆ a₇ a₉ a₁₀
  unfold poolLoss
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
  generalize (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 : ℝ) = Q at *
  have u : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  simp only [mul_div_assoc] at *
  generalize Q / 2 ^ 256 = x at *
  generalize Q ^ 2 / 2 ^ 513 = y at *
  nlinarith [mul_le_mul_of_nonneg_right five u]

end Glaze.Game.Generated
