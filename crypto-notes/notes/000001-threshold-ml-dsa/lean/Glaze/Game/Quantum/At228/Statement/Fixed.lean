import Glaze.Game.Quantum.At228.Statement.Draws
import JointTest.Statement.Redraw
import Rime.Model.Functions
import Glaze.Game.Statement.Fixed

/-! # Glaze with samplers in fixed point, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Fixed`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest
open Finset hiding image
open scoped Matrix
variable {Γ : Setting} {ρ : Row} {R : Rotation}

/-! ## Corollary 1 of proofs/glaze.md -/
/-- A claim for all settings, routines that meet the table and adversaries, on the bound `Bound x` for the advantage `x` with exact draws. -/
def Sampling (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ) (_ : Adversary (scheme₃ Γ) (Forgery (types Γ)))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e C (n : Numbers) Qr A, Γ.ρ ∈ rows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
    (Draws.Counted P.draws) n A → claim Γ C n Qr ((Draws.recast P.draws) A) fun x =>
      (Draws.advantage P.draws) C n Qr A ≤ redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x
/-- **Samplers give way to exact draws.** -/
def Sampled : Prop := Sampling fun _ C n Qr A Bound => Bound (advantage₃ C n Qr A) ∧ Counted₃ n A
/-- **Unforgeability with samplers.** The bound of `Unforgeable` stands under the power. -/
def SampledUnforgeable : Prop := Sampling fun Γ C n Qr A Bound => ∀ (U : PieceSet Γ.ρ) j, Γ.Specified n → C ⊆ U.1 →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  Bound (proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- The bound of `Printed` with samplers: the terms `2⁻²¹⁹` and `Qa/2^k`, the factor `f` on a power of the small terms, and `2^b` in place of `2^0.47`. -/
def Routine.InPrint (P : Routine Γ.ρ Γ.R) (C : Finset (Party Γ.ρ)) (k : ℕ) (f b : ℝ) : Prop := ∀ (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → (Draws.Counted P.draws) n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr ((Draws.recast P.draws) A)))
  (Draws.advantage P.draws) C n Qr A ≤ 2⁻¹ ^ 219 + n.Qa / 2 ^ k +
    f * (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ b * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **The bound in print**, at the precision of Table 9 of proofs/glaze.md and any corrupt set, and at the precision of the printed programs for at most seven
honest members, as when `T - 1` parties are corrupt. -/
def SampledPrinted : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) C, (P.Meets (2⁻¹ ^ 44) → Routine.InPrint P C 204 1.053 0.56) ∧
  (P.Meets (2 ^ (-44.25 : ℝ)) → honest C ≤ 7 → Routine.InPrint P C 206 1.017 0.51)

end Glaze.Game.At228
