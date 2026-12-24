import Glaze.Finer.Game.Statement.Closed
import Glaze.Finer.Game.Statement.Series
-- A copy of `Glaze.Game.Statement.ClosedCode` for cells of 11 bits and more signers.
/-! # Glaze: the bound with a named dealer and a written sampler, for the programs of the code

`ClosedAll` at the printed programs with the series and the Newton steps of `Statement/Series`. Beside the caps, the counts and `C ⊆ U`, the one premise
is `Starts`. The dealer is the written one of `Statement/KeyRate` and not that of the code, and the numbers `d` of deals and `r` of runs are free. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- **On the engine with real messages, with seeds of the dealer and the programs of the code.** -/
def ClosedCode : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let D : Draws Γ.ρ Γ.R := (programs ρ (.printed ρ reciprocal root)).draws
  n.total ≤ 2 ^ 180 → ∀ oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
    (A : OnWire.Attacker (All.model D oneKey d n Qr) Φ) m q, C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (D.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.2 : ℝ)))
    (n.inPrint Qr (hardness U B))) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)

end Glaze.Game
