import Glaze.Game.Quantum.Statement.Whole

/-! # Glaze's three layers: Born's rule for the solvers -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum

/-- **The chance of a verdict is the chance by Born's rule**, for each circuit that `WholeSolvers` names, beside `H` and its private oracles on tables that are drawn whole. -/
def SolverBorn : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 _ _ _ M => ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P Prop) (e : ℕ) i,
  (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let L := (holding' (stackedLaw ν)).comp ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last)); let E := (World.romWith L.ν).env
  Tabled E (fun _ => true) ∧ ∀ T : Mixture E fun _ => true, Pr (wholeCircuit n Qr C U j ν 𝒜 M J Prop pre last i) = byBorn T ((stacked n Qr C 𝒜).through L) i

end Glaze.Game.Quantum
