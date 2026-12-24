import Glaze.Game.Quantum.At228.Quantum.Statement.Whole

/-! # Glaze's three layers: Born's rule for the solvers, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/Born`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (byBorn holding' lowered plain realizer solver)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum

/-- **The chance of a verdict is the chance by Born's rule**, for each circuit that `WholeSolvers` names, beside `H` and its private oracles on tables that are drawn whole. -/
def SolverBorn : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 _ _ _ M => ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P Prop) (e : ℕ) i,
  (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let L := (holding' (stackedLaw ν)).comp ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last)); let E := (World.romWith L.ν).env
  Tabled E (fun _ => true) ∧ ∀ T : Mixture E fun _ => true, Pr (wholeCircuit n Qr C U j ν 𝒜 M J Prop pre last i) = byBorn T ((stacked n Qr C 𝒜).through L) i

end Glaze.Game.At228.Quantum
