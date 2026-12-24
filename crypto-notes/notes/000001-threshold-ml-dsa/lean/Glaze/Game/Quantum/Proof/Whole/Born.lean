import Glaze.Game.Quantum.Statement.Born
import Glaze.Game.Quantum.Proof.Whole.Limits
import Quantum.Proof.RangeGameRule
/-! # The layers joined: Born's rule for the solvers -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum

theorem pr_within {J Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (T : Mixture (World.romWith ν).env fun _ => true)
    (B : Attacker J (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop) {q d c : ℕ}
    (w : B.Within (fun _ => true) (fun f => Law.Plain (fun _ => true) f 2 ∧ Law.Calls Sum.isLeft f 1) q d c) (i : J) :
    Pr (aside ν (B.shadow i)) = byBorn T B i :=
  Sessions.pr_beside T (c := fun _ => false) (k := 2) (h := 0) ⟨w.1.1, fun x => Range.caps_ok (fun _ hf => hf.1) (w.1.2 x)⟩ i
theorem solverBorn : SolverBorn := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit tame sub cnt J pre last e i he L E
  refine ⟨_root_.Quantum.Lifting.advantages.2.1 _ _ _ _, fun T => ?_⟩
  have w := (wholeSolvers Γ n Qr C U j Z V ν 𝒜 q d h M fit tame sub cnt J Prop pre last e he).2.1
  unfold wholeCircuit
  exact pr_within T ((stacked n Qr C 𝒜).through L) w i
end Glaze.Game.Quantum.Whole
