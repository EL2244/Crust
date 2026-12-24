import Glaze.Game.Proof.Honest.PoolRun
import Glaze.Game.Quantum.At228.Proof.Honest.Correct
import Glaze.Game.Proof.Honest.Marked
/-! # The honest run over the argument: a flag for openings that show nothing -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (step)
end Glaze.Game.At228.Run
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## The coordinator with a flag -/
/-- The opening shows no position, since the work ran out. -/
def Bare (o : Opening) : Prop := ∀ p, o.proof.shown p = none
abbrev Openings (Γ : Setting) := Party Γ.ρ → Option Opening
/-- `opened`, with a flag that is set once an opening shows nothing. -/
def marked (x : Act (scheme₂ Γ)) (m : Openings Γ × Prop) : Prog (Act (scheme₃ Γ)) Act.Ans (x.Ans × Openings Γ × Prop) :=
  (fun r => (r.1, r.2, m.2 ∨ ∃ i, ∃ o ∈ r.2 i, Bare o)) <$> opened x m.1
def lead₃ (J : Job Γ) (pub : Public × Pair) (last : Party Γ.ρ) : Prog (Act (scheme₃ Γ)) Act.Ans (Option Sig × Prop) :=
  (fun r => (r.1, r.2.2)) <$> (J.lead₂ (step := step₂) pub last).run.serve marked (fun _ => none, False)
def laws₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Hashes₃ Γ y)
  | .inl _ => Common.unif Out | .inr (.inl (.inl z)) => z.law | .inr (.inl (.inr z)) => z.law | .inr (.inr z) => z.law

end Glaze.Game.At228.Run
