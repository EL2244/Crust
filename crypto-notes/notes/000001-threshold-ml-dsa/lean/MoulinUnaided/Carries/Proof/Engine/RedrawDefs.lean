import Moulin.Proof.Engine.RedrawDefs
import MoulinUnaided.Carries.Proof.Engine.RedrawRear
import MoulinUnaided.Carries.Proof.Engine.RunInv
open Common Moulin.Base Moulin.Sampler
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G}

variable (ρ : Rules G) (s : Crs G) (π : Trapdoor G) (i : ℕ) (u u' : Secrets)
abbrev modeC (b : Bool) : Mode F := hybridC ρ s π i (some (veilC u)) b

variable (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ)
  (takes : Task G → U.σ → Prop)
def stepC (b : Bool) : Step (Move.Reply (F := F)) (World G × U.σ) := fun x y =>
  (lawMoveC H U ρ s (modeC ρ s π i u b) x y.1 y.2).map fun r => (r.1.1, r.1.2, r.2)
def InvC (y : World G × U.σ) : Prop := ReachC ρ s (modeC (F := F) ρ s π i u false) y.1 ∧ Listed ρ s y.1 (base y.2)
def landC : (x : Move F) → World G × U.σ → Secrets → PMF (x.Reply × World G × U.σ)
  | .pass _ v, y, u => (enters H U v (y.1.runs[i]?.bind fun a => entry (past ρ s y.1 a) (a.kept.bind (·.out)) u) y.2).map
      fun r => (r.1, if r.1.isSome then { y.1 with passed := i :: y.1.passed } else y.1, r.2)
  | x, y, u => stepC ρ s π i u H U false x y
end Moulin.Engine.Redraw
