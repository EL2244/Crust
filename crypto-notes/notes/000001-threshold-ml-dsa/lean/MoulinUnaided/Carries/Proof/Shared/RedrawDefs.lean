import MoulinUnaided.Carries.Proof.Engine.RedrawRear
import MoulinUnaided.Carries.Proof.Shared.RunBase
import MoulinUnaided.Proof.Shared.RedrawDefs
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G}
variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (π : Moulin.Engine.Task G → Trapdoor G) (i : ℕ) (u : Secrets)
abbrev modeC (b : Bool) : Mode F := hybridC ρ S π i (some (veilC u)) b
variable (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G)
def stepC (b : Bool) : Step (Move.Reply (F := F)) (World G × U.σ) := fun x y =>
  (lawMoveC H U ρ S (modeC ρ S π i u b) x y.1 y.2).map fun r => (r.1.1, r.1.2, r.2)
def InvC (y : World G × U.σ) : Prop := ReachC ρ S (modeC (F := F) ρ S π i u false) y.1 ∧ Listed ρ S y.1 (base y.2)
def landC : (x : Move F) → World G × U.σ → Secrets → PMF (x.Reply × World G × U.σ)
  | .pass _ v, y, u =>
    (enters H U v (y.1.runs[i]?.bind fun a => entry (past ρ (S a.dg.1) y.1 a) (a.kept.bind (·.out)) u) y.2).map
      fun r => (r.1, if r.1.isSome then { y.1 with passed := i :: y.1.passed } else y.1, r.2)
  | x, y, u => stepC ρ S π i u H U false x y
end MoulinUnaided.Engine.Shared.Redraw
