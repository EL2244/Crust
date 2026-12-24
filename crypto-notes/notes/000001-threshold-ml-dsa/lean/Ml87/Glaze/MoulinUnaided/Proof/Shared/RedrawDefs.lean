import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunBase
-- A copy of `MoulinUnaided.Proof.Shared.RedrawDefs`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G}
variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (π : Moulin.Engine.Task G → Trapdoor G) (i : ℕ) (u : Secrets)
abbrev mode (b : Bool) : Mode F := hybrid ρ S π i (some (veil u)) b
def Listed (w : World G) (st : Tossed G) : Prop := st.length = w.fours.length ∧ ∀ d g, w.fours.lookup d = some g →
  ∃ v, (d.1.to.getD 0, v, g) ∈ st ∧ v none = w.points ρ (S d.1) d none ∧ ∀ j ∈ d.1.new \ G.C, v (some j) = w.holds d j
variable (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G)
def step (b : Bool) : Step (Move.Reply (F := F)) (World G × U.σ) := fun x y =>
  (lawMove H U ρ S (mode ρ S π i u b) x y.1 y.2).map fun r => (r.1.1, r.1.2, r.2)
def Inv (y : World G × U.σ) : Prop := Reach ρ S (mode (F := F) ρ S π i u false) y.1 ∧ Listed ρ S y.1 (base y.2)
def anew (y : World G × U.σ) (u : Secrets) : PMF Secrets :=
  given prior (y.1.runs[i]?.elim (fun _ => True) fun a => (past ρ (S a.dg.1) y.1 a).Agrees u)
def land : (x : Move F) → World G × U.σ → Secrets → PMF (x.Reply × World G × U.σ)
  | .pass _ v, y, u =>
    (enters H U v (y.1.runs[i]?.bind fun a => entry (past ρ (S a.dg.1) y.1 a) (a.kept.bind (·.out)) u) y.2).map
      fun r => (r.1, if r.1.isSome then { y.1 with passed := i :: y.1.passed } else y.1, r.2)
  | x, y, u => step ρ S π i u H U false x y
end MoulinUnaided.Engine.Shared.Redraw
