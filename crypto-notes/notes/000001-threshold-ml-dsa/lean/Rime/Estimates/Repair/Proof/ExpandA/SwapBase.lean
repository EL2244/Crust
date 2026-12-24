import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.ExpandA.SwapBase
import Rime.Estimates.Proof.Rest
import Rime.Estimates.Repair.Model.Protocol
noncomputable section
namespace Rime.Estimates.Repair.Wide.Swap
open Rime.Estimates.Wide Rime.Estimates.Wide.Swap
variable [Caps]
open Classical Function Shared.Games Common
variable {Z Z' Z₁ Z₂ G S α β σ : Type} {V : Z → Type} {V' : Z' → Type} {V₁ : Z₁ → Type} {RG : G → Type}

theorem via_via (r : (z : Z) → Prog Z' V' (V z)) (r' : (z : Z') → Prog Z₁ V₁ (V' z)) (p : Prog Z V α) :
    (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (via_bind r' (r z) _).trans (congrArg _ (funext ih))
export Rime.Estimates.Wide.Swap (via_call)

export Rime.Estimates.Wide.Swap (Sees Sees.bind Sees.each Sees.lazy Twin twins)

export Rime.Estimates.Wide.Swap (Even beneath outer aside_law outer_lift)
theorem outer_beneath (H : (x : G) → σ → PMF (RG x × σ)) (r : (z : Z) → Prog Z' V' (V z)) (q : Prog (G ⊕ Z) (Two RG V) α) (s : σ) :
    (q.via (beneath r)).serve (outer H) s = (q.serve (outer H) s).via r := by
  induction q generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg (Prog.draw (H g s)) (funext fun x => ih x.1 x.2)
    · refine (serve_seq _ _ _ s).trans ?_
      rw [beneath, outer_lift]
      exact (LawfulMonad.bind_assoc (r z) _ _).trans (congrArg (r z).bind (funext fun v => ih v s))
end Rime.Estimates.Repair.Wide.Swap
