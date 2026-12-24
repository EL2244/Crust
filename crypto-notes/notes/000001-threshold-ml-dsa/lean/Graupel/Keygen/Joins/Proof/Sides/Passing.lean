import Graupel.Keygen.Joins.Proof.Sides.Plan
import Graupel.Proof.Resharing.KeyVault
/-! # A layer that passes on further calls -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Function Common
open Common (Layer)
open Reshare.Keys (via_aside beneath closed_via)
variable {I I' Q Q' X β β' : Type} {R : Q → Type} {R' : Q' → Type}
theorem passing_via (S : Layer I R β I' R' β') (r : X → Common.Closed Key) (A : I → Prog (Q ⊕ X) (Two R fun _ => Key) β) (i : I') :
    ((passing S).run A i).via (fun | .inl x => call x | .inr y => closed (r y)) =
      S.run (fun j => (A j).via fun | .inl x => call x | .inr y => closed (r y)) i := by
  let ρ : (y : Q' ⊕ X) → Prog Q' R' (Two R' (fun _ => Key) y) := fun | .inl x => call x | .inr y => closed (r y)
  have back {γ : Type} (p : Prog (Q' ⊕ S.Z) (Two R' S.V) γ) : (p.via fun y => match y with
      | .inl y => (call (Sum.inl (Sum.inl y)) : Prog ((Q' ⊕ X) ⊕ S.Z) (Two (Two R' fun _ => Key) S.V) _) | .inr z => call (Sum.inr z)).via
        (beneath ρ) = p := by
    rw [via_via]
    refine (congrArg (Prog.via · p) (funext fun y => ?_)).trans (via_self p)
    cases y <;> rfl
  unfold Layer.run
  refine (via_aside ρ _).trans (congrArg (aside S.ν) ?_)
  rw [via_bind]
  refine (congrArg (· >>= _) (back _)).trans (bind_congr fun y => ?_)
  rw [via_bind, via_serve, serve_via]
  refine (congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_))).trans (bind_congr fun _ => back _)
  cases x with
  | inl x => exact (back _).trans (serve_call ..).symm
  | inr y =>
    have e : ∀ p : Common.Closed Key, (closed p : Prog Q R Key).serve S.host s = (·, s) <$> (closed p : Prog (Q' ⊕ S.Z) (Two R' S.V) Key) := by
      intro p
      induction p with
      | ret a => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
      | ask e => exact e.elim
    refine Eq.trans ?_ (e (r y)).symm
    exact (via_map ..).trans (congrArg _ ((via_call ..).trans (closed_via _ _)))
end Graupel.Reshare.Joins.Sides
