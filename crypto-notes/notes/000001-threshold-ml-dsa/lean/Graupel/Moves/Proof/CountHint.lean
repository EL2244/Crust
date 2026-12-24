import Graupel.Moves.Proof.Plan
import Graupel.Adaptive.Keys.Proof.Counts
/-! # Across resharing under adaptive corruption: no layer passes more than 55 hints -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Common Graupel.Proof
open Graupel.Adaptive.After (leaves_through staged)

theorem leaves_staged {I I' Q Q' α α' C D Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {out : α → σ → α'} {lost} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)}
    {early choose move} {P : α' → Prop} (h : ∀ a s, P (out a s)) (u : P lost) (A i) :
    Leaves P ((staged (C := C) (D := D) ν host (fun a s => pure (out a s)) lost first early choose move).run A i) := by
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) ?_ i
  rintro f (_ | ⟨_ | _, _⟩) -; exacts [u, u, h f _]
attribute [local irreducible] Leaves in
theorem hinted : Hinted := fun S E L _ F A i => by
  have none : Key.Hinted none := nofun
  have few (f : Bytes × Sig) (g : Holding F) : Key.Hinted (if weight f.2.h ≤ 55 ∧ Fit g.log then some f else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h.1
    · cases hx
  have a (i) : Leaves Key.Hinted ((front F S).run A i) := leaves_staged few none A i
  have b (i) : Leaves Key.Hinted ((Wide.imitate L S F.base).run ((front F S).run A) i) := leaves_through (fun _ => id) none a i
  exact leaves_through (fun _ => id) none b i
end Graupel.Reshare.Moves
