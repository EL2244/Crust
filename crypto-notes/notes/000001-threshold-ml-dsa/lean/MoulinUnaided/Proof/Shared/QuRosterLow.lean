import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Proof.Whole.Coins.FigureWitBase
import MoulinUnaided.Proof.Whole.Coins.RealOnly
import MoulinUnaided.Whole.Coins.Setting
import MoulinUnaided.Whole.Digest.Codes
import MoulinUnaided.Whole.Pairwise.Hosts
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.Draws.Quit MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Quit
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open _root_.Common (Layer Nothing odds)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Joint (via_leaves)
set_option exponentiation.threshold 600
theorem any_false {X Q : Type} {R : Q → Type} {p : X → Prog Q R Bool} (h : ∀ x, Leaves (· = false) (p x)) (l : List X) :
    Leaves (· = false) (l.anyM p) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact leaves_bind (h x) fun _ e => by subst e; exact ih
section
variable {E : Moulin.Engine.Setup} {T : Kinds} {I Q₀ Q' α β : Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {N : OnHosts.Hosts E}
  {Λ : Layer I R₀ α (Public N) Nothing Bool} {ok : Q' → Prop}
theorem only_inside {P : β → Prop} {p} (h : Leaves P p) : Only (Draws.Quit.beside ok) P (OnHosts.inside (T := T) (R' := R') Λ p) :=
  (Only.of_leaves (via_leaves h _)).via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem atop_last {p} {b : Bool} (h : Leaves (· = false) p) (e : b = false) :
    Only (Draws.Quit.beside ok) (· = false) ((· || b) <$> OnHosts.inside (T := T) (R' := R') Λ p) :=
  (only_inside h).map fun _ e' => by rw [e', e]; rfl
end
section
variable {E : Moulin.Engine.Setup} {It Pad Share Long P ι : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] (A : P → DigestLayer.Codes E It Pad Share Long) (f)
  {D : Hop.Caller fun y : ι × P × DigestLayer.OnHosts.In E It Pad Share Long => y.2.2.Val}
theorem silent (h : Only (fun _ => False) (· = false) (D ())) : prf f (coded A D) = 0 ∧ coll A D = 0 := by
  have c (i) : Leaves (· = false) (coded A D i) := via_leaves h.leaves _
  have e {σ Q : Type} {R : Q → Type} (g) : Leaves (·.2 = ([] : List σ)) ((D ()).serve (R' := R) g []) :=
    ((h.serve (ok' := fun _ => True) (Inv := (· = [])) (fun _ _ h => h.elim) rfl).mono (fun _ h => h) fun _ h => h.2).leaves
  refine ⟨?_, odds_zero (leaves_bind (P := (· = [])) (leaves_bind (Moulin.Proof.Chain.leaves_served (P := (· = []))
    (via_leaves (leaves_bind (e _) fun _ e => ?_) _) _ _) fun _ e => e) fun _ e => ?_)⟩
  · rw [prf, chance_zero (keying ι f true) c fun _ => rfl, chance_zero (keying ι f false) c fun _ => rfl, sub_self, abs_zero]
  · exact e
  · show decide _ = false
    rw [e]; simp
end
end MoulinUnaided.Whole.Committees.Quit
