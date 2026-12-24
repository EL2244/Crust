import MoulinUnaided.Proof.Whole.Kem.NetLawful
import MoulinUnaided.Whole.Pairwise.KemHosts
import MoulinUnaided.Whole.Parts.Family
open Common.Hop MoulinUnaided.Layout MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (started)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed pinned)
open Moulin.Proof.Called.Net (reread lawful_idle fix typing)
variable {G : Box.Setup} {α : Type} (s : Committees.Split G)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem pinned_eq {G : Moulin.Engine.Setup} {N : Hosts G} {I Q : Type} {R : Q → Type} (τ : Tab Ans)
    (Λ : Layer I R α (Public N) Ans Bool) (p) : let Γ := started (closed (pinned Λ τ)) p
    (∀ x s, raise (Γ.host x s) = (Λ.host x s).via (fix τ)) ∧ ∀ a s, raise (Γ.last a s) = (Λ.last a s).via (fix τ) :=
  ⟨fun _ _ => (raise_lower _).trans (congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl)),
    fun _ _ => (raise_lower _).trans (congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl))⟩
theorem flagged {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (rd : (z : Z) → Prog Z' V' (V z))
    (q : Prog (Empty ⊕ Z) (Two Nothing V) Bool) {c : Prop} {_ : Decidable c} (h : c) (T) :
    lazy ν ((raise ((· || decide c) <$> q)).via rd) T true = 1 := by
  simp only [raise_map, Hop.via_map, lazy_map, h, decide_true, Bool.or_true, map_true, indB, if_true]
  exact avg_const _ _
end MoulinUnaided.Whole.Setting
