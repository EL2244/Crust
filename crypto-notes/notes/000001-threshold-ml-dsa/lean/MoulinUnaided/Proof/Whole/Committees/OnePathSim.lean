import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Shared.LinkWitEngine
import MoulinUnaided.Proof.Whole.Kem.Plan
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common Common.ExpandA
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)

section
variable {Z Z₀ β : Type} {W : Z → Type} {W₀ : Z₀ → Type} (Ω : (y : Empty ⊕ Z₀ ⊕ Z) → Two Nothing (Two W₀ W) y)
def under : (y : Empty ⊕ Z) → Two Nothing W y | .inl e => e.elim | .inr z => Ω (.inr (.inr z))
variable {Ω}
theorem walk_right {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {a} : Walk Ω (right p) a ↔ Walk (under Ω) p a := by
  induction p with
  | ret b => exact ⟨fun h => by cases h; exact .ret _, fun h => by cases h; exact .ret _⟩
  | draw q k ih =>
    exact ⟨fun h => by cases h with | draw b hb h => exact .draw b hb ((ih b).1 h),
      fun h => by cases h with | draw b hb h => exact .draw b hb ((ih b).2 h)⟩
  | ask y k ih =>
    rcases y with e | y
    · exact e.elim
    · exact ⟨fun h => by cases h with | ask h => exact .ask ((ih _).1 h), fun h => by cases h with | ask h => exact .ask ((ih _).2 h)⟩
theorem eval_walk {g : (z : Z) → W z} {p : Prog Z W β} (n : NoDraw p) : Walk g p (eval g p) := by
  induction p with
  | ret b => exact .ret _
  | draw => exact n.elim
  | ask z k ih => exact .ask (ih _ (n _))
end
section
variable {I I' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {Γ : Game I' R' β'}
  {Ω : (y : Empty ⊕ L.Z ⊕ Γ.Z) → Two Nothing (Two L.V Γ.V) y} {x s s' a}
theorem comp_call {y f} (e : L.host x s = f <$> call (Sum.inl y)) : Walk Ω ((L.comp Γ).host x (s, s')) a ↔
    ∃ r, Walk (under Ω) (Γ.host y s') r ∧ a = ((f r.1).1, (f r.1).2, r.2) := by
  refine walk_map.trans ?_
  show (∃ b, Walk _ ((L.host x s).serve _ _) b ∧ _) ↔ _
  rw [e]
  refine ⟨fun ⟨b, w, e⟩ => ?_, fun ⟨r, w, e⟩ => ⟨_, (walk_right.2 w).bind (.ret _), e⟩⟩
  obtain ⟨r, w', u⟩ := Walk.split (p := right (Γ.host y s')) w
  cases u
  exact ⟨r, walk_right.1 w', e⟩
theorem comp_pure {b} (e : L.host x s = pure b) : Walk Ω ((L.comp Γ).host x (s, s')) a ↔ a = (b.1, b.2, s') := by
  refine walk_map.trans ?_
  show (∃ b, Walk _ ((L.host x s).serve _ _) b ∧ _) ↔ _
  rw [e]
  exact ⟨fun ⟨b, w, e⟩ => by cases w; exact e, fun e => ⟨_, .ret _, e⟩⟩
end

variable (t : Table)
abbrev Fixed {I Q β : Type} {R : Q → Type} (Γ : Game I R β) := (y : Empty ⊕ Γ.Z) → Two Nothing Γ.V y
def matrix (rho : Shared.Gauss.Key) : Mat := fun r c => intt (rej (t.2 (rho, r, c)))
end MoulinUnaided.Whole.Parts.Sizes.Path
