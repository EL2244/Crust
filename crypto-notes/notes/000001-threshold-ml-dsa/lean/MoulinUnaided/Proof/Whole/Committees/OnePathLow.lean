import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPath
open Common
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
variable {Z Z' Q β σ σ' : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {O : (z : Z) → V z} {O' : (z : Z') → V' z}
  {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → σ' → Prog Z' V' (R x × σ')}
theorem Under.beside {L : σ → σ' → Prop} (e : ∀ x s s' r s₁, L s s' → Walk O (h x s) (r, s₁) → ∃ s₁', Walk O' (h' x s') (r, s₁') ∧ L s₁ s₁')
    {p : Prog Q R β} {s s' a s₁} (l : L s s') (w : Under O h p s a s₁) : ∃ s₁', Under O' h' p s' a s₁' ∧ L s₁ s₁' := by
  induction p generalizing s s' with
  | ret b => cases w; exact ⟨s', .ret _, l⟩
  | draw q g ih => cases w with | draw x hx w => exact (ih x l w).imp fun _ y => ⟨.draw x hx y.1, y.2⟩
  | ask x g ih =>
    obtain ⟨r, h1, h2⟩ := Walk.split (p := h x s) w
    obtain ⟨t, h3, l'⟩ := e x s s' r.1 r.2 l h1
    exact (ih r.1 l' h2).imp fun _ y => ⟨Walk.bind h3 y.1, y.2⟩
theorem Under.back {F : σ → Prop} (e : ∀ x s r s₁, Walk O (h x s) (r, s₁) → F s₁ → F s) {p : Prog Q R β} {s a s₁}
    (w : Under O h p s a s₁) (f : F s₁) : F s := by
  induction p generalizing s with
  | ret b => cases w; exact f
  | draw q g ih => cases w with | draw x hx w => exact ih x w
  | ask x g ih =>
    obtain ⟨r, h1, h2⟩ := Walk.split (p := h x s) w
    exact e x s r.1 r.2 h1 (ih r.1 h2)
theorem to_raise {W : Z → Type} {O : (y : Empty ⊕ Z) → Two Nothing W y} {p : Prog (Empty ⊕ Z) (Two Nothing W) β}
    {a} (h : Walk O p a) : Walk (fun z => O (.inr z)) (Hop.raise p) a :=
  Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := fun z => O (.inr z)) z) h
end MoulinUnaided.Engine.Witness.Walk
