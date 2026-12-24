import Common.Threshold.Refused.Proof.Paired
import MoulinUnaided.Statement.KeysFirst
import MoulinUnaided.Statement.MadeKeys
import MoulinUnaided.Statement.WireKeys
import MoulinUnaided.Proof.Joined.Drawn
/-! # The games on the engine and on made keys grow with their goals -/
noncomputable section
namespace MoulinUnaided
set_option linter.unusedSectionVars false
open Classical Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem real_mono_under {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} (K : Moulin.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ) (pre : Unit → Moulin.Engine.M β) (post accept A) :
    Game.chance (K.under ρ pre post accept) A ≤ Game.chance (Moulin.Engine.After.under { K with last := l } ρ pre post accept) A := by
  have e : Moulin.Engine.After.around { K with last := l } = K.around := funext fun x => by cases x <;> rfl
  rw [Hop.chance_law _ _ rfl, Hop.chance_law _ _ rfl]
  refine Paired.laws (p := Game.play (K.under ρ pre post accept) A)
    (p' := Game.play (Moulin.Engine.After.under { K with last := l } ρ pre post accept) A) ?_ K.ν rfl rfl
  simp only [Game.play, Hop.play, Moulin.Engine.After.under, (Hop.plays.1 _ _ _).1, e]
  exact .right _ fun _ => .right _ fun _ => (h _ _).map fun a b t => by
    simp only [Bool.and_eq_true]; exact And.imp_left t
theorem real_mono {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} (K : Moulin.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ A) :
    (K.real ρ).chance A ≤ (Moulin.Engine.After.real { K with last := l } ρ).chance A := real_mono_under K h ρ _ _ _ A
section
variable {τ : Types} {O X α : Type} {RO : O → Type} {RX : X → Type}
theorem beside_paired {S : Scheme τ O RO} (M : Model S) (C) {win win' : Goal S α} (h : ∀ a g, Paired (· → ·) (win a g) (win' a g))
    (A : _ → Prog (Move S ⊕ X) (Two Move.Reply RX) α) : Paired (· → ·) (MadeKeys.beside M C win A) (MadeKeys.beside M C win' A) :=
  .right _ fun (_, _, _) => .right _ fun (_, _) => (h _ _).via _
end
section
variable {O Z K X Y K₀ : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup K] [Inhabited Y]
theorem KeyChain.chance_mono {π : KeyChain.Plan} (party F₀) (F : K → X ⊕ π.Lab → Y × K) {D D' : KeyChain.Reader π κ σ O RO Z K X Y}
    (h : Paired (· → ·) D D') (E) : KeyChain.chance party F₀ F D E ≤ KeyChain.chance party F₀ F D' E :=
  (realKeys_paired _ fun _ => (h.gated _ _ fun s : KeyChain.Kept π σ X => ¬ s.lost).via _).pr _
theorem Crossed.chance_mono {π : KeyChain.Plan} (party F₀) (F : K → X ⊕ π.Lab → Y × K) (hashed) {D D' : Crossed.Reader π κ σ O RO Z K Y}
    (h : Paired (· → ·) D D') (E) : Crossed.chance party F₀ F hashed D E ≤ Crossed.chance party F₀ F hashed D' E :=
  Paired.pr (.right _ fun (_, _) => (h.gated _ _ fun s : _ × Prop => ¬ s.2).via _) _
theorem KeysFirst.chance_mono {Z' : Type} {P : KeysFirst.Plans (KeysFirst.Publics κ σ)} (tag : _ → Z → Z') (party F₀) (F : K → X ⊕ P.Lab → Y × K) (hashed)
    {D D' : ∀ e, Crossed.Reader (P.at e) κ σ O RO Z K Y} (h : ∀ e, Paired (· → ·) (D e) (D' e)) (E) :
    KeysFirst.chance tag party F₀ F hashed D E ≤ KeysFirst.chance tag party F₀ F hashed D' E :=
  Paired.pr (.right _ fun _ => ((h _).gated _ _ fun s : _ × Prop => ¬ s.2).via _) _
end
end MoulinUnaided
