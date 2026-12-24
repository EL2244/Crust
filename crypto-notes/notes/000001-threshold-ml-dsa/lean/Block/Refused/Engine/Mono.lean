import Common.Threshold.Refused.Proof.Paired
import Block.Joined.Proof.Game.Drawn
/-! # The game on the engine grows with its goal -/
noncomputable section
namespace Block
open Classical Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem real_mono_under {G : MoulinBlock.Engine.Setup} {F : MoulinBlock.Engine.Face G} {α β : Type} (K : MoulinBlock.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ) (pre : Unit → MoulinBlock.Engine.M β) (post accept A) :
    Game.chance (K.under ρ pre post accept) A ≤ Game.chance (MoulinBlock.Engine.After.under { K with last := l } ρ pre post accept) A := by
  have e : MoulinBlock.Engine.After.around { K with last := l } = K.around := funext fun x => by cases x <;> rfl
  rw [Hop.chance_law _ _ rfl, Hop.chance_law _ _ rfl]
  refine Paired.laws (p := Game.play (K.under ρ pre post accept) A)
    (p' := Game.play (MoulinBlock.Engine.After.under { K with last := l } ρ pre post accept) A) ?_ K.ν rfl rfl
  simp only [Game.play, Hop.play, MoulinBlock.Engine.After.under, (Hop.plays.1 _ _ _).1, e]
  exact .right _ fun _ => .right _ fun _ => (h _ _).map fun a b t => by
    simp only [Bool.and_eq_true]; exact And.imp_left t
theorem real_mono {G : MoulinBlock.Engine.Setup} {F : MoulinBlock.Engine.Face G} {α : Type} (K : MoulinBlock.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ A) :
    (K.real ρ).chance A ≤ (MoulinBlock.Engine.After.real { K with last := l } ρ).chance A := real_mono_under K h ρ _ _ _ A
end Block
