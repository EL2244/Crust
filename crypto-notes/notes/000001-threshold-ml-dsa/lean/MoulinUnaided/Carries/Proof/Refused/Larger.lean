import MoulinUnaided.Carries.Statement.Larger
import MoulinUnaided.Refused.Active.Proof
import MoulinUnaided.Refused.Engine.Mono
noncomputable section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem real_mono_underC {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} (K : Moulin.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ) (pre : Unit → Moulin.Engine.M β) (post accept A) :
    Game.chance (K.underC ρ pre post accept) A ≤ Game.chance (Moulin.Engine.After.underC { K with last := l } ρ pre post accept) A := by
  have e : Moulin.Engine.After.around { K with last := l } = K.around := funext fun x => by cases x <;> rfl
  rw [Hop.chance_law _ _ rfl, Hop.chance_law _ _ rfl]
  refine Paired.laws (p := Game.play (K.underC ρ pre post accept) A)
    (p' := Game.play (Moulin.Engine.After.underC { K with last := l } ρ pre post accept) A) ?_ K.ν rfl rfl
  simp only [Game.play, Hop.play, Moulin.Engine.After.underC, (Hop.plays.1 _ _ _).1, e]
  exact .right _ fun _ => .right _ fun _ => (h _ _).map fun a b t => by
    simp only [Bool.and_eq_true]; exact And.imp_left t
theorem real_monoC {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} (K : Moulin.Engine.After F α) {l : α → K.σ → Prog K.Z K.V Bool}
    (h : ∀ a w, Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ A) :
    (K.realC ρ).chance A ≤ (Moulin.Engine.After.realC { K with last := l } ρ).chance A := real_mono_underC K h ρ _ _ _ A
theorem largerC : Carries.Larger := ⟨(by
    intro Z C R Q n A; unfold Joined.forgeryC Joined.Refused.forgeryC
    exact real_monoC _ (fun _ _ => decided (unanswered_paired _ _ _ _)) _ _),
  (by
    intro G Q Z C R n A; unfold Joined.Many.forgeryC Joined.Many.Refused.forgeryC
    exact real_monoC _ (fun _ _ => decided (unanswered_paired _ _ _ _)) _ _),
  (by
    intro Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A; unfold Active.forgeryC Active.Refused.forgeryC Active.chanceC Active.gameC
    exact Crossed.chance_mono _ _ _ _ ((readGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _) _)⟩
end MoulinUnaided
