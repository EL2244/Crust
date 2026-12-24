import Refine.Seed.Proof.BatchTop.Carries

/-! # BatchTop: OnCode, from Seldom and CodeIsMachine -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Classical Common Refine.Seed.BatchTop

theorem on_code : OnCode := by
  intro α st G δ ok hδ 𝒜 q c D hc
  have R := seldom α st G δ ok hδ 𝒜 q c D hc
  set rep := fun (z : CDraws G) cs c => reply z (worldOf z cs) c
  have play : ∀ E : α → CDraws G → World G → Prop,
      cPlay 𝒜 E = (_root_.Seed.Tree.prob rep 𝒜 fun a z cs => E a z (worldOf z cs)).toReal := fun E =>
    _root_.Seed.Tree.chance_list _ _ _
  rw [play] at R ⊢
  refine le_trans (ENNReal.toReal_mono (_root_.Seed.Tree.prob_ne_top _ _ _)
    (_root_.Seed.Tree.prob_mono _ _ fun a z cs h => ?_)) R
  by_contra n
  obtain ⟨j, h1, h2⟩ := h
  have k := (code_is_machine st G ok z cs).2.1 (fun a => n (.inl a)) (fun a => n (.inr a)) j h1
  rcases h2 with ⟨r, h2, h3⟩ | ⟨h2, h3⟩
  · exact h3 (k.1 r h2)
  · exact h3 (k.2 h2)

end Refine.Seed.BatchTop.Proof
