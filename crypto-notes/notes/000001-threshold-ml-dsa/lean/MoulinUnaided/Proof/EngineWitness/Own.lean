import MoulinUnaided.Proof.EngineWitness.OwnLines
import MoulinUnaided.Proof.EngineWitness.OwnRange
import MoulinUnaided.Proof.EngineWitness.OwnShape
import MoulinUnaided.Proof.EngineWitness.OwnThird
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Mine

theorem two_le_T {G : Setup} {D : Scene G} (hG : G.Ok) (ht : D.t.Ok) : 2 ≤ D.T := by
  obtain ⟨h1, h2⟩ := ht
  unfold Scene.T Task.old
  unfold Task.to at h1
  cases hk : D.t.kind <;> simp only [hk] at h1 h2 ⊢
  · exact (hG.2 _).2.1.trans (h1 _ rfl)
  · exact (hG.2 _).2.1.trans h2.2.1
  · exact (hG.2 _).2.1.trans h2.2.1
theorem ownR : OwnR := fun _ _ _ _ c hG ht hr _ h =>
  ⟨shaped h hr (In_gamma c), item1 h, item2 h, item3 h (two_le_T hG ht), item4 h,
    fun i hi => read_eq h (i := 0) (s := .ph i) ⟨rfl, hi⟩, fun _ hp => hm_cell h (two_le_T hG ht) hp, lines h, lk_eq h⟩
theorem own : Own := fun G D j τ c p hG ht hr hj hτ =>
  have h := ownR G D j _ c hG ht hr hj ((rangedOf G j τ hτ).toSized.padded p)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
end MoulinUnaided.Engine.Witness
