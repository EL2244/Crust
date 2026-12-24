import Aeneas
namespace Refine.MoulinMajorityFull.Turns
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
end Refine.MoulinMajorityFull.Turns
