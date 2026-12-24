import Aeneas
namespace Refine.MoulinMajorityFull.Early
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
variable {ty : UScalarTy} {σ β : Type}

def Steps (S : core.iter.range.Step (UScalar ty)) : Prop := ∀ it : core.ops.range.Range (UScalar ty),
  core.iter.range.IteratorRange.next S it ⦃ (o : Option (UScalar ty)) (it' : core.ops.range.Range (UScalar ty)) =>
    (if it.start.val < it.end.val then o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧
      it'.end = it.end ⦄
theorem stepsSize : Steps core.iter.range.StepUsize := core.iter.range.IteratorRange.next_Usize_spec
theorem steps8 : Steps core.iter.range.StepU8 := core.iter.range.IteratorRange.next_U8_spec

theorem span_loop {S} (hS : Steps S) (body : core.ops.range.Range (UScalar ty) × σ → Result (ControlFlow (core.ops.range.Range (UScalar ty) × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (a b : UScalar ty) (s : σ) (h0 : I a.val s)
    (hs : ∀ (i : UScalar ty) it it' s, a.val ≤ i.val → i.val < b.val → core.iter.range.IteratorRange.next S it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next S it = ok (none, it') → I (max a.val b.val) s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val) (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧
    x.1.start.val ≤ max a.val b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, le_max_left .., h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (hS it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show max a.val b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
theorem span_scan {S} (hS : Steps S) (body : core.ops.range.Range (UScalar ty) → Result (ControlFlow (core.ops.range.Range (UScalar ty)) β))
    (I : ℕ → Prop) (post : β → Prop) (a b : UScalar ty) (h0 : I a.val)
    (hs : ∀ (i : UScalar ty) it it', a.val ≤ i.val → i.val < b.val → core.iter.range.IteratorRange.next S it = ok (some i, it') →
      I i.val → body it ⦃ r => (r = cont it' ∧ I (i.val + 1)) ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it', core.iter.range.IteratorRange.next S it = ok (none, it') → I (max a.val b.val) →
      body it ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body ⟨a, b⟩ ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val) (fun x => x.end = b ∧ a.val ≤ x.start.val ∧
    x.start.val ≤ max a.val b.val ∧ I x.start.val) _ _ _ ?_ ⟨rfl, le_rfl, le_max_left .., h0⟩
  rintro it ⟨h1, h2, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (hS it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' h2 ‹_› e h4) ?_
    rintro _ (⟨rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by omega, by omega, e1 ▸ h⟩, by omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' e (by rwa [show max a.val b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
end Refine.MoulinMajorityFull.Early
