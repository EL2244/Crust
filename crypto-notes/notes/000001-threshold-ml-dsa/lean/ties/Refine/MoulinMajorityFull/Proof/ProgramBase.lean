import Refine.MoulinMajorityFull.Proof.StreamXof
noncomputable section
namespace Refine.MoulinMajorityFull.Loop
open Aeneas Aeneas.Std Aeneas.Std.WP Result

abbrev next := core.iter.range.IteratorRange.next core.iter.range.StepUsize
theorem range_exit {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ i it s, n ≤ i → next it = ok (none, it) → I i s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3⟩
  dsimp only at h1 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ _ s (by omega) e h3) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
theorem range_loop {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, next it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ :=
  range_exit body n (fun i s => i ≤ n ∧ I i s) post it s hn ⟨hle, h0⟩
    (fun i it it' s hi e h => spec_mono (hs i it it' s hi e h.2) fun _ ⟨s', e', h'⟩ => .inl ⟨s', e', hi, h'⟩)
    fun _ it s hi e h => hd it s e (le_antisymm h.1 hi ▸ h.2)
end Refine.MoulinMajorityFull.Loop
