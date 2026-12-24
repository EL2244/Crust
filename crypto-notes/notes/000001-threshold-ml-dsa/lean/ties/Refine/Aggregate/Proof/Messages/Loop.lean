import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result ControlFlow

theorem range_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (Inv : ℕ → σ → Prop) (post : β → Prop)
    (step : ∀ (i : Usize) it it' s, i.val < e.val → Inv i.val s →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ Inv (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (last : ∀ it it' s k, e.val ≤ k → Inv k s →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (a : Usize) (s : σ) (h : Inv a.val s) : loop body (⟨a, e⟩, s) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun q => e.val - q.1.start.val) (fun q => q.1.«end» = e ∧ Inv q.1.start.val q.2)
  · rintro ⟨it, s⟩ ⟨h1, h3⟩
    simp only at h1 h3
    by_cases hlt : it.start.val < it.«end».val
    · obtain ⟨⟨o, it'⟩, e1, e2, e3, e4⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      subst e2
      refine WP.spec_mono (step it.start it it' s (by rw [← h1]; exact hlt) h3 e1) ?_
      rintro r (⟨s', rfl, h4⟩ | ⟨y, rfl, h4⟩)
      · rw [h1] at hlt
        exact ⟨⟨by rw [e4, h1], by simp only; rw [e3]; exact h4⟩, by simp only; omega⟩
      · exact h4
    · obtain ⟨⟨o, it'⟩, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by scalar_tac))
      have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
      subst e3
      refine WP.spec_mono (last it it' s _ (by rw [h1] at hlt; omega) h3 e1) ?_
      rintro r ⟨y, rfl, h4⟩
      exact h4
  · exact ⟨rfl, h⟩

theorem range_scan {β : Type}
    (body : core.ops.range.Range Usize → Result (ControlFlow (core.ops.range.Range Usize) β))
    (e : Usize) (Inv : ℕ → Prop) (post : β → Prop)
    (step : ∀ (i : Usize) it it', i.val < e.val → Inv i.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body it ⦃ r => (r = cont it' ∧ Inv (i.val + 1)) ∨ ∃ y, r = done y ∧ post y ⦄)
    (last : ∀ it it' k, e.val ≤ k → Inv k →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body it ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (a : Usize) (h : Inv a.val) : loop body ⟨a, e⟩ ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun q => e.val - q.start.val) (fun q => q.«end» = e ∧ Inv q.start.val)
  · rintro it ⟨h1, h3⟩
    by_cases hlt : it.start.val < it.«end».val
    · obtain ⟨⟨o, it'⟩, e1, e2, e3, e4⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      subst e2
      refine WP.spec_mono (step it.start it it' (by rw [← h1]; exact hlt) h3 e1) ?_
      rintro r (⟨rfl, h4⟩ | ⟨y, rfl, h4⟩)
      · rw [h1] at hlt
        exact ⟨⟨by rw [e4, h1], by rw [e3]; exact h4⟩, by omega⟩
      · exact h4
    · obtain ⟨⟨o, it'⟩, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by scalar_tac))
      have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
      subst e3
      refine WP.spec_mono (last it it' _ (by rw [h1] at hlt; omega) h3 e1) ?_
      rintro r ⟨y, rfl, h4⟩
      exact h4
  · exact ⟨rfl, h⟩

end Refine.Aggregate.Messages
