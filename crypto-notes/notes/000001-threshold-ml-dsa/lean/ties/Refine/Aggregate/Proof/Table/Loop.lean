import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Table.Lib
open aggregate_verify

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP

theorem range_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

@[step] theorem extend_words_spec (v : alloc.vec.Vec U64) (s : Slice U64)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec _ v s (fun _ => rfl) h

theorem wds_append (a b : List U64) : wds (a ++ b) = wds a ++ wds b := List.map_append
theorem wd_zero : wd 0#u64 = 0 := rfl
theorem wd_inj {x y : U64} : wd x = wd y ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq (congrArg Fin.val h), fun h => h ▸ rfl⟩

theorem check_eq (b : Bool) (what : base.Check) :
    base.check b what = ok (if b then .Ok () else .Err (.Check what)) := by
  cases b <;> simp [base.check]

end Refine.Aggregate.Table
