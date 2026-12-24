import Refine.Aggregate.Proof.Load.Sort
namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow

def Turn {I σ β : Type} (it : I) (inv : σ → Prop) (post : β → Prop) : ControlFlow (I × σ) β → Prop
  | cont x => x.1 = it ∧ inv x.2
  | done y => post y
@[simp] theorem turn_cont {I σ β : Type} (it it' : I) (inv : σ → Prop) (post : β → Prop) (s : σ) :
    Turn it inv post (cont (it', s)) ↔ it' = it ∧ inv s := Iff.rfl
@[simp] theorem turn_done {I σ β : Type} (it : I) (inv : σ → Prop) (post : β → Prop) (y : β) :
    Turn it inv post (done y) ↔ post y := Iff.rfl

theorem done_spec {I σ β : Type} {it : I} {inv : σ → Prop} {post : β → Prop} {y : β} (h : post y) :
    (ok (done y) : Result (ControlFlow (I × σ) β)) ⦃ Turn it inv post ⦄ := (spec_ok _).2 h

theorem range_loop_gen {ty : UScalarTy} {σ β : Type}
    (next : core.ops.range.Range (UScalar ty) → Result (Option (UScalar ty) × core.ops.range.Range (UScalar ty)))
    (hs : ∀ it, it.start.val < it.end.val → next it ⦃ o it' => o = some it.start ∧ it'.start.val = it.start.val + 1 ∧
      it'.end = it.end ⦄)
    (hn : ∀ it, it.start.val ≥ it.end.val → next it ⦃ o it' => o = none ∧ it' = it ⦄)
    (body : core.ops.range.Range (UScalar ty) × σ → Result (ControlFlow (core.ops.range.Range (UScalar ty) × σ) β))
    (Inv : ℕ → σ → Prop) (post : β → Prop) (a b : UScalar ty) (st : σ) (h0 : Inv a.val st)
    (step : ∀ it it' st i, next it = ok (some i, it') → a.val ≤ i.val → i.val < b.val → Inv i.val st →
      body (it, st) ⦃ Turn it' (Inv (i.val + 1)) post ⦄)
    (last : ∀ it st, next it = ok (none, it) → Inv (max a.val b.val) st →
      body (it, st) ⦃ Turn it (fun _ => False) post ⦄) :
    loop body (⟨a, b⟩, st) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ max a.val b.val ∧ Inv x.1.start.val x.2)
    post body _ ?_ ⟨rfl, le_rfl, le_max_left _ _, h0⟩
  rintro ⟨it, st⟩ ⟨he, h1, h2, hI⟩
  dsimp only at he h1 h2 hI
  by_cases hlt : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (hs it hlt)
    refine spec_mono (step it it' st _ e h1 (he ▸ hlt) hI) ?_
    rintro (⟨it2, st'⟩ | y) h
    · obtain ⟨rfl, h⟩ := h
      dsimp only at e1 e2 h ⊢
      refine ⟨⟨e2.trans he, by omega, ?_, e1 ▸ h⟩, ?_⟩
      · rw [he] at hlt; omega
      · rw [he] at hlt; omega
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (hn it (by omega))
    have : it'.start.val = max a.val b.val := by rw [he] at hlt; omega
    refine spec_mono (last it' st e (this ▸ hI)) ?_
    rintro (⟨it2, st'⟩ | y) h
    · exact h.2.elim
    · exact h

abbrev nextU := core.iter.range.IteratorRange.next core.iter.range.StepUsize
abbrev next64 := core.iter.range.IteratorRange.next core.iter.range.StepU64

theorem range_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (Inv : ℕ → σ → Prop) (post : β → Prop) (a b : Usize) (st : σ) (h0 : Inv a.val st)
    (step : ∀ it it' st i, nextU it = ok (some i, it') → a.val ≤ i.val → i.val < b.val → Inv i.val st →
      body (it, st) ⦃ Turn it' (Inv (i.val + 1)) post ⦄)
    (last : ∀ it st, nextU it = ok (none, it) → Inv (max a.val b.val) st →
      body (it, st) ⦃ Turn it (fun _ => False) post ⦄) :
    loop body (⟨a, b⟩, st) ⦃ post ⦄ :=
  range_loop_gen nextU core.iter.range.IteratorRange.next_Usize_some_spec
    core.iter.range.IteratorRange.next_Usize_none_spec body Inv post a b st h0 step last

theorem range_loop64 {σ β : Type}
    (body : core.ops.range.Range U64 × σ → Result (ControlFlow (core.ops.range.Range U64 × σ) β))
    (Inv : ℕ → σ → Prop) (post : β → Prop) (a b : U64) (st : σ) (h0 : Inv a.val st)
    (step : ∀ it it' st i, next64 it = ok (some i, it') → a.val ≤ i.val → i.val < b.val → Inv i.val st →
      body (it, st) ⦃ Turn it' (Inv (i.val + 1)) post ⦄)
    (last : ∀ it st, next64 it = ok (none, it) → Inv (max a.val b.val) st →
      body (it, st) ⦃ Turn it (fun _ => False) post ⦄) :
    loop body (⟨a, b⟩, st) ⦃ post ⦄ :=
  range_loop_gen next64 core.iter.range.IteratorRange.next_U64_some_spec
    core.iter.range.IteratorRange.next_U64_none_spec body Inv post a b st h0 step last

end Refine.Aggregate.Load
