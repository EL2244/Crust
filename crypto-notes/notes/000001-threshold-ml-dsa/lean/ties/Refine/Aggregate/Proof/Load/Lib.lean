import Refine.Aggregate.Proof.Table.Loop

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP

def OkThen {α ε : Type} (r : core.result.Result α ε) (P : α → Prop) : Prop := ∀ x, r = .Ok x → P x

@[simp] theorem okThen_ok {α ε : Type} (x : α) (P : α → Prop) : OkThen (.Ok x : core.result.Result α ε) P ↔ P x :=
  ⟨fun h => h x rfl, fun h _ e => by cases e; exact h⟩
@[simp] theorem okThen_err {α ε : Type} (e : ε) (P : α → Prop) : OkThen (.Err e : core.result.Result α ε) P :=
  fun _ h => by cases h

@[simp] theorem branch_ok {α ε : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
@[simp] theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
@[simp] theorem residual_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
  refine Nat.mod_eq_of_lt (this.trans_le (Nat.pow_le_pow_right (by omega) ?_))
  cases System.Platform.numBits_eq <;> simp [*]
theorem castUsize (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem small_bits {k : ℕ} (h : k < 32) : k < System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

theorem exit_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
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
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem exit_loop64 {σ β : Type}
    (body : core.ops.range.Range U64 × σ → Result (ControlFlow (core.ops.range.Range U64 × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range U64) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : U64) it it' s, i.val < n →
      core.iter.range.IteratorRange.next core.iter.range.StepU64 it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepU64 it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_U64_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_U64_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

end Refine.Aggregate.Load
