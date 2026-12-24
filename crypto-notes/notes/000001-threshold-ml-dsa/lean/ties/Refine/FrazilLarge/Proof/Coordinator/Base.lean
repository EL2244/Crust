import Refine.FrazilLarge.Proof.Coordinator.Tools
import Refine.LargeEngine.Proof.Layout
/-! # Bounds, moves and entries -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable {c c' c'' : Coordinator} {b b' : Board}

theorem meets_eq (c : Coordinator) (γ : Digest) : coordinator.meets c.taken.deref γ = ok (decide ((board c).Took (bytes γ.val))) := by
  refine (spec_imp_exists (m := coordinator.meets c.taken.deref γ) (P := fun r => r = decide ((board c).Took (bytes γ.val))) ?_).elim fun _ h => h.2 ▸ h.1
  obtain ⟨s, es, hs⟩ := spec_imp_exists (show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
    γ ⟨8#usize⟩ ⦃ s => s.val = γ.val.take 8 ⦄ by step as ⟨s, hs⟩; simpa [List.slice] using hs)
  unfold coordinator.meets coordinator.meets_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ ∃ x ∈ c.taken.val.take k, bytes s.val <+: bytes x.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < c.taken.deref.val.length := by simpa using hi
    have hi' : i.val < c.taken.val.length := by simpa [deref_val] using hi
    simp only [coordinator.meets_loop.body, e, bind_tc_ok, uncurry_apply_pair, es, Frazil.Shelf.slice_index_eq _ i hi,
      Stock.begins_eq _ _ (show s.val.length ≤ 64 by simp [hs]), spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi', Bool.or_eq_true, hr]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, decide_eq_true_eq, deref_val]
  · intro it it' r e hr
    simp only [coordinator.meets_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [deref_val]), hs, bytes_take] at hr
    refine Bool.eq_iff_iff.2 (hr.trans (Iff.trans ?_ decide_eq_true_iff.symm))
    simp [Board.Took, board, digests]

/-- Room for what the batches, loads and the list in work may still add. -/
structure Room (b : Board) : Prop where
  owed : ∀ o ∈ b.owed, o.length + 11 * (b.seats.length + b.loads.length + b.work.isSome.toNat) + 44 * b.run.isSome.toNat ≤ 2 ^ 38
  attempts : b.attempts.length + 16 * b.run.isSome.toNat ≤ 2 ^ 38
  spent : ∀ x ∈ b.counts.spent, x + 16 * b.run.isSome.toNat ≤ 2 ^ 63 + 2 ^ 38
  lists : b.counts.lists < 2 ^ 63
theorem Small.room (h : Small b) : Room b := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at h1 h2
  have := Bool.toNat_le b.work.isSome
  have := Bool.toNat_le b.run.isSome
  exact ⟨fun o ho => by have := h3 o ho; omega, by omega, fun x hx => by have := h1.2 x hx; omega, by omega⟩
theorem Moved.refl (h : FitDesk c) : Moved c c (board c) := ⟨h, rfl, rfl, rfl, rfl, rfl⟩
theorem Moved.trans (h : Moved c c' b) (k : Moved c' c'' b') : Moved c c'' b' :=
  ⟨k.1, k.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1, k.2.2.2.2.2.trans h.2.2.2.2.2⟩
theorem Moved.board (h : Moved c c' b) : board c' = b := h.2.1
theorem Moved.group (h : Moved c c' b) : c'.group = c.group := h.2.2.1
theorem Gave.after {α β : Type} {ρ : α → β} {x : Move β} {r} (h : Moved c c' b) (k : Gave ρ c' x r) : Gave ρ c x r := ⟨k.1, h.trans k.2⟩
/-- A move that leaves room. -/
def Went (c c' : Coordinator) (b' : Board) : Prop := Moved c c' b' ∧ Room b'
theorem Went.room (h : Went c c' b) : Room (board c') := h.1.board ▸ h.2
theorem Went.after (h : Moved c c' b) (k : Went c' c'' b') : Went c c'' b' := ⟨h.trans k.1, k.2⟩
theorem FitDesk.listed (h : FitDesk c) : Listed c.group.profile := h.fixed.1.row
theorem FitDesk.owed_length (h : FitDesk c) : c.owed.val.length = c.group.profile.terms.n.val := by simpa [board] using h.fit.owed.1
theorem FitDesk.signers (h : FitDesk c) {t} (e : c.task = some t) :
    Rising c.group.profile.terms.n.val (nats t.1.val) ∧ t.1.val.length = c.group.profile.t.val := by
  simpa using h.fit.task (nats t.1.val, bytes t.2.val) (by simp [board, e])

/-! ## Entries -/
theorem entry_length (kind : ℕ) (x : view.Name) (rest : Bytes) : (entry kind (ident x) rest).length = 11 + rest.length := by
  simp [entry, nameBytes, ident]; omega
theorem entry_kind (kind : ℕ) (x : Ident) (rest : Bytes) : byteAt (entry kind x rest) 0 = kind % 256 := by simp [entry, byteAt, le_succ]
theorem Entered.append {a d : Bytes} (h : Entered a) (k : Entered d) : Entered (a ++ d) := by
  induction h with
  | nil => exact k
  | more e b h1 h2 _ ih => rw [List.append_assoc]; exact .more e _ h1 h2 ih
theorem Entered.one {e : Bytes} (h : e.length = if byteAt e 0 = 7 then 44 else 11) : Entered e := by
  have := Entered.more e [] (by rintro rfl; revert h; split <;> simp) h .nil
  rwa [List.append_nil] at this
theorem Entered.ahead {o : Bytes} (h : Entered o) (n : ℕ) : ahead n o ≤ o.length ∧ Entered (o.drop (ahead n o)) := by
  induction h generalizing n with
  | nil => cases n <;> simp [Desk.ahead, Entered.nil]
  | more e b h1 h2 h3 ih =>
    cases n with
    | zero => exact ⟨by simp [Desk.ahead], .more e b h1 h2 h3⟩
    | succ n =>
      have first : byteAt (e ++ b) 0 = byteAt e 0 := by cases e <;> simp_all [byteAt]
      simp only [Desk.ahead, List.append_eq_nil_iff, h1, false_and, if_false, first, ← h2, List.drop_left, List.length_append]
      exact ⟨Nat.add_le_add_left (ih n).1 _, by rw [← List.drop_drop, List.drop_left]; exact (ih n).2⟩
theorem ahead_nil (n : ℕ) : ahead n [] = 0 := by cases n <;> rfl
theorem no_parts (α : Type) : (Std.Array.empty α).to_slice.val = [] := by simp [Std.Array.empty]
theorem bare_entry (W : Words64) (kind : U8) (x : view.Name) :
    coordinator.sums.entry kind x (Std.Array.empty (Slice U8)).to_slice ⦃ r => bytes r.val = entry kind.val (ident x) [] ⦄ := by
  have e : joined (Std.Array.empty (Slice U8)).to_slice = [] := by rw [joined, no_parts]; rfl
  exact e ▸ Sums.entry_spec kind x _ W (by simp [e])
theorem ended_spec [Fact Words64] (r : Relay) (h : LargeEngine.Formed r.plan) : Relay.ended r ⦃ x => (x = true ↔ Ended r) ⦄ := by
  unfold Relay.ended Ended
  split <;> rename_i s
  · simp [s]
  · refine spec_bind (LargeEngine.Calls.Plan.rounds_spec _ h) fun n hn => ?_
    simp [s, ← hn, UScalar.eq_equiv]

end Refine.FrazilLarge.Desk
