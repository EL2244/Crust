import Refine.RimeEarned.Proof.States
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Wire
import Refine.RimeEarned.Proof.Bits
/-! # Tools for Refine and Reveal -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

theorem slice_range {T : Type} (s : Slice T) (i e : Usize) (n : ℕ) (h : e.val = i.val + n) (h' : e.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨i, e⟩
      ⦃ r => r.val = part s.val i.val n ∧ r.val.length = n ⦄ := by
  step as ⟨r, h1, h2⟩
  exact ⟨by rw [h1, List.slice, part, h, Nat.add_sub_cancel_left], by simp only [Slice.length] at h2; omega⟩
theorem vec_range {T : Type} (s : alloc.vec.Vec T) (i e : Usize) (n : ℕ) (h : e.val = i.val + n) (h' : e.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨i, e⟩
      ⦃ r => r.val = part s.val i.val n ∧ r.val.length = n ⦄ := by
  step as ⟨r, h1, h2⟩
  exact ⟨by rw [h1, List.slice, part, h, Nat.add_sub_cancel_left], by simp only [Slice.length] at h2; omega⟩
theorem slice_from {T : Type} (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨i⟩ ⦃ r => r.val = s.val.drop i.val ⦄ := by
  step as ⟨r, h1, h2⟩
  exact h1
theorem part_part {T : Type} (b : List T) (s n i m : ℕ) (h : i + m ≤ n) : part (part b s n) i m = part b (s + i) m := by
  simp only [part, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]
theorem num_one (l : List U8) (i : ℕ) (h : i < l.length) : num (bytes l) i 1 = (l[i]!).val := by
  rw [num, ← Basics.bytes_part, part, List.drop_eq_getElem_cons h, getElem!_pos l i h]
  exact number_one _
theorem count_take_succ (l : List Bool) (k : ℕ) (h : k < l.length) :
    (l.take (k + 1)).count true = (l.take k).count true + if l[k]! then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, getElem!_pos l k h]
  cases l[k] <;> rfl
theorem count_take_le (l : List Bool) (k : ℕ) : (l.take k).count true ≤ l.count true := (List.take_sublist k l).count_le true

theorem try_ok {α : Type} (v : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res α) = ok (.Continue v) := rfl
theorem try_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
theorem residual (α : Type) (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- A result and its specification both refuse, or both give values. -/
theorem gives_cases {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ e, r = .Err e ∧ s = .error (why e)) ∨ ∃ u v, r = .Ok u ∧ s = .ok v ∧ P u v := by
  cases r <;> cases s
  · cases h
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · exact .inl ⟨_, rfl, congrArg _ (Eq.symm h)⟩
  · cases h
theorem ok_bind {α β : Type} (v : α) (f : α → Except Why β) : (Except.ok v >>= f) = f v := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem of_must {α : Type} {o : Option α} {w z} (h : must w o = .ok z) : o = some z := by cases o <;> cases h; rfl
theorem same_array {N : Usize} {u v : Array U8 N} : u = v ↔ bytes u.val = bytes v.val :=
  ⟨fun h => h ▸ rfl, fun h => Aeneas.Std.Array.ext u v (bytes_injective h)⟩
theorem seed_val : view.SEED.val = 48 := by unfold view.SEED; rfl
theorem bare_reply (C : Laws φ) (b : Slice U8) (room : Usize) (hb : b.val.length ≤ 2 ^ 31) (hr : room.val ≤ 2 ^ 30) :
    wire.reply b (Array.to_slice (Std.Array.empty U8)) room ⦃ r => bytes r.val = echo φ (bytes b.val) [] ∧ r.val.length = 16 ⦄ := by
  have e : (Array.to_slice (Std.Array.empty U8)).val = [] := List.length_eq_zero_iff.1 (by simp)
  exact spec_mono (reply_spec C b _ room (by simp only [Slice.length, e, List.length_nil]; omega) hr) fun r h => by rwa [e] at h

/-- A state and a reply, as a step gives them. -/
def Replies {α β : Type} (P : α → β → Prop) (u : α × alloc.vec.Vec U8) (z : β × Bytes × Process) : Prop := P u.1 z.1 ∧ Same u.2 z.2.1
/-- The test on the account, and then the step. -/
theorem runs_spec {σ α β : Type} {P : α → β → Prop} (u : σ) (account own : Array U8 32#usize) {n : Name} (hn : bytes own.val = n.account)
    {step : Result (Res (α × alloc.vec.Vec U8))} {s : Except Why (β × Bytes × Process)} (h : step ⦃ (Gives (Replies P) · s) ⦄) :
    (do let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account own
        if b then ok (.Err (.Stranger u)) else do let r ← step; session.ended σ r)
      ⦃ (Ends P u · (n.runs p (bytes account.val) s).1) ⦄ := by
  unfold Name.runs
  rw [array_ne, bind_tc_ok, ← hn]
  by_cases c : account = own
  · rw [if_neg (by simpa using c), if_neg (by rw [c]; simp)]
    refine spec_bind h fun r hr => ?_
    rcases gives_cases hr with ⟨e, rfl, rfl⟩ | ⟨v, ⟨z, b, q⟩, rfl, rfl, k⟩
    · exact (spec_ok _).2 rfl
    · exact (spec_ok _).2 k
  · rw [if_pos (by simpa using c), if_pos fun e => c (same_array.2 e)]
    exact (spec_ok _).2 rfl
end Refine.RimeEarned.Middle
