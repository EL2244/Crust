import Refine.RimeEarned.Proof.Session.Shared
import Refine.RimeEarned.Proof.Wire
/-! # Tools for the later steps of a session -/
noncomputable section
namespace Refine.RimeEarned.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

section Lists
variable {T : Type}
theorem late_get_set [Inhabited T] (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem late_slice_index [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) : s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem late_range (s : Slice T) (i e : Usize) (h : i.val ≤ e.val) (h' : e.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨i, e⟩
      ⦃ r => r.val = part s.val i.val (e.val - i.val) ∧ r.val.length = e.val - i.val ⦄ := by
  step as ⟨r, h1, h2⟩
  exact ⟨by rw [h1, List.slice, part], h2⟩
theorem late_vec_range (s : alloc.vec.Vec T) (i e : Usize) (h : i.val ≤ e.val) (h' : e.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨i, e⟩
      ⦃ r => r.val = part s.val i.val (e.val - i.val) ∧ r.val.length = e.val - i.val ⦄ := by
  step as ⟨r, h1, h2⟩
  exact ⟨by rw [h1, List.slice, part], h2⟩
theorem late_from (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨i⟩ ⦃ r => r.val = s.val.drop i.val ⦄ := by
  step as ⟨r, h1, h2⟩
  exact h1
theorem late_part_get [Inhabited T] (l : List T) (i n p : ℕ) (h : p < n) : (part l i n)[p]! = l[i + p]! := by
  simp [part, List.getElem!_eq_getElem?_getD, h]
end Lists
theorem late_bytes_part (l : List U8) (i n : ℕ) : bytes (part l i n) = part (bytes l) i n := by
  simp [part, bytes_take, bytes_drop]
theorem late_nats_get {ty} (l : List (UScalar ty)) (p : ℕ) : (nats l)[p]! = (l[p]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[p]?
  · exact (by simp : (default : UScalar ty).val = 0).symm
  · rfl
theorem late_num_one (l : List U8) (i : ℕ) (h : i < l.length) : num (bytes l) i 1 = (l[i]!).val := by
  rw [num, ← late_bytes_part, part, List.drop_eq_getElem_cons h, getElem!_pos l i h]
  exact number_one _

@[simp] theorem late_try_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : Res α) = ok (.Continue x) := rfl
@[simp] theorem late_try_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
@[simp] theorem late_residual (α : Type) (e : Abort) :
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
theorem late_of_must {α : Type} {o : Option α} {w z} (h : must w o = .ok z) : o = some z := by cases o <;> cases h; rfl
/-- The set of a state that passes (C0) is a set of the signer. -/
theorem quorum_of {set n S} (h : HasSet set n S) (e : a.g.ρ = n.ρ) (i : num n.seat 72 2 = a.i) :
    a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val := by
  rw [h.1, e, ← i]; exact h.2
theorem SEED_val : view.SEED.val = 48 := by unfold view.SEED; rfl
theorem bare_reply (C : Laws φ) (b : Slice U8) (room : Usize) (hb : b.val.length ≤ 2 ^ 31) (hr : room.val ≤ 2 ^ 30) :
    wire.reply b (Array.to_slice (Std.Array.empty U8)) room ⦃ r => bytes r.val = echo φ (bytes b.val) [] ∧ r.val.length = 16 ⦄ := by
  have e : (Array.to_slice (Std.Array.empty U8)).val = [] := List.length_eq_zero_iff.1 (by simp)
  exact spec_mono (reply_spec C b _ room (by simp only [Slice.length, e, List.length_nil]; omega) hr) fun r h => by rwa [e] at h
/-- The test (E0) on words. -/
theorem stranger_iff {u n} (hu : IsName u n) (account : Array U8 32#usize) : account ≠ u.account ↔ bytes account.val ≠ n.account := by
  rw [← hu.2.2.2.1, Ne, Ne, bytes_inj]
  exact not_congr ⟨fun e => e ▸ rfl, Aeneas.Std.Array.ext _ _⟩
/-- The next state and the reply. -/
def Leaves {α β : Type} (P : α → β → Prop) (v : α × alloc.vec.Vec U8) (z : β × Bytes × Process) : Prop := P v.1 z.1 ∧ Same v.2 z.2.1
theorem ended_spec {σ α β : Type} {P : α → β → Prop} (u : σ) (n : Name) {r s} (h : Gives (Leaves P) r s) :
    session.ended σ r ⦃ (Ends P u · (n.runs p n.account s).1) ⦄ := by
  unfold Name.runs
  rw [if_neg (not_not.2 rfl)]
  rcases gives_cases h with ⟨e, rfl, rfl⟩ | ⟨v, ⟨z, b, p'⟩, rfl, rfl, h⟩
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 h
end Refine.RimeEarned.Late
