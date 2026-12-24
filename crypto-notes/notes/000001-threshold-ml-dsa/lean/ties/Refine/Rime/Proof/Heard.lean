import Refine.Rime.Proof.Base
/-! # Empty values at a coordinator of sessions -/
noncomputable section
namespace Rime.Tie.Heard
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime

def sent (j : U16) (b : Slice U8) : Abort := if b.val = [] then .Nobody else .Party j
def quiet (v : List (alloc.vec.Vec U8)) (e : Abort) : Abort := if ∃ b ∈ v, b.val = [] then .Nobody else e
def hush {α : Type} (v : List (alloc.vec.Vec U8)) : core.result.Result α Abort → core.result.Result α Abort
  | .Ok x => .Ok x
  | .Err e => .Err (quiet v e)
theorem sender_eq (j : U16) (b : Slice U8) : pack.sender j b = ok (sent j b) := by
  unfold pack.sender core.slice.Slice.is_empty sent
  by_cases e : b.val = [] <;> simp [e]
theorem sent_of {j : U16} {b : Slice U8} (h : 0 < b.val.length) : sent j b = .Party j := if_neg (List.ne_nil_of_length_pos h)
theorem excused_eq (e : Abort) (v : Slice (alloc.vec.Vec U8)) : pack.excused e v = ok (quiet v.val e) := by
  have : pack.excused_loop ⟨0#usize, v.len⟩ v false ⦃ r => r = true ↔ ∃ b ∈ v.val, b.val = [] ⦄ := by
    unfold pack.excused_loop
    refine index_loop _ (fun k (s : Bool) => s = true ↔ ∃ b ∈ v.val.take k, b.val = []) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' s hi e hs
      have hi : i.val < v.val.length := by simpa using hi
      unfold pack.excused_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      step as ⟨w, hw⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [Bool.or_eq_true, hs, hb, hw, List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, List.isEmpty_iff]
    · intro it it' s e hs
      unfold pack.excused_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists this
  unfold pack.excused quiet
  dsimp only
  rw [er, bind_tc_ok]
  by_cases c : r = true
  · rw [if_pos c, if_pos (hr.1 c)]
  · rw [if_neg c, if_neg (mt hr.2 c)]
theorem heard_bind {α β : Type} {r : core.result.Result α Abort} {v : Slice (alloc.vec.Vec U8)} {f : _ → Result β} {post : β → Prop}
    (h : f (hush v.val r) ⦃ post ⦄) : (pack.heard r v >>= f) ⦃ post ⦄ := by
  cases r <;> simpa only [pack.heard, excused_eq, bind_tc_ok, hush] using h
end Rime.Tie.Heard
