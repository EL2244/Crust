import MoulinProg.SEntry
import MoulinProg.StaticA
import MoulinProg.StaticB
/-! The static checks of the program, by evaluation. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

theorem mem_all (e : Moulin.Entry) : entry e ∈ allE := List.mem_map_of_mem (by cases e <;> decide)
theorem direct_in : ∀ p ∈ plainL ++ allE, ∀ q ∈ p.body.direct, q ∈ plainL := calls_parts calls0 calls1 calls2 calls3
theorem inner : ∀ p ∈ plainL, ∀ q ∈ p.body.direct, q ∈ plainL := fun p hp => direct_in p (List.mem_append_left _ hp)
theorem outer (e : Moulin.Entry) : ∀ q ∈ (entry e).body.direct, q ∈ plainL := direct_in _ (List.mem_append_right _ (mem_all e))
theorem entry_checked (e : Moulin.Entry) : (entry e).entryChecked = true := by
  have h := List.all_eq_true.1 tops _ (mem_all e)
  simp only [topOk, Bool.and_eq_true] at h
  simp only [Proc.entryChecked, Proc.checked, Bool.and_eq_true]
  exact ⟨⟨⟨ok_of inner (all_parts typed0 typed1 typed2 typed3) _ (outer e) _ h.1.1.1.1.1.1,
    h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩
theorem entry_bare' (e : Moulin.Entry) : Moulin.noPatch true (entry e).body = true ∧ (entry e).body.linkable = true := by
  have h := List.all_eq_true.1 tops _ (mem_all e)
  simp only [topOk, Bool.and_eq_true] at h
  exact bare_of inner (List.all_eq_true.1 calms) _ (outer e) h.1.1.2
theorem entry_bare (e : Moulin.Entry) : Moulin.noPatch true (entry e).body = true := (entry_bare' e).1
theorem entry_pub (e : Moulin.Entry) : ((entry e).head.env true).arr 0 = false := by
  have h := List.all_eq_true.1 tops _ (mem_all e)
  simp only [topOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2
theorem entry_cost (e : Moulin.Entry) : ∃ n, n < 2 ^ 31 ∧ (entry e).cost = some n := by
  have h := List.all_eq_true.1 tops _ (mem_all e)
  simp only [topOk, Bool.and_eq_true] at h
  have h := h.1.2
  cases c : costHere costOf (entry e).body with
  | none => rw [c] at h; cases h
  | some n =>
    rw [c] at h
    obtain ⟨m, l, f⟩ := cost_of inner (List.all_eq_true.1 priced) _ (outer e) _ n c
    exact ⟨m, Nat.lt_of_le_of_lt l (of_decide_eq_true h), f⟩
theorem entry_fits (e : Moulin.Entry) (a b c d f g : Nat) : (entry e).head.fits 0 [a, b, c, d, f, g] = true := by cases e <;> rfl
/-- The statements of a body in order. -/
def flat : Stmt → List Stmt
  | .seq a b => flat a ++ flat b
  | .skip => []
  | s => [s]
/-- Each path ends with a commit and a reply (called procedures have none: calms): commit, reply and stop stand only in this order, at the end of the body or of a branch. -/
def closes : Nat → Bool → List Stmt → Bool
  | _, _, [.commit .., .reply ..] | _, _, [.commit .., .reply .., .stop] => true
  | n + 1, top, .ite c a b :: l => (calm (.ite c a b) || (closes n false (flat a) && closes n false (flat b))) && closes n top l
  | n + 1, top, s :: l => calm s && closes n top l
  | _, top, [] => !top
  | 0, _, _ => false
theorem entry_closes (e : Moulin.Entry) : e ≠ .make → closes 200 true (flat (entry e).body) = true := by cases e <;> decide +kernel
end Threshold.JPf
