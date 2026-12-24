import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Proof.Rounds.MathLane
namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak ControlFlow

def stOf {W : Type} (r : W → Lane) (s : Array W 25#usize) : State := Vector.ofFn fun l => (s.val[l.val]?.map r).getD 0
abbrev st (s : Array U64 25#usize) : State := stOf U64.bv s

section
variable {W : Type} (r : W → Lane)
theorem lane_stOf (s : Array W 25#usize) (l : ℕ) (h : l < s.val.length) : r s.val[l] = lane (stOf r s) l := by
  have hl : l < 25 := by simpa using h
  rw [stOf, lane_ofFn _ _ hl, List.getElem?_eq_getElem h]
  rfl
theorem stOf_set (s : Array W 25#usize) (i : Usize) (v : W) : stOf r (s.set i v) = (stOf r s).setIfInBounds i.val (r v) := by
  refine lane_ext fun l hl => ?_
  have hs : s.val.length = 25 := by simp
  rw [lane_setIfInBounds, stOf, stOf, lane_ofFn _ _ hl, lane_ofFn _ _ hl, Array.set_val_eq]
  by_cases h : i.val = l
  · subst h; simp [hl]
  · simp [h]
theorem lane_stOf_set (s : Array W 25#usize) (i : Usize) (v : W) (l : ℕ) (hl : l < 25) :
    lane (stOf r (s.set i v)) l = if i.val = l then r v else lane (stOf r s) l := by
  rw [stOf_set, lane_setIfInBounds]; simp [hl]
end
theorem range_loop {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (Inv : ℕ → σ → Prop) (post : β → Prop)
    (step : ∀ (i : Usize) it it' s, i.val < e.val → Inv i.val s →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ Inv (i.val + 1) s' ⦄)
    (last : ∀ it it' s, Inv e.val s → core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (a : Usize) (s : σ) (ha : a.val ≤ e.val) (h : Inv a.val s) : loop body (⟨a, e⟩, s) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun q => e.val - q.1.start.val) (fun q => q.1.«end» = e ∧ q.1.start.val ≤ e.val ∧ Inv q.1.start.val q.2)
  · rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    by_cases hlt : it.start.val < it.«end».val
    · obtain ⟨⟨o, it'⟩, e1, e2, e3, e4⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      subst e2
      refine WP.spec_mono (step it.start it it' s (by rw [← h1]; exact hlt) h3 e1) ?_
      rintro r ⟨s', rfl, h4⟩
      rw [h1] at hlt
      exact ⟨⟨by rw [e4, h1], by simp only; omega, by simp only; rw [e3]; exact h4⟩, by simp only; omega⟩
    · obtain ⟨⟨o, it'⟩, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by scalar_tac))
      have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
      subst e3
      refine WP.spec_mono (last it it' s (by rw [h1] at hlt; rwa [show e.val = it.start.val by omega]) e1) ?_
      rintro r ⟨y, rfl, h4⟩
      exact h4
  · exact ⟨rfl, ha, h⟩
end Refine.Aggregate.Rounds
