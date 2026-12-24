import Rust.Std.Spec
/-! # Loops that push one value a turn -/
namespace Refine.Flat203
open Aeneas Aeneas.Std Result Aeneas.Std.WP

theorem push_loop {T β : Type} (abs : T → β) (f : ℕ → β)
    (body : core.ops.range.Range Usize × alloc.vec.Vec T →
      Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (n : Usize) (v : alloc.vec.Vec T) (h0 : v.val = [])
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec T), i.val < n.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ r => ∃ x v', r = .cont (it', v') ∧ v'.val = v.val ++ [x] ∧ abs x = f i.val ⦄)
    (hd : ∀ it v, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) →
      body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val.map abs = (List.range n.val).map f ⦄ := by
  refine Rust.range_loop body n.val (fun i v => v.val.map abs = (List.range i).map f) _ _ _ rfl (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' v hi e h
    refine spec_mono (hs i it it' v hi e (by simpa using congrArg List.length h)) ?_
    rintro _ ⟨x, v', rfl, e1, e2⟩
    exact ⟨v', rfl, by rw [e1, List.map_append, h, List.range_succ, List.map_append, List.map_singleton, e2]; rfl⟩
  · intro it v e h
    exact spec_mono (hd it v e) fun _ hr => ⟨v, hr, h⟩

end Refine.Flat203
