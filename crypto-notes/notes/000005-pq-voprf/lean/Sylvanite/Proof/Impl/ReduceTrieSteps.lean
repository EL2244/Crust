import Sylvanite.TCB.Traces.Reduce
import Sylvanite.Proof.Impl.ReduceSteps
import Sylvanite.Proof.Impl.ReduceTrie
/-! The steps of the trie code are linear in the length of the key. -/
open Aeneas Aeneas.Std Result sylvanite_reduce
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Sylvanite.Impl.Trie
open trie Leak
variable {V : Type}

theorem bit_steps (k j r) : Sm 512 (Of.sylvanite_reduce.trie.bit.tr k j r) 7 := by
  unfold Of.sylvanite_reduce.trie.bit.tr
  apply Sm.mono
  case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
  decide

theorem next_steps (j r) : Sm 512 (Of.sylvanite_reduce.trie.next.tr j r) 3 := by
  unfold Of.sylvanite_reduce.trie.next.tr
  apply Sm.mono
  case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
  decide

theorem same_steps (a b : Slice U8) : Sm 512 (Of.sylvanite_reduce.trie.same.tr a b) (6 * a.length + 6) := by
  by_cases hl : a.len = b.len
  all_goals
    unfold Of.sylvanite_reduce.trie.same.tr Of.sylvanite_reduce.trie.same_loop.tr
    refine (Sm.loop' (c := 6) (fun p => a.length - p.2.val) (fun p => p.1 = true → a.len = b.len)
      ?_ ?_ (by simp)).mono (by simp; omega)
    · rintro ⟨o, i⟩
      unfold Of.sylvanite_reduce.trie.same_loop.body.tr
      apply Sm.mono
      case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
      decide
    · rintro ⟨o, i⟩ h
      dsimp only at h ⊢
      unfold trie.same_loop.body
      split
      · have := h ‹_›
        dsimp only
        split
        · step*
        · simp
      · simp

theorem descend_steps (t : Trie V) (k : Slice U8) : Sm 512 (Of.sylvanite_reduce.trie.descend.tr t k) (189 * k.length + 63) := by
  unfold Of.sylvanite_reduce.trie.descend.tr Of.sylvanite_reduce.trie.descend_loop.tr
  refine (Sm.loop' (c := 21) (fun (p : Trie V × Usize × U32 × Bool) =>
      if p.2.2.2 then 9 * k.length + 2 - (9 * p.2.1.val + p.2.2.1.val) else 0)
    (fun p => p.2.2.1.val ≤ 8 ∧ (p.2.2.2 = true → 9 * p.2.1.val + p.2.2.1.val ≤ 9 * k.length))
    ?_ ?_ (by simp)).mono (by simp; omega)
  · rintro ⟨c, j, r, go⟩
    unfold Of.sylvanite_reduce.trie.descend_loop.body.tr
    refine Sm.ite (fun _ => (Sm.arm _ (n := 20) ?_)) fun _ => (Sm.arm _ Sm.op).mono (by decide)
    cases c
    all_goals
      apply Sm.mono
      case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
      decide
  · rintro ⟨c, j, r, go⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold trie.descend_loop.body
    split
    · have h2 := h2 ‹_›
      split
      · simp [*]; scalar_tac
      · simp [*]; scalar_tac
      · rename_i lo hi
        step as ⟨b, hb⟩
        have : (if b = true then Result.ok hi else .ok lo) ⦃ c => True ⦄ := by split <;> simp
        step with this as ⟨c⟩
        step as ⟨j1, r1, e1, e2⟩
        rintro _ ⟨⟩
        dsimp only
        refine ⟨e2, fun h => by scalar_tac, ?_⟩
        split <;> scalar_tac
    · simp

theorem get_steps (t : Trie V) (k : Slice U8) : Sm 512 (Of.sylvanite_reduce.trie.get.tr t k) (195 * k.length + 76) := by
  unfold Of.sylvanite_reduce.trie.get.tr
  refine ((descend_steps t k).call.seq (m := 6 * k.length + 11) fun c _ => ?_).mono (by omega)
  cases c
  · exact (Sm.arm _ .op).mono (by omega)
  · exact (Sm.arm _ ((same_steps ..).call.seq fun _ _ => .ite' (.arm _ .op) (.arm _ .op))).mono
      (by simp; omega)
  · exact (Sm.arm _ .op).mono (by omega)

theorem open_steps (t : Trie V) (k : Slice U8) : Sm 512 (Of.sylvanite_reduce.trie.open.tr t k) (198 * k.length + 67) := by
  unfold Of.sylvanite_reduce.trie.open.tr Of.sylvanite_reduce.trie.open_loop.tr
  refine (Sm.pre (.alloc (by decide)) <| Sm.loop' (c := 22) (fun (p : Trie V × trie.Path V × Usize × U32 × Bool) =>
      if p.2.2.2.2 then 9 * k.length + 2 - (9 * p.2.2.1.val + p.2.2.2.1.val) else 0)
    (fun p => p.2.2.2.1.val ≤ 8 ∧ (p.2.2.2.2 = true → 9 * p.2.2.1.val + p.2.2.2.1.val ≤ 9 * k.length))
    ?_ ?_ (by simp)).mono (by simp; omega)
  · rintro ⟨c, p, j, r, go⟩
    unfold Of.sylvanite_reduce.trie.open_loop.body.tr
    refine Sm.ite (fun _ => (Sm.arm _ (n := 21) ?_)) fun _ => (Sm.arm _ Sm.op).mono (by decide)
    cases c
    all_goals
      apply Sm.mono
      case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
      decide
  · rintro ⟨c, p, j, r, go⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold trie.open_loop.body
    split
    · have h2 := h2 ‹_›
      split
      · simp [*]; scalar_tac
      · simp [*]; scalar_tac
      · rename_i lo hi
        step as ⟨b, hb⟩
        have : (if b = true then Result.ok (hi, lo, p) else .ok (lo, hi, p)) ⦃ c => True ⦄ := by
          split <;> simp
        step with this as ⟨c, o, q⟩
        step as ⟨j1, r1, e1, e2⟩
        rintro _ ⟨⟩
        dsimp only
        refine ⟨e2, fun h => by scalar_tac, ?_⟩
        split <;> scalar_tac
    · simp

theorem share_steps (p : trie.Path V) (k x : Slice U8) (j r) (hr : r.val ≤ 8) :
    Sm 512 (Of.sylvanite_reduce.trie.share.tr p k x j r) (252 * k.length + 38) := by
  unfold Of.sylvanite_reduce.trie.share.tr Of.sylvanite_reduce.trie.share_loop.tr
  refine ((Sm.loop' (c := 28) (fun (s : trie.Path V × Usize × U32) =>
      9 * k.length - (9 * s.2.1.val + s.2.2.val)) (fun s => s.2.2.val ≤ 8) ?_ ?_ hr).seq (m := 10)
    fun _ _ => ?_).mono (by dsimp only; omega)
  · rintro ⟨p, j, r⟩
    unfold Of.sylvanite_reduce.trie.share_loop.body.tr
    apply Sm.mono
    case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
    decide
  · rintro ⟨p, j, r⟩ h
    dsimp only at h ⊢
    unfold trie.share_loop.body
    dsimp only
    split
    · step; step
      split
      · step as ⟨j1, r1, e1, e2⟩
        rintro _ ⟨⟩
        exact ⟨e2, by scalar_tac⟩
      · simp
    · simp
  · apply Sm.mono
    case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
    decide

theorem close_steps (t : Trie V) (p : trie.Path V) : Sm 512 (Of.sylvanite_reduce.trie.close.tr t p) (5 * depth p + 10) := by
  unfold Of.sylvanite_reduce.trie.close.tr Of.sylvanite_reduce.trie.close_loop.tr
  refine (Sm.loop' (c := 5) (fun (s : Trie V × trie.Path V × Bool) => if s.2.2 then depth s.2.1 + 1 else 0)
    (fun _ => True) ?_ ?_ trivial).mono (by simp; omega)
  · rintro ⟨c, p, go⟩
    unfold Of.sylvanite_reduce.trie.close_loop.body.tr
    refine Sm.ite (fun _ => (Sm.arm _ (n := 4) ?_)) fun _ => (Sm.arm _ Sm.op).mono (by decide)
    cases p
    all_goals
      apply Sm.mono
      case h => repeat' first | exact Sm.op | exact Sm.see _ | exact Sm.alloc (by decide) | exact bit_steps .. | exact next_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
      decide
  · rintro ⟨c, p, go⟩ -
    dsimp only
    unfold trie.close_loop.body
    split
    · split
      · simp [*]
      · split <;> simp [*, depth]
    · simp

theorem set_steps (t : Trie V) (k : alloc.vec.Vec U8) (v : V) :
    Sm 512 (Of.sylvanite_reduce.trie.set.tr t k v) (501 * k.length + 139) := by
  have hk : k.deref.length = k.length := by simp [Slice.length]
  unfold Of.sylvanite_reduce.trie.set.tr
  refine ((open_steps t _).call.seq (m := 303 * k.length + 70) ?_).mono (by omega)
  rintro ⟨cur, path, j, r⟩ e
  obtain ⟨h1, -, -, h4, h5⟩ := of_spec (open_spec t k v) e
  have c := fun t : Trie V => (close_steps t path).call
  cases cur
  · exact (Sm.arm _ (.pre (.alloc (by decide)) (c _))).mono (by scalar_tac)
  · rename_i x w
    refine (Sm.arm _ ((same_steps ..).call.seq (m := 297 * k.length + 61) fun b _ =>
      .ite (fun _ => ?_) fun _ => ?_)).mono (by omega)
    · exact (Sm.arm _ (.pre (.alloc (by decide)) (c _))).mono (by scalar_tac)
    · refine (Sm.arm _ ((share_steps _ _ _ _ _ h1).call.seq (m := 45 * k.length + 20) ?_)).mono (by omega)
      rintro ⟨p, b1⟩ e
      have := (of_spec (share_spec path k.deref x.deref j r .Empty .Empty h1 h4 (by simpa using h5)) e).1
      refine .ite (fun _ => ?_) fun _ => ?_
      all_goals exact (Sm.arm _ (.pre (.alloc (by decide)) (.pre (.alloc (by decide))
        (close_steps _ p).call))).mono (by simp at this; scalar_tac)
  · exact (Sm.arm _ (.pre (.alloc (by decide)) (c _))).mono (by scalar_tac)

end Sylvanite.Impl.Trie
