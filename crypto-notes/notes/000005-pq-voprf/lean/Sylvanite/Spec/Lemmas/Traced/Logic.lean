import Sylvanite.Spec.Leak.Prim
/-!
Inverting binds, the states and the trace of a loop that returns (`Iter`), and equality as an entrywise relation on
vectors, slices and arrays.
-/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace Sylvanite.Leak

def Bot {α : Type} (_ _ : α) : Prop := False
theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {b} (h : m >>= k = ok b) :
    ∃ a, m = ok a ∧ k a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

@[simp] theorem Tr.after_ok {α : Type} (a : α) (u : α → Trace) : Tr.after (ok a) u = u a := by
  simp [Tr.after]

/-! Loops, for the passes that follow one run. -/

/-- The loop visits the states `xs` from `x` on and returns `y`. -/
inductive Iter {α β : Type} (body : α → Result (ControlFlow α β)) : α → List α → β → Prop
  | done {x y} : body x = ok (.done y) → Iter body x [x] y
  | cont {x x' xs y} : body x = ok (.cont x') → Iter body x' xs y → Iter body x (x :: xs) y

theorem Iter.of_ok {α β : Type} {body : α → Result (ControlFlow α β)} {x y} (h : loop body x = ok y) :
    ∃ xs, Iter body x xs y := by
  have key : ∀ x, loop body x = ok y → WP.dspec (loop body x) fun y' => ∃ xs, Iter body x xs y' := by
    refine loop.fixpoint_induct body
      (fun k => ∀ x, loop body x = ok y → WP.dspec (k x) fun y' => ∃ xs, Iter body x xs y') ?_ ?_
    · intro c hc h x hx
      exact Aeneas.DspecInduction.WP_func_admissible _ _ x _ c hc fun f hf => h f hf x hx
    · intro k ih x hx
      rw [loop.eq_def] at hx
      obtain ⟨r, hr, hk⟩ := bind_eq_ok (m := body x) hx
      simp only [hr, bind_ok]
      cases r with
      | done z => exact .ret ⟨_, .done hr⟩
      | cont z =>
        have := ih z hk
        dsimp only
        generalize k z = w at this ⊢
        cases this with
        | ret h => obtain ⟨xs, h⟩ := h; exact .ret ⟨_, .cont hr h⟩
        | div => exact .div _
  have := key x h
  generalize hw : loop body x = w at this
  cases this with
  | ret h' => rw [h] at hw; obtain rfl := Result.ok_injective hw; exact h'
  | div => rw [h] at hw; simp at hw
theorem Iter.loop {α β : Type} {body : α → Result (ControlFlow α β)} {x xs y} (h : Iter body x xs y) :
    loop body x = ok y := by
  induction h with
  | done h => rw [Std.loop.eq_def, h]; simp
  | cont h _ ih => rw [Std.loop.eq_def, h]; simpa using ih
theorem Iter.tr {α β : Type} {body : α → Result (ControlFlow α β)} {x xs y} (h : Iter body x xs y)
    (bt : α → Trace) : Tr.loop body bt x = xs.flatMap bt := by
  suffices ∀ t, Std.loop (fun s : α × Trace => body s.1 >>= fun
      | .cont y => ok (.cont (y, s.2 ++ bt s.1))
      | .done _ => ok (.done (s.2 ++ bt s.1))) (x, t) = ok (t ++ xs.flatMap bt) by
    unfold Tr.loop; erw [this]; simp
  induction h with
  | done h => intro t; rw [Std.loop.eq_def]; simp [h]
  | cont h _ ih => intro t; rw [Std.loop.eq_def]; simp only [h, bind_tc_ok, bind_ok]; rw [ih]; simp

section rules
variable {α : Type}
theorem introEq {P : α → α → Prop} (h : ∀ a, P a a) : ∀ a a', a = a' → P a a' := fun a _ e => e ▸ h a
theorem RVec.ofEq : ∀ a b : alloc.vec.Vec α, a = b → RVec Eq a b := fun _ _ e => e ▸ List.forall₂_refl _
theorem RSlice.ofEq : ∀ a b : Slice α, a = b → RSlice Eq a b := fun _ _ e => e ▸ List.forall₂_refl _
theorem RArr.ofEq {n} : ∀ a b : Array α n, a = b → RArr Eq a b := fun _ _ e => e ▸ List.forall₂_refl _
theorem RVec.toEq : ∀ a b : alloc.vec.Vec α, RVec Eq a b → a = b := fun _ _ r => Std.alloc.vec.Vec.ext _ _ (by simpa [RVec] using r)
theorem RSlice.toEq : ∀ a b : Slice α, RSlice Eq a b → a = b := fun _ _ r => Std.Slice.ext _ _ (by simpa [RSlice] using r)
theorem RArr.toEq {n} : ∀ a b : Array α n, RArr Eq a b → a = b := fun _ _ r => Std.Array.ext _ _ (by simpa [RArr] using r)
theorem RArr.ofTop {n} : ∀ a b : Array α n, Top a b → RArr Top a b := fun a b _ => List.forall₂_iff_get.2 ⟨by simp, fun _ _ _ => trivial⟩
end rules

/-- A declassified slice makes its vector public. -/
theorem deref_inj {α : Type} {a b : alloc.vec.Vec α} (h : a.deref = b.deref) : a = b := Std.alloc.vec.Vec.ext _ _ (by simpa [Std.alloc.vec.Vec.deref] using congrArg Slice.val h)
/-- The same for an array. -/
theorem to_slice_inj {α : Type} {n} {a b : Array α n} (h : a.to_slice = b.to_slice) : a = b := Std.Array.ext _ _ (by simpa [Std.Array.to_slice] using congrArg Slice.val h)

end Sylvanite.Leak
