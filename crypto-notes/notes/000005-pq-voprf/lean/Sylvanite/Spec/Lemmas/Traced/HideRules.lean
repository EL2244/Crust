import Sylvanite.Spec.Traced.HideRules
/-!
`Hd` (equal traces after hiding) holds for empty and `Prim.ops` traces and is kept by append, `flatMap`, and the trace
builders for branches, calls, sequencing and loops.
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

namespace Hd
variable {α β : Type} {t u t' u' : Trace}
theorem nil : Hd [] [] := rfl
theorem cons (e : Ev) (he : blur e = e) (h : Hd t u) : Hd (e :: t) (e :: u) := by
  rw [Hd, hide, List.map_cons, he]; exact congrArg _ h
theorem append (h : Hd t u) (h' : Hd t' u') : Hd (t ++ t') (u ++ u') := by
  rw [Hd, hide, List.map_append]; exact congrArg₂ _ h h'
theorem ops (n : ℕ) : Hd (Prim.ops n) (Prim.ops n) := by simp [Hd, hide, Prim.ops, blur]
theorem flatMap {f g : α → Trace} (l : List α) (h : ∀ a, Hd (f a) (g a)) : Hd (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact nil
  | cons a l ih => exact (h a).append ih
theorem pre (h : Hd t u) (h' : Hd t' u') : Hd (Tr.pre t t') (Tr.pre u u') := h.append h'
theorem arm (i : ℕ) (h : Hd t u) : Hd (Tr.arm i t) (Tr.arm i u) := cons _ rfl h
theorem call (h : Hd t u) : Hd (Tr.call t) (Tr.call u) := (cons _ rfl h).append (cons _ rfl nil)
theorem ite (c : Prop) [Decidable c] (h : Hd t u) (h' : Hd t' u') : Hd (ite c t t') (ite c u u') := by
  split <;> assumption
theorem seq (m : Result α) {f g : α → Trace} (h : Hd t u) (h' : ∀ a, Hd (f a) (g a)) :
    Hd (Tr.seq t m f) (Tr.seq u m g) := by
  refine h.append ?_
  unfold Tr.after; split
  exacts [h' _, nil]
theorem loop (body : α → Result (ControlFlow α β)) {f g : α → Trace} (x : α) (h : ∀ a, Hd (f a) (g a)) :
    Hd (Tr.loop body f x) (Tr.loop body g x) := by
  by_cases e : ∃ y, Std.loop body x = ok y
  · obtain ⟨xs, i⟩ := Iter.of_ok e.choose_spec
    rw [i.tr, i.tr]; exact flatMap _ h
  · rw [Tr.loop_nil _ e, Tr.loop_nil _ e]; exact nil
end Hd

end Sylvanite.Leak
