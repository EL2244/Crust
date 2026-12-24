import Processor.Events
/-! Facts on replace. -/
namespace Threshold.Processor
open Lang

theorem words_quiet (ls : List (List Nat)) : noLeak (ls.map .leak) = [] := by simp [noLeak, Ev.isLeak]
theorem marks_replace (G) (t : Events) : noLeak (replace G t) = noLeak t := by
  fun_induction replace G t with
  | case1 l d _ _ t ih => rw [noLeak_append, words_quiet, ih]; rfl
  | case2 e t _ ih => simp only [noLeak, List.filter_cons] at ih ⊢; rw [ih]
  | case3 => rfl
theorem replace_last (G) (x : List Nat) (t : Events) : replace G (t ++ [.leak x]) = replace G t ++ [.leak x] := by
  fun_induction replace G t with
  | case1 l d p n t ih => rw [List.cons_append, List.cons_append, replace, ih, List.append_assoc]
  | case2 e t h ih =>
    rw [List.cons_append, List.cons_append, ← ih, replace]
    intro l d p n u e1 e2
    cases t with
    | nil => cases e2
    | cons y t => exact h l d p n t e1 (by rw [(List.cons.inj e2).1])
  | case3 => rfl

end Threshold.Processor
