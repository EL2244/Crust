import MoulinBinary.Replace
import MoulinBinary.Glue
/-! The last commit of a list of events. -/
namespace Threshold.Processor
open Lang

/-- The last commit, or s. -/
def final (s : Store) : Events → Store
  | [] => s
  | .commit x :: t => final x t
  | _ :: t => final s t
theorem final_append (s : Store) (t u : Events) : final s (t ++ u) = final (final s t) u := by
  induction t generalizing s with
  | nil => rfl
  | cons e t ih => cases e <;> exact ih _
theorem final_noLeak (s : Store) (t : Events) : final s (noLeak t) = final s t := by
  induction t generalizing s with
  | nil => rfl
  | cons e t ih => cases e <;> exact ih _
theorem final_congr {t u : Events} (h : noLeak t = noLeak u) (s : Store) : final s t = final s u := by
  rw [← final_noLeak, h, final_noLeak]
/-- All commits have parts of n and m bytes. -/
def Lengths (n m : Nat) (t : Events) : Prop := ∀ x, Ev.commit x ∈ t → x.1.length = n ∧ x.2.length = m
theorem Lengths.congr {n m : Nat} {t u : Events} (h : Lengths n m t) (e : noLeak u = noLeak t) : Lengths n m u := fun x k =>
  h x (List.mem_filter.1 (show _ ∈ noLeak t from e ▸ List.mem_filter.2 ⟨k, rfl⟩)).1
theorem final_empty {t : Events} (h : Lengths 0 0 t) : final ([], []) t = ([], []) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have k := ih fun x m => h x (List.mem_cons_of_mem _ m)
    cases e
    case commit x =>
      obtain ⟨a, b⟩ := h x List.mem_cons_self
      obtain rfl : x = ([], []) := Prod.ext (List.eq_nil_of_length_eq_zero a) (List.eq_nil_of_length_eq_zero b)
      exact k
    all_goals exact k
theorem settle_append (s : Store) (t : Events) (h : Lengths s.1.length s.2.length t) (w : List Nat) :
    settle s (t ++ [.leak w]) = t ++ settle (final s t) [.leak w] := by
  induction t generalizing s with
  | nil => rfl
  | cons e t ih =>
    have h' : Lengths s.1.length s.2.length t := fun x m => h x (List.mem_cons_of_mem _ m)
    cases e
    case commit x =>
      have k := h x List.mem_cons_self
      exact (if_pos k).trans (congrArg _ (ih x (k.1 ▸ k.2 ▸ h')))
    case leak l => cases t <;> exact congrArg _ (ih s h')
    all_goals exact congrArg _ (ih s h')
/-- The memory holds the last commit. -/
theorem settle_ends (s : Store) (t : Events) (h : Lengths s.1.length s.2.length t) (w : List Nat) :
    settle s (t ++ [.leak (w ++ (final s t).1 ++ (final s t).2)]) = t ++ [.leak w] := by
  rw [settle_append s t h]
  generalize final s t = y
  have k : (w ++ y.1 ++ y.2).length - (y.1.length + y.2.length) = w.length := by simp only [List.length_append]; omega
  show _ ++ ite _ _ _ = _
  rw [k, List.append_assoc, List.drop_left, List.take_left, if_pos rfl]

end Threshold.Processor
