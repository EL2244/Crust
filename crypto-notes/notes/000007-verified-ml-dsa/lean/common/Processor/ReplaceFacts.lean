import Processor.Replace
import Processor.TrFacts
/-! replace and fill keep reveals, replies and faults. -/
namespace MlDsa.Processor
open Lang

theorem noLeak_words (ls : List (List Nat)) : noLeak (ls.map .leak) = [] := by simp [noLeak, Ev.isLeak]
theorem noLeak_replace (G) (t : Events) : noLeak (replace G t) = noLeak t := by
  fun_induction replace G t with
  | case1 l d _ _ t ih => rw [noLeak_append, noLeak_words, ih]; rfl
  | case2 e t _ ih => simp only [noLeak, List.filter_cons] at ih ⊢; rw [ih]
  | case3 => rfl
theorem map_replace (G) (t : Events) : (replace G t).map outside = replace G (t.map outside) := by
  fun_induction replace G t with
  | case1 l d p n t ih => rw [List.map_append, ih, List.map_map]; rfl
  | case2 e t hn ih =>
    rw [List.map_cons, List.map_cons, ih, replace]
    intro l d p n u e1 e2
    match t, e2 with
    | y :: t, e2 =>
      refine hn l d p n t (by cases e <;> simp_all [outside]) ?_
      have := (List.cons.inj e2).1
      cases y <;> simp_all [outside]
  | case3 => rfl
theorem calm_of {u t : Events} (e : noLeak u = noLeak t) (h : Ev.fault ∉ t) : Ev.fault ∉ u := fun m =>
  h (List.mem_filter.1 (show _ ∈ noLeak t from e ▸ List.mem_filter.2 ⟨m, rfl⟩)).1
theorem fault_fill (G) (t : Events) (h : Ev.fault ∈ t) : Ev.fault ∈ fill G t := by
  fun_induction fill G t with
  | case1 l t ih => exact List.mem_append_right _ (ih (by simpa using h))
  | case2 e t _ ih => exact (List.mem_cons.1 h).elim (fun z => z ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih m)
  | case3 => cases h

end MlDsa.Processor
