import Complete.Defs
import Complete.Pin
/-! Almost all keys are good. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical Signer Signer.Spec
open Problems (polysQ abar tOf)

theorem squares_congr {v v' : Nat → Int} {o n : Nat} (h : ∀ j < n, v (o + j) = v' (o + j)) : squares v o n = squares v' o n :=
  congrArg List.sum (List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)])
theorem small_congr {v v' : Nat → Int} (h : ∀ n < 1024, v n = v' n) (a : Small v) : Small v' := by
  refine ⟨fun n hn => h n hn ▸ a.1 n hn, ?_, fun i hi => ?_⟩
  · rw [← squares_congr (v := v) fun j hj => h _ (by omega)]; exact a.2.1
  · rw [← squares_congr (v := v) fun j hj => h _ (by omega)]; exact a.2.2 i hi
theorem keys (h1 : Uneven) (h2 : Vanish) (h3 : Uniform) (h4 : Heavy) : Keys :=
  Rat.le_trans (three _ _ _ _ (fun A s => decide (¬ Small (low fun n => ((tOf A s).getD n 0).val))) _ h1 h2
    (fun s c => Rat.le_trans (le_of_eq' (h3 s (not_not.1 (of_decide_eq_false c))
      fun t => ind (decide (¬ Small (low fun n => (t.getD n 0).val))))) h4) (by decide +kernel) (by decide +kernel)
    fun A s a c => decide_eq_false fun n => n ⟨not_not.1 (of_decide_eq_false a), small_congr (fun n hn => by
      unfold low tOf; dsimp only; rw [Problems.PF.tab_getD _ _ hn]; rfl) (not_not.1 (of_decide_eq_false c))⟩) (by decide +kernel)
end MlDsa.Complete
