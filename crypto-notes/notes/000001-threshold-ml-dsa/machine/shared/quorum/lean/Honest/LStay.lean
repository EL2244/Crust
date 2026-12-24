import Honest.Links
import Honest.FPhase
/-! Phases chain. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local irreducible] session phase

theorem stays : Stays := by
  intro o U C k x d a wh l
  dsimp only
  intro h0 hf
  have all : ∀ n, n ≤ l.length → Ready o U C.hd k x d a (session o U C 20).rs wh (C.after o U (l.take n)) := by
    intro n
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
      intro hn
      have g : l[n]? = some (l[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have Q := (phase_ok o U C.hd k x d a _ wh _ _ (ih (by omega)) (hf n _ g)).1
      rw [List.take_add_one, g, Option.toList_some]
      unfold Crew.after at Q ⊢
      rw [List.foldl_append]
      exact Q
  have := all l.length (Nat.le_refl _)
  rwa [List.take_length] at this
end Threshold.Moulin.Hon
