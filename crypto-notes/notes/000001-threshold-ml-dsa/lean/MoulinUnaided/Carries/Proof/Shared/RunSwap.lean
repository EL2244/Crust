import MoulinUnaided.Carries.Proof.Engine.RunSwap
import MoulinUnaided.Carries.Proof.Shared.RunBase
import MoulinUnaided.Proof.Shared.RunSwap
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
variable {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {w : World G} {i : ℕ} {x : FirstDraws G} {k k' : Moulin.Engine.Cont G} {a : Run G}
theorem hides_hybridC (π : Moulin.Engine.Task G → Trapdoor G) (n : ℕ) (own back) : (hybridC (F := F) ρ S π n own back).Hides where
  read _ _ _ _ _ _ h := read_swap (π _) h _
  read_own _ _ _ _ _ := rfl
  points _ _ _ _ _ := points_swap _
  gate w i x k c a v := by
    simp only [hybridC, realC, Moulin.Engine.realC, World.entry, kept_swap,
      funext (holds_swap (w := w) (i := i) (x := x) (k := k) a.dg), boxed_swap]
  gate_own _ _ _ _ _ _ := by simp only [hybridC, realC, Moulin.Engine.realC, World.entry, boxed_own]; simp only [Run.swap]
  stops _ _ _ _ := by simp only [hybridC, Run.swap, Run.Leads, Run.sums]
theorem answer_swapC (hμ : μ.Hides) (ha : w.runs[i]? = some a) (hl : a.Leads) (y : Move F)
    (hy : y.Touches i → a.wait = none ∧ a.kept.isSome) :
    answerC ρ S μ y (w.swap i x k) = (fun r => (r.1, r.2.swap i x k)) <$> answerC ρ S μ y w := by
  by_cases hp : Peeks w y
  · obtain ⟨e, d, rfl, he⟩ := hp.coin
    rw [answer_earlyC ρ S μ he, answer_earlyC ρ S μ (w := w.swap i x k) he]; rfl
  · have hp' : ¬ Peeks (w.swap i x k) y := fun h => hp (by cases y <;> exact h)
    rw [answer_lateC ρ S μ hp, answer_lateC ρ S μ hp']; exact Moulin.Engine.answer_swapC hμ ha hl y hy
theorem earns_swapC {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (hμ : μ.Hides)
    (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u) (ha : w.runs[i]? = some a) (hl : a.Leads)
    (hw : a.wait = none) (hk : a.kept.isSome) (A : Att F α) (u) :
    earnsC H U ρ S μ φ A (w.swap i x k) u = earnsC H U ρ S μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_retC, earns_retC, hφ]
  | coin n f ih => rw [earns_coinC, earns_coinC]; exact congrArg _ (funext fun c => ih c ha u)
  | ask y K ih =>
    rw [earns_askC, earns_askC, lawMoveC, answer_swapC hμ ha hl y fun _ => ⟨hw, hk⟩, lawU_map, mean_map]
    refine mean_congr _ fun r hr => ih _ ?_ _
    obtain ⟨b, hb, h⟩ := (moves_of_lawC hr).grows.runs i a ha
    rw [hb, h.done hw]
theorem answer_atC (own : Code G) (y : Move F)
    (hy : ∀ j t, y = .start j t → w.runs.length = i → w.Starts ρ j t → (honest t.old).head? ≠ some j) :
    answerC ρ S (μ.at i own) y w = answerC ρ S μ y w :=
  answer_congrC ρ S _ (Moulin.Engine.answer_atC own y hy)
theorem earns_atC {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (own : Code G) (hi : i < w.runs.length) (A : Att F α) (u) :
    earnsC H U ρ S (μ.at i own) φ A w u = earnsC H U ρ S μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_retC, earns_retC]
  | coin n f ih => rw [earns_coinC, earns_coinC]; exact congrArg _ (funext fun c => ih c hi u)
  | ask y K ih =>
    rw [earns_askC, earns_askC, lawMoveC, answer_atC own y fun _ _ _ h => (hi.ne' h).elim]
    exact mean_congr _ fun r hr => ih _ (hi.trans_le (moves_of_lawC hr).length) _
end MoulinUnaided.Engine.Shared
