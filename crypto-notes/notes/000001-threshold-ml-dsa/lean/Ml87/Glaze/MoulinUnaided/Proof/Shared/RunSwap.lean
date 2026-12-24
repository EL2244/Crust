import Ml87.Glaze.Moulin.Proof.Engine.RunSwap
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunBase
-- A copy of `MoulinUnaided.Proof.Shared.RunSwap`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
variable {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {w : World G} {i : ℕ} {x : FirstDraws G} {k k' : Moulin.Engine.Cont G} {a : Run G}
theorem hides_hybrid (π : Moulin.Engine.Task G → Trapdoor G) (n : ℕ) (own back) : (hybrid (F := F) ρ S π n own back).Hides where
  read _ _ _ _ _ _ h := read_swap (π _) h _
  read_own _ _ _ _ _ := rfl
  points _ _ _ _ _ := points_swap _
  gate w i x k c a v := by
    simp only [hybrid, real, Moulin.Engine.real, World.entry, kept_swap,
      funext (holds_swap (w := w) (i := i) (x := x) (k := k) a.dg), boxed_swap]
  gate_own _ _ _ _ _ _ := by simp only [hybrid, real, Moulin.Engine.real, World.entry, boxed_own]; simp only [Run.swap]
  stops _ _ _ _ := by simp only [hybrid, Run.swap, Run.Leads, Run.sums]
theorem answer_swap (hμ : μ.Hides) (ha : w.runs[i]? = some a) (hl : a.Leads) (y : Move F)
    (hy : y.Touches i → a.wait = none ∧ a.kept.isSome) :
    answer ρ S μ y (w.swap i x k) = (fun r => (r.1, r.2.swap i x k)) <$> answer ρ S μ y w := by
  by_cases hp : Peeks w y
  · obtain ⟨e, d, rfl, he⟩ := hp.coin
    rw [answer_early ρ S μ he, answer_early ρ S μ (w := w.swap i x k) he]; rfl
  · have hp' : ¬ Peeks (w.swap i x k) y := fun h => hp (by cases y <;> exact h)
    rw [answer_late ρ S μ hp, answer_late ρ S μ hp']; exact Moulin.Engine.answer_swap hμ ha hl y hy
theorem earns_swap {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (hμ : μ.Hides)
    (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u) (ha : w.runs[i]? = some a) (hl : a.Leads)
    (hw : a.wait = none) (hk : a.kept.isSome) (A : Att F α) (u) :
    earns H U ρ S μ φ A (w.swap i x k) u = earns H U ρ S μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret, hφ]
  | coin n f ih => rw [earns_coin, earns_coin]; exact congrArg _ (funext fun c => ih c ha u)
  | ask y K ih =>
    rw [earns_ask, earns_ask, lawMove, answer_swap hμ ha hl y fun _ => ⟨hw, hk⟩, lawU_map, mean_map]
    refine mean_congr _ fun r hr => ih _ ?_ _
    obtain ⟨b, hb, h⟩ := (moves_of_law hr).grows.runs i a ha
    rw [hb, h.done hw]
theorem answer_at (own : Code G) (y : Move F)
    (hy : ∀ j t, y = .start j t → w.runs.length = i → w.Starts ρ j t → (honest t.old).head? ≠ some j) :
    answer ρ S (μ.at i own) y w = answer ρ S μ y w :=
  answer_congr ρ S _ (Moulin.Engine.answer_at own y hy)
theorem earns_at {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (own : Code G) (hi : i < w.runs.length) (A : Att F α) (u) :
    earns H U ρ S (μ.at i own) φ A w u = earns H U ρ S μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret]
  | coin n f ih => rw [earns_coin, earns_coin]; exact congrArg _ (funext fun c => ih c hi u)
  | ask y K ih =>
    rw [earns_ask, earns_ask, lawMove, answer_at own y fun _ _ _ h => (hi.ne' h).elim]
    exact mean_congr _ fun r hr => ih _ (hi.trans_le (moves_of_law hr).length) _
end MoulinUnaided.Engine.Shared
