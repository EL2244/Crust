import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Witness.Runs.Spec
open Common.Hop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

instance (z : Ora) : Countable z.Ans := by cases z <;> infer_instance

theorem game_chance_mono {α : Type} {last last' : α → State G → X Bool}
    (h : ∀ O a s, fixed O (last a s) true ≤ fixed O (last' a s) true) (A : Adversary G α) :
    (game last).chance A ≤ (game last').chance A := by
  have := (@fixes _ _ _ _ _ _ _ Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last a z.2) A).2.2
    (play (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last a z.2) A)
    (play (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last' a z.2) A) (pure false) 1 0
    ENNReal.one_ne_top ENNReal.zero_ne_top fun O => by
      rw [play, play, pure_bind, pure_bind, fixed_run (l := fun (a : α) (z : GameState G) => last a z.2),
        fixed_run (l := fun (a : α) (z : GameState G) => last' a z.2),
        one_mul, add_zero]
      exact le_add_right (mean_mono _ fun r _ => h O r.1 r.2.2)
  simpa only [game, chance_on, lazy_pure, ENNReal.toReal_one, one_mul, PMF.pure_apply, Bool.true_eq_false, if_false,
    ENNReal.toReal_zero, add_zero] using this

theorem odds_mono (B : Cheaters G) (n : ℕ) {bad bad' : RunSummary G → Prop} (h : ∀ y, bad y → bad' y) : odds B n bad ≤ odds B n bad' := by
  unfold odds
  refine game_chance_mono (fun O y s => ?_) _
  by_cases hb : bad y ∧ ∃ j, (j, y.1) ∈ s.reports
  · have hb' : bad' y ∧ ∃ j, (j, y.1) ∈ s.reports := ⟨h y hb.1, hb.2⟩
    simp [hb, hb']
  · simp [hb, fixed_pure]

theorem named_of_misfit (h : Misfit) : Named := by
  obtain ⟨G, B, n, hG, hpos⟩ := h
  refine ⟨G, B, n, hG, lt_of_lt_of_le hpos (odds_mono B n fun y hy => ?_)⟩
  obtain ⟨x, hx, hn, -, -, hC⟩ := hy
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨x, hx, i, hi, hC i hi⟩
end MoulinMajority.Witness
