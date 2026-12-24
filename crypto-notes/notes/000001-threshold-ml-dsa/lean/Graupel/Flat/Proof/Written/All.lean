import Common.Ladder.Main
import Graupel.Flat.Proof.Costs.Join
import Graupel.Flat.Proof.Rejects.Corollaries
import Graupel.Flat.Proof.Written.Count
import Graupel.Flat.Proof.Written.Key
/-! # Flat Graupel: the bound with the step to MLWE taken first -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof.Sign (Caps)
open Graupel.Flat.Signer Graupel.Flat.Signer.End

/-- The game on a stock key and the game on a uniform t differ by the solver's advantage. -/
theorem Signer.plain_key (C : Caps) (B) : (plain C).chance B =
    (plainOn C fun _ => unif _).chance B + World.rom.mlwe65 (curry ((toKey C).run B)) := by
  rw [plain_eq, key_eq, key_eq]
  generalize (toKey C).run B = D
  refine Eq.trans ?_ (add_sub_cancel ..).symm
  refine Ladder.Same.pr (Ladder.Same.right _ fun a => ?_) _
  exact Ladder.Same.sample_map Stock.key (Common.image a.2) fun t => D (a, t)
theorem Signer.uniform_le (B) : accepted (fun _ => unif _) B ≤ World.rom.stmsis65 (Ladder.toStmsis .rom true B) :=
  Ladder.uniform_le Ladder.Main.worlds.1.1 true 55 B
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 600 in
theorem asWritten (h : Hops) : AsWritten := fun E F T N C A qH M b => by
  refine ⟨fun ε tn most few pos right => ?_, fun a t => ⟨Count.keySolver C b a t, Count.targetSolver C b a t⟩⟩
  obtain ⟨-, -, -, lower, hinted⟩ := h.through E F T N C A qH M b
  have s0 : 0 ≤ World.rom.stmsis65 (targetSolver F T N C A) := ENNReal.toReal_nonneg
  have y0 := add_nonneg (abs_nonneg (World.rom.mlwe65 (keySolver F T N C A)))
    (mul_nonneg (rpow_nonneg zero_le_two (1.21 : ℝ)) s0)
  refine (ended h b tn most few pos right y0 ?_).trans
    (bound_mono (by unfold calls; positivity) (machinery_nonneg F T N C A) y0 ?_ le_rfl)
  · intro m
    have a := ending_uniform h.spread h.parts caps _ _ sized lower hinted
    have c : _ ≤ _ * World.rom.stmsis65 (targetSolver F T N C A) := mul_le_mul Numbers.unseen_le (Signer.uniform_le _)
      ENNReal.toReal_nonneg (rpow_nonneg zero_le_two _)
    have d := le_abs_self (World.rom.mlwe65 (keySolver F T N C A))
    have e : (1 / 2 ^ 198 : ℝ) ≤ m / 2 ^ 512 + 1 / 2 ^ 197 := le_add_of_nonneg_of_le (by positivity) (by norm_num)
    rw [plain_key, ← keySolver]
    rw [mul_add] at a
    linarith
  · have := generator_le h.costs E F T N C A qH M b
    unfold machinery staying; linarith
end Graupel.Flat
