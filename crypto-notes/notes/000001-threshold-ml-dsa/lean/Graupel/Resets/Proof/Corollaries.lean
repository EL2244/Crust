import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.KeySeed.Proof
import Graupel.Proof.StrongCorollaries
import Graupel.Resets.Proof.Solvers
import Graupel.Resets.Statement.Corollaries
/-! # Graupel under copies: standard problems in the bound, and the dealer on seeds -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Proof.Text (map_twice map_then then_map then_assoc)
variable {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem unforgeableWith (h : Unforgeable) (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E F T N C ε A qH M k tn most c e ok b => by
  intro B
  have g : Signer.advGenerator k.late B ≤ x ((Solver.generator F T N C k.late).run A ()) := by
    rw [Solver.run_generator]; exact Top.generator_term u _ (Signer.asks_blocks _ _)
  have z : Signer.advForgery k.late B ≤ y ((Solver.forger F T N C k.late).run A) := by rw [Solver.run_forger]; exact f _
  have n : 0 ≤ calls qH M := by unfold calls; positivity
  have m : 0 ≤ Signer.machinery k.late B :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
  have z0 : 0 ≤ Signer.advForgery k.late B := ENNReal.toReal_nonneg
  refine (h E F T N C ε A qH M k tn most c e ok b).trans ?_
  have r : (0 : ℝ) ≤ if k.late then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
  exact (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n e m (mul_nonneg r z0) le_rfl le_rfl le_rfl
    (by unfold Signer.machinery; linarith) (mul_le_mul_of_nonneg_left z r)).1
theorem fromStandard (h : Unforgeable) : FromStandard := fun _ u =>
  ⟨fun _ v => unforgeableWith h u (Top.key_term v),
    fun passes pre S low high => unforgeableWith h u fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem keyed_eq {E : Evaluator} (F : Primitives E) (T N C k B) : (fromKeys F T N C k).chance B = forge F T N C k B := by
  rw [KeySeed.Keyed.chance, forge, game, chance_on]
  erw [Falls.Mirror.pr_eq]
  simp only [fromKeys, play, opening, deal, via_self, then_map, map_then, then_assoc, verdict, map_twice,
    pure_bind, Bool.decide_eq_true]
  rfl
theorem seeded (h : Unforgeable) : Seeded := fun E F T N C k => ⟨keyed_eq F T N C k, fun ε A qH qS M D tn most few pos right caps hq =>
  ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans
    (add_le_add ((keyed_eq ..).trans_le (h E F T N C ε _ qH M k tn most few pos right caps)) le_rfl)⟩
end Graupel.Resets
