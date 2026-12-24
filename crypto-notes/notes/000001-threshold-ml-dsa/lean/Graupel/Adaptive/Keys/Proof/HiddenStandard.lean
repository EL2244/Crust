import Graupel.Adaptive.Keys.Proof.Standard
import Graupel.Adaptive.Keys.Statement.HiddenCorollaries
/-! # With hidden keys: standard problems in the bounds -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Common Common.Threshold
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
theorem boundsWith {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms)
    (f : ∀ B, World.rom.nma65 true B ≤ y B) (costs : Costs) {S : Source} {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B)
    (h : Bounds D table Correct) : BoundsWith x y D table Correct := fun E F T N A ε qH M t tn n e ok b => by
  intro limit
  have rises (rel : Bool) {ε : ℝ} (e : 0 ≤ ε) : Hidden.limit F T N A D table rel ε qH M ≤ limit rel ε := by
    obtain ⟨m, -, k⟩ := (Solver.names E F T N rel).1 S D A
    have asks : Asks ((Solver.generator D F T N rel).run A ()) (2 ^ 64) := by
      rw [Solver.run_generator]; exact ((costs E F T N rel).2.2 S D A qH M t tn n b).1
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Hidden.limit
    dsimp only
    rw [m, k]
    exact (Graupel.Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (by unfold calls; positivity) e
      (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg c ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (f _) c)).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E F T N A ε qH M t tn n e ok b
  exact ⟨a1.trans (rises false e), a2.trans (rises true e), a3.trans (rises true e), a4.trans (rises true e),
    a5.trans (rises true (by positivity))⟩
attribute [local irreducible] Ideal.table in
theorem fromStandard (costs : Costs) (a : AfterIdeal) : FromStandard := fun x u => by
  unfold AfterIdeal at a
  have all {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) := boundsWith u f costs ideal_nonneg a
  exact ⟨fun _ v => all (Top.key_term v), fun passes pre S low high => all fun B => Graupel.Ending.toStock B passes pre S low high⟩
end Graupel.Adaptive.After.Hidden
