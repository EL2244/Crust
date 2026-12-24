import Graupel.Adaptive.Keys.Proof.Numbers
import Graupel.Adaptive.Keys.Statement.Corollaries
import Graupel.Adaptive.Whole.Standard
/-! # After influenced keys and in the clear: standard problems in the bounds -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Common Common.Threshold
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
variable {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B)
include u f
theorem boundsWith (costs : Costs) {S : Source} {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (h : Bounds D table Correct) :
    BoundsWith x y D table Correct := fun E F T N A ε qH M t tn n e ok b => by
  intro limit
  have rises (rel : Bool) {ε : ℝ} (e : 0 ≤ ε) : After.limit F T N A D table rel ε qH M ≤ limit rel ε := by
    obtain ⟨m, -, k⟩ := (Solver.names E F T N rel).1 S D A
    have asks : Asks ((Solver.generator D F T N rel).run A ()) (2 ^ 64) := by
      rw [Solver.run_generator]; exact ((costs E F T N rel).2.2 S D A qH M t tn n b).1
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold After.limit
    dsimp only
    rw [m, k]
    exact (Graupel.Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (by unfold calls; positivity) e
      (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg c ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (f _) c)).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E F T N A ε qH M t tn n e ok b
  exact ⟨a1.trans (rises false e), a2.trans (rises true e), a3.trans (rises true e), a4.trans (rises true e),
    a5.trans (rises true (by positivity))⟩
theorem clearWith (h : InClear) : ClearWith x y := fun E F T N A ε qH M t tn n e ok b => by
  have a := (unforgeableWith u f E F T N A ε qH M t tn n e ok b).2.2
  have c := (abs_le.1 (h E F T N A ε qH M t tn n e ok b).1).2
  simp only [if_true] at a
  unfold bound at *
  linarith
omit u f
theorem dealt_nonneg (rel B) : 0 ≤ Dealt.table rel B := by unfold Dealt.table advantage; positivity
theorem ideal_nonneg (rel B) : 0 ≤ Ideal.table rel B := by unfold Ideal.table advantage; positivity
attribute [local irreducible] Dealt.table Ideal.table in
theorem fromStandard (costs : Costs) (a : Altered) (b : AfterIdeal) (c : InClear) : FromStandard := fun x u => by
  unfold Altered at a; unfold AfterIdeal at b
  have all {y} (f : ∀ B, World.rom.nma65 true B ≤ y B) : AllWith x y := by
    have a' := boundsWith u f costs dealt_nonneg a
    have b' := boundsWith u f costs ideal_nonneg b
    unfold AllWith
    exact ⟨a', b', clearWith u f c⟩
  exact ⟨fun _ v => all (Top.key_term v), fun passes pre S low high => all fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers (costs : Costs) : StandardSolvers := fun S D E F T N A qH M rel t tn n b =>
  have c := (costs E F T N rel).2.2 S D A qH M t tn n b
  have blocks : Asks ((Solver.generator D F T N rel).run A ()) (2 ^ 64) := by rw [Solver.run_generator]; exact c.1
  few (fun k => by rw [Solver.run_forger]; exact c.2.2 k) blocks
end Graupel.Adaptive.After
