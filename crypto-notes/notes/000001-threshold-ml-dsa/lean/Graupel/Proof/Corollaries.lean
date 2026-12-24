import Graupel.Statement.Corollaries
import Graupel.Proof.Top.Main
import Graupel.Proof.LastMessage.Main
import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Witness.Bound
import Graupel.Ending.Main
import Graupel.Generator.Blocks.Main
/-! The bounds rise with each term, so upper bounds on the terms may be put in. -/
noncomputable section
namespace Graupel.Top
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (m : Moment)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem calls_nonneg (qH M : ℕ) : 0 ≤ calls qH M := by unfold calls; positivity
theorem factor_nonneg : 0 ≤ factor m := by cases m <;> unfold factor <;> positivity
theorem machinery_nonneg : 0 ≤ staying F T N C A m + advantage generator ((telling F T N C m).run A ()) := by
  refine add_nonneg ?_ (abs_nonneg _)
  cases m <;> exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
/-- The reduction to the generator asks for at most `2 ^ 64` blocks, whatever the adversary does. -/
theorem telling_asks : Asks ((telling F T N C m).run A ()) (2 ^ 64) := by
  cases m
  · exact (congrFun (Solver.run_generator F T N C A) ()).symm ▸ asks_blocks F T N C A
  · exact (congrFun (LastMessage.Solver.run_generator F T N C A) ()).symm ▸ LastMessage.asks_blocks F T N C A
/-- The terms of the two main claims, in the form of the corollaries. -/
theorem terms_opened : advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A =
      staying F T N C A .opened + advantage generator ((telling F T N C .opened).run A ()) ∧
    advForgery F T N C A = factor .opened * World.rom.nma65 true ((forging F T N C .opened).run A) :=
  let ⟨_, _, g, _, f⟩ := Solver.named E F T N C A
  ⟨(add_right_comm ..).trans (congrArg _ g), f.trans (one_mul _).symm⟩
theorem terms_answered : LastMessage.machinery F T N C A =
      staying F T N C A .answered + advantage generator ((telling F T N C .answered).run A ()) ∧
    2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A = factor .answered * World.rom.nma65 true ((forging F T N C .answered).run A) :=
  let ⟨_, _, g, _, f⟩ := LastMessage.Solver.named E F T N C A
  ⟨(add_right_comm ..).trans (congrArg _ g), congrArg _ f⟩
theorem itself : UnforgeableWith (advantage generator) (World.rom.nma65 true) := fun m E F T N C ε A qH M tn n c e ok b => by
  cases m
  · rw [← (terms_opened F T N C A).1, ← (terms_opened F T N C A).2]
    exact unforgeable E F T N C ε A qH M tn n c e ok b
  · rw [← (terms_answered F T N C A).1, ← (terms_answered F T N C A).2]
    exact unforgeableAtLastMessage E F T N C ε A qH M tn n c e ok b
theorem quantumItself : QuantumUnforgeableWith (advantage generator) (World.rom.nma65 true) :=
  fun m E F T N C ε B q d h M tn n c e ok caps sends => by
  intro A
  cases m
  · rw [← (terms_opened F T N C A).1, ← (terms_opened F T N C A).2]
    exact quantumUnforgeable E F T N C ε B q d h M tn n c e ok caps sends
  · rw [← (terms_answered F T N C A).1, ← (terms_answered F T N C A).2]
    exact quantumUnforgeableAtLastMessage E F T N C ε B q d h M tn n c e ok caps sends
theorem unforgeableWith (g : ∀ D, Asks D (2 ^ 64) → advantage generator D ≤ x D) (f : ∀ B, World.rom.nma65 true B ≤ y B) :
    UnforgeableWith x y := fun m E F T N C ε A qH M tn n c e ok b => (itself m E F T N C ε A qH M tn n c e ok b).trans
  (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (calls_nonneg qH M) e (machinery_nonneg F T N C A m)
    (mul_nonneg (factor_nonneg m) ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
    (add_le_add le_rfl (g _ (telling_asks F T N C A m))) (mul_le_mul_of_nonneg_left (f _) (factor_nonneg m))).1
theorem quantumUnforgeableWith (g : ∀ D, Asks D (2 ^ 64) → advantage generator D ≤ x D)
    (f : ∀ B, World.rom.nma65 true B ≤ y B) : QuantumUnforgeableWith x y :=
  fun m E F T N C ε B q d h M tn n c e ok caps sends => (quantumItself m E F T N C ε B q d h M tn n c e ok caps sends).trans
  (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (add_nonneg (by positivity) (calls_nonneg _ M)) e (machinery_nonneg F T N C _ m)
    (mul_nonneg (factor_nonneg m) ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
    (add_le_add le_rfl (g _ (telling_asks F T N C _ m))) (mul_le_mul_of_nonneg_left (f _) (factor_nonneg m))).2
theorem generator_le (D : Generator.Blocks.Teller) (h : Asks D (2 ^ 64)) : advantage generator D ≤ advLwe D :=
  have g := Generator.Blocks.from_lwe D
  (g.1 h).trans_le g.2.2.1
theorem fromLattices : FromLattices := unforgeableWith (fun _ _ => le_rfl) Ending.toLattices
theorem fromStock : FromStock := fun L pre S low high =>
  unforgeableWith (fun _ _ => le_rfl) fun B => Ending.toStock B L pre S low high
theorem fromLwe : FromLwe := unforgeableWith generator_le fun _ => le_rfl
theorem fromLweAndLattices : FromLweAndLattices := unforgeableWith generator_le Ending.toLattices
theorem quantumFromLattices : QuantumFromLattices := quantumUnforgeableWith (fun _ _ => le_rfl) Ending.toLattices
theorem quantumFromLweAndLattices : QuantumFromLweAndLattices := quantumUnforgeableWith generator_le Ending.toLattices
end Graupel.Top
