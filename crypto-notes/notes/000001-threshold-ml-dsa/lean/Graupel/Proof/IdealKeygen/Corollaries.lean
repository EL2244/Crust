import Graupel.Proof.IdealKeygen.Join
import Graupel.Proof.StrongCorollaries
import Graupel.Statement.IdealKeygen.Corollaries
/-! # Graupel after the ideal key generation: standard problems in the bounds -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (own_messages)
open Graupel.Top (calls_nonneg)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
theorem telling_asks : Asks ((Solver.generator F T N C).run A ()) (2 ^ 64) := by rw [Solver.run_generator]; exact blocks_asks _
theorem rises (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let a := staying F T N C A + x ((Solver.generator F T N C).run A ()); let b := 2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A)
    bound n ε (outer F T N C A) (machinery F T N C A) (core F T N C A) ≤ bound n ε (outer F T N C A) a b ∧
    quantumBound n ε (outer F T N C A) (machinery F T N C A) (core F T N C A) ≤ quantumBound n ε (outer F T N C A) a b := by
  obtain ⟨m, k⟩ := Solver.named E F T N C A
  obtain ⟨-, r, l, s, c, -⟩ := signs F T N C A
  refine Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 e (s ▸ add_nonneg r l) c le_rfl le_rfl le_rfl
    ((m.trans (add_right_comm ..)).trans_le (add_le_add le_rfl (Top.generator_term u _ (telling_asks F T N C A))))
    (k.trans_le (mul_le_mul_of_nonneg_left (f _) (by positivity)))
theorem fromStandard : FromStandard := fun x u => by
  have classical {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y := fun E F T N C ε A qH M tn n few e ok b =>
    (unforgeable E F T N C ε A qH M tn n few e ok b).trans (rises F T N C A u f (calls_nonneg _ M) e).1
  exact ⟨fun _ v => ⟨classical (Top.key_term v), fun E F T N C ε B q d h M tn n few e ok caps b =>
    (quantumUnforgeable E F T N C ε B q d h M tn n few e ok caps b).trans
      (rises F T N C B.shadow u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) e).2⟩,
    fun passes pre S low high => classical fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun E F T N C M => by
  have profile := Solver.profile_forger F T N C
  have forger {A : Adversary F T N} (sends : Sends (isOracle F T N) A M) : ∃ n, n + 8 ≤ 2 ^ 23 * (M + 2) ∧
      Graupel.Solver.Counted (Solver.forger F T N C) (isOracle F T N) (fun _ => true) A 2 n :=
    have a := Solver.counted_forger F T N C sends; ⟨_, by omega, a⟩
  refine ⟨fun A qH b => Standard.few (forger fun x => (b x).2) profile (fun x => (b x).1) (telling_asks F T N C A),
    fun B q d h caps sends => Standard.solved caps (forger sends) profile ?_ (telling_asks F T N C B.shadow)⟩
  have told := Solver.told_central F T N C sends
  have b := Tamper.Solver.below (Tamper.Solver.below (Solver.counted_central F T N C sends) told core_stepped rfl)
    (own_messages core_stepped.1 core_sends told) blocks_stepped rfl
  exact ⟨_, by omega, b⟩
end Graupel.IdealKeygen
