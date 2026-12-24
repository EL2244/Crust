import Graupel.Proof.StrongCorollaries
import Graupel.Proof.Tamper.Main
import Graupel.Proof.Tamper.Release.Main
import Graupel.Proof.Tamper.Release.Tied
import Graupel.Statement.Tamper.Corollaries
/-! # Graupel after a tampered key generation: standard problems in the bounds -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (own_messages)
open Graupel.Top (calls_nonneg)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (c : Count)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
theorem telling_asks : Asks ((c.telling F T N C).run A ()) (2 ^ 64) := by
  have a : Asks ((Solver.generator F T N C).run A ()) (2 ^ 64) := by rw [Solver.run_generator]; exact blocks_asks _
  have b : Asks ((Release.Solver.generator F T N C).run A ()) (2 ^ 64) := by
    rw [Release.Solver.run_generator]; exact Release.blocks_asks _
  cases c
  exacts [a, b, b, b]
theorem terms_opened : machinery F T N C A = Count.staying F T N C A .opened +
      advantage generator ((Count.telling F T N C .opened).run A ()) ∧
    core F T N C A = Count.factor .opened * World.rom.nma65 true ((Count.forging F T N C .opened).run A) :=
  let ⟨m, k⟩ := Solver.named E F T N C A; ⟨m.trans (add_right_comm ..), k.trans (one_mul _).symm⟩
theorem terms_released : Release.machinery F T N C A = Count.staying F T N C A .released +
      advantage generator ((Count.telling F T N C .released).run A ()) ∧
    Release.core F T N C A = Count.factor .released * World.rom.nma65 true ((Count.forging F T N C .released).run A) :=
  let ⟨m, k⟩ := Release.Solver.named E F T N C A; ⟨m.trans (add_right_comm ..), k⟩
theorem itself : UnforgeableWith (advantage generator) (World.rom.nma65 true) := fun c E F T N C ε A qH M tn n few e ok b => by
  obtain ⟨m, k⟩ := terms_opened F T N C A; obtain ⟨m', k'⟩ := terms_released F T N C A
  cases c
  · exact m ▸ k ▸ classical_of hops E F T N C ε A qH M tn n few e ok b
  · have := (Release.answered_of Release.hops).1 E F T N C ε A qH M tn n few e ok b
    rwa [m', k', Nat.cast_one, one_mul] at this
  · have := Release.classical_of Release.hops E F T N C ε A qH M tn n few e ok b
    rwa [m', k', Nat.cast_one, one_mul] at this
  · have := (Release.clear_of Release.hops).1 E F T N C ε A qH M tn n few e ok b
    rwa [m', k', Nat.cast_ofNat] at this
theorem quantumItself : QuantumUnforgeableWith (advantage generator) (World.rom.nma65 true) :=
  fun c E F T N C ε B q d h M tn n few e ok caps b => by
  obtain ⟨m, k⟩ := terms_opened F T N C B.shadow; obtain ⟨m', k'⟩ := terms_released F T N C B.shadow
  cases c
  · have := quantum_of hops E F T N C ε B q d h M tn n few e ok caps b
    dsimp only at this
    rwa [m, k] at this
  · have := (Release.answered_of Release.hops).2 E F T N C ε B q d h M tn n few e ok caps b
    dsimp only at this
    rwa [m', k', Nat.cast_one, one_mul] at this
  · have := Release.quantum_of Release.hops E F T N C ε B q d h M tn n few e ok caps b
    dsimp only at this
    rwa [m', k', Nat.cast_one, one_mul] at this
  · have := (Release.clear_of Release.hops).2 E F T N C ε B q d h M tn n few e ok caps b
    dsimp only at this
    rwa [m', k', Nat.cast_ofNat] at this
/-- Larger terms for the generator and the key give larger bounds. -/
theorem rises (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let g := (c.telling F T N C).run A (); let B := (c.forging F T N C).run A
    let s := c.staying F T N C A; let o := c.outer F T N C A
    bound n (c.error ε) o (s + advantage generator g) (c.factor * World.rom.nma65 true B) ≤ bound n (c.error ε) o (s + x g) (c.factor * y B) ∧
    quantumBound n (c.error ε) o (s + advantage generator g) (c.factor * World.rom.nma65 true B) ≤
      quantumBound n (c.error ε) o (s + x g) (c.factor * y B) := by
  have k : 0 ≤ c.factor := by cases c <;> unfold Count.factor <;> positivity
  refine Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 (by cases c <;> unfold Count.error <;> positivity) (add_nonneg ?_ (abs_nonneg _))
    (mul_nonneg k ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl (add_le_add le_rfl (Top.generator_term u _ (telling_asks F T N C A c)))
    (mul_le_mul_of_nonneg_left (f _) k)
  cases c <;> exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
theorem unforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun c E F T N C ε A qH M tn n few e ok b => (itself c E F T N C ε A qH M tn n few e ok b).trans
    (rises F T N C A c u f (calls_nonneg _ M) e).1
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), fun c E F T N C ε B q d h M tn n few e ok caps b =>
    (quantumItself c E F T N C ε B q d h M tn n few e ok caps b).trans
      (rises F T N C B.shadow c u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) e).2⟩,
    fun passes pre S low high => unforgeableWith u fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun c E F T N C M => by
  have profile : (c.forging F T N C).Profile (isOracle F T N) (fun _ => true) (max · 2) := by
    have b := Release.Solver.profile_forger F T N C
    cases c
    exacts [Solver.profile_forger F T N C, b, b, b]
  have forger {A : Adversary F T N} (sends : Sends (isOracle F T N) A M) : ∃ n, n + 8 ≤ 2 ^ 23 * (M + 2) ∧
      Graupel.Solver.Counted (c.forging F T N C) (isOracle F T N) (fun _ => true) A 2 n := by
    have a := Solver.counted_forger F T N C sends
    have b := Release.Solver.counted_forger F T N C sends
    cases c
    exacts [⟨_, by omega, a⟩, ⟨_, by omega, b⟩, ⟨_, by omega, b⟩, ⟨_, by omega, b⟩]
  refine ⟨fun A qH b => Standard.few (forger fun x => (b x).2) profile (fun x => (b x).1) (telling_asks F T N C A c),
    fun B q d h caps sends => Standard.solved caps (forger sends) profile ?_ (telling_asks F T N C B.shadow c)⟩
  have told := Solver.told_central F T N C sends
  have told' := Release.Solver.told_central F T N C sends
  have a := Solver.below (Solver.below (Solver.counted_central F T N C sends) told core_stepped.1 rfl)
    (own_messages core_stepped.1.1 core_stepped.2 told) blocks_stepped rfl
  have b := Solver.below (Solver.below (Release.Solver.counted_central F T N C sends) told' core_stepped.1 rfl)
    (own_messages core_stepped.1.1 core_stepped.2 told') Release.blocks_stepped rfl
  cases c
  exacts [⟨_, by omega, a⟩, ⟨_, by omega, b⟩, ⟨_, by omega, b⟩, ⟨_, by omega, b⟩]
end Graupel.Tamper
