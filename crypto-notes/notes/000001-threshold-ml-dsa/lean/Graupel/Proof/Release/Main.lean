import Graupel.Proof.Release.Agrees
import Graupel.Proof.Release.EndAll
import Graupel.Proof.Release.Join
import Graupel.Proof.Release.Known
import Graupel.Proof.Release.Mirror
import Graupel.Proof.Release.Mus
import Graupel.Proof.Release.Outer
import Graupel.Proof.Release.Reading
import Graupel.Proof.Release.SignCore
import Graupel.Proof.Release.SignLabel
import Graupel.Proof.Release.SignLock
import Graupel.Proof.Release.SignRows
import Graupel.Proof.Release.SignSet
import Graupel.Proof.Release.Solvers
import Graupel.Proof.Release.Upward
import Graupel.Proof.Release.Waits
import Graupel.Proof.StrongCorollaries
import Graupel.Statement.Release.Corollaries
/-! # Graupel: unforgeability counted at a true release, and standard problems in its bounds -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (own_messages)
open Graupel.Solver (shaped_profile)
open Graupel.Top (calls_nonneg)
theorem hops : Hops := ⟨outer, mus, mirrors, upward, waits, agrees, fresh, relayed, hop5, known, rows, hop12, hop7, hop8, hop9,
  hop10, hop13, hop14, hop15, ending⟩
theorem unforgeable : UnforgeableAtRelease := classical_of (hops)
theorem quantumUnforgeable : QuantumUnforgeableAtRelease := quantum_of (hops)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
theorem generator_asks : Asks ((Solver.generator F T N C).run A ()) (2 ^ 64) :=
  (congrFun (Solver.run_generator F T N C A) ()).symm ▸ asks_blocks F T N C A
theorem terms (h : x ∈ generatorTerms) : 0 ≤ machinery F T N C A ∧
    advGenerator F T N C A ≤ x ((Solver.generator F T N C).run A ()) ∧
    advForgery F T N C A = World.rom.nma65 true ((Solver.forger F T N C).run A) :=
  let ⟨_, _, g, _, f⟩ := Solver.named E F T N C A
  ⟨add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _),
    g.trans_le (Top.generator_term h _ (generator_asks F T N C A)), f⟩
theorem unforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E F T N C ε A qH M tn most c e ok b => let ⟨m, g, k⟩ := terms F T N C A u
  (unforgeable E F T N C ε A qH M tn most c e ok b).trans
    (Top.rises (calls_nonneg _ M) e m ENNReal.toReal_nonneg g (k.trans_le (f _))).1
set_option exponentiation.threshold 600 in
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), fun E F T N C ε B q d h M tn most c e ok caps b =>
    let ⟨m, g, k⟩ := terms F T N C B.shadow u
    (quantumUnforgeable E F T N C ε B q d h M tn most c e ok caps b).trans
      (Top.rises (add_nonneg (by positivity) (calls_nonneg _ M)) e m ENNReal.toReal_nonneg g (k.trans_le (Top.key_term v _))).2⟩,
    fun passes pre S low high => unforgeableWith u fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun E F T N C M => by
  obtain ⟨core, -⟩ := Sign.profiles caps engine
  have last := blocks_shaped caps engine
  refine ⟨fun A qH b => Standard.few ⟨_, by omega, Solver.counted_forger F T N C fun x => (b x).2⟩
    (Solver.profile_forger F T N C) (fun x => (b x).1) (generator_asks F T N C A), fun B q d h caps' sends => ?_⟩
  have told := Solver.told_central F T N C sends
  exact Standard.solved caps' ⟨_, by omega, Solver.counted_forger F T N C sends⟩ (Solver.profile_forger F T N C)
    ⟨_, by omega, ((Solver.counted_central F T N C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile last) rfl last.2⟩ (generator_asks F T N C B.shadow)
end Graupel.Release
