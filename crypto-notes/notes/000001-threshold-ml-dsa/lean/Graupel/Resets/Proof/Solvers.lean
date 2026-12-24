import Common.Hops.Proof.LawComp
import Graupel.Resets.Statement.Solvers
/-! # The composed layers give the named advantages -/
namespace Graupel.Resets.Solver
open Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Adaptive
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (rel : Bool) (A : Adversary E)
theorem run_central : (central F T N C).run A = Resets.central F T N C A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless F T N C).run A = Signer.tableless (Resets.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks F T N C).run A = Signer.freshBlocks (Resets.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C rel).run A = (Signer.toOpening rel).run (Resets.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_circular : (circular F T N C rel).run A = (Signer.toCircular rel).run (Resets.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_generator : (generator F T N C rel).run A =
    (Signer.toBlocks caps engine rel).run (Signer.tableless (Resets.central F T N C A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C rel m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((Signer.toLock caps engine rel).run (Signer.freshBlocks (Resets.central F T N C A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C rel).run A =
    (Signer.toForger rel).run ((Signer.late caps engine).run (Signer.freshBlocks (Resets.central F T N C A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem named : Named := fun _ F T N C rel A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
end Graupel.Resets.Solver
