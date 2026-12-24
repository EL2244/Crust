import Common.Hops.Proof.LawComp
import Graupel.Adaptive.Whole.Statement.Solvers
/-! # The composed layers give the named advantages -/
namespace Graupel.Adaptive.Solver
open Common Common.Hop Graupel.Falls Graupel.Proof
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) (A : Adversary F T N)
theorem run_central : (central F T N).run A = Adaptive.central F T N A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless F T N).run A = Signer.tableless (Adaptive.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_fresh : (freshBlocks F T N).run A = Signer.freshBlocks (Adaptive.central F T N A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N A))
theorem run_opening : (opening F T N rel).run A = (Signer.toOpening rel).run (Adaptive.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_circular : (circular F T N rel).run A = (Signer.toCircular rel).run (Adaptive.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_generator : (generator F T N rel).run A = (Signer.toBlocks caps engine rel).run (Signer.tableless (Adaptive.central F T N A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N A))
theorem run_lock (m) : (lock F T N rel m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((Signer.toLock caps engine rel).run (Signer.freshBlocks (Adaptive.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N A))))
theorem run_forger : (forger F T N rel).run A =
    (Signer.toForger rel).run ((Signer.late caps engine).run (Signer.freshBlocks (Adaptive.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N A))))
theorem named : Named := fun _ F T N rel A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
end Graupel.Adaptive.Solver
