import Common.Hops.Proof.LawComp
import Graupel.Flat.Statement.Solvers
/-! # Flat Graupel: the solvers as composed layers -/
namespace Graupel.Flat.Solver
open Common Common.Hop Graupel.Flat.Signer
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
set_option exponentiation.threshold 400
theorem run_central : (central F T N C).run A = Flat.central F T N C A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless F T N C).run A = Flat.tableless F T N C A :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks F T N C).run A = Flat.freshBlocks F T N C A :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C).run A = (Signer.toOpening caps F.name).run (Flat.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_circular : (circular F T N C).run A = (Signer.toCircular caps F.name).run (Flat.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_generator : (generator F T N C).run A = (toBlocks caps).run (Flat.tableless F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_last : (last F T N C).run A = (toLast caps).run (Flat.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem run_lock (m) : (lock F T N C m).run A = (Lock.reduction (setting caps) m.castSucc).run
    ((toLock caps).run (Flat.freshBlocks F T N C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_unlock : (unlock F T N C).run A = (toUnlock caps).run (Flat.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem run_forger : (forger F T N C).run A = (Signer.toForger caps).run (Flat.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem solvers_named : Named := fun _ F T N C A => by
  simp only [run_opening, run_circular, run_generator, run_last, run_lock, run_unlock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Graupel.Flat.Solver
