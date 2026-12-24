import Sylvanite.Spec.Code.Uc
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Spec.Uc.DataSealed
import Sylvanite.Proof.Math.Uc.TieFamily
/-! The real world of the simulation claims for code/core/src/api.rs. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

variable {D id}
theorem ucReal_eq (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec) (twice h) :
    @ucReal _ _ _ D id twice h = fun {_} lim E => Uc.real (D.spec.mapLeak noAttempt) lim E true := by
  funext free lim E
  exact Uc.real_family Model.Slices.rom (fun O => (r O (h O) twice).some) lim E true

section
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
  {k : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c k)) (id : U8)
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (n : Numbers)

variable {D id n} (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec)
include r

theorem simulates (s : D.Simulates noAttempt
    (fun lim E => Uc.real (D.spec.mapLeak noAttempt) lim E true) n) : Simulates D id n :=
  fun twice h => (congrArg (D.Simulates noAttempt · n) (ucReal_eq r twice h)).mpr s
theorem simulatesVerifiable (s : D.SimulatesVerifiable noAttempt
    (fun lim E => Uc.real (D.spec.mapLeak noAttempt) lim E true) n) : SimulatesVerifiable D id n :=
  fun twice h => (congrArg (D.SimulatesVerifiable noAttempt · n) (ucReal_eq r twice h)).mpr s
theorem simulatesSealed (s : D.SimulatesSealed noAttempt
    (fun lim E => Uc.real (D.spec.mapLeak noAttempt) lim E true) n) : SimulatesSealed D id n :=
  fun twice h => (congrArg (D.SimulatesSealed noAttempt · n) (ucReal_eq r twice h)).mpr s
omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
theorem frugal (s : D.Frugal noAttempt fun lim E => Uc.real (D.spec.mapLeak noAttempt) lim E true) :
    Frugal D id :=
  fun twice h => (congrArg (D.Frugal noAttempt ·) (ucReal_eq r twice h)).mpr s
end

end Sylvanite.Impl.Code
