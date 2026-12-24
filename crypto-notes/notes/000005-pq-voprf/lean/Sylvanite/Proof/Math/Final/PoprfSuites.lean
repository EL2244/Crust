import Sylvanite.Proof.Math.Final.PoprfMain
import Sylvanite.Proof.Math.Final.PoprfLeft
import Sylvanite.Proof.Math.Final.PoprfStrings
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Final.Kdf
import Sylvanite.Proof.Math.Final.ZeroSuites
/-! The hypotheses of the POPRF theorems hold for Sylvanite. -/
open ENNReal
namespace Sylvanite.Final.Setting
open Model Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)]

theorem lastStep (hL : T.Lens) (exact) :
    T.sch.LastStep T.lst T.sim T.model T.Ok isH2 exact (2 ^ num(digestBits))⁻¹ :=
  ⟨T.pointwise, T.local_h2, T.apart, T.patch, fun _ h => lastLaws h, fun _ _ => sessionLaw hL exact⟩

omit [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)]

theorem cores (hL : T.Lens) (hK : T.KdfApart) (hp : 2 ^ num(fpBits) ≤ P.p) (ht : P.keyTries = 256) {εS}
    (hS : T.sch.SimCore T.sim T.model εS) {cKey cLoad cBlind cEval cFin cVal}
    (hC : T.sch.Costs T.sim cKey cLoad cBlind cEval cFin cVal) :
    T.sch.Cores T.lst T.sim T.model T.Ok (echo T.W T.Good) cKey cLoad cBlind cEval cFin cVal 0
      (fun qH u => ((qH + u) * u : ℕ) / 2 ^ num(digestBits)) εS zeroBound (1 / 2 ^ num(digestBits - 23)) where
  kdf := T.kdfCore _ hK
  sim := hS
  zero := T.zeroCore hp
  name := FreshCore.name (fun _ => rfl) (T.freshCore_closed ht _ (attempts_keyGen _))
  start _ _ := startLaw
  loads _ _ := (honestLaws hL).toLoads
  consistent _ _ := consistent T.plain_attempts hL
  echo _ _ := echoLaw hL
  costs := hC

end Sylvanite.Final.Setting
