import Sylvanite.Spec.Final.RedSlim
import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Math.Quantum.Via
import Sylvanite.Spec.Math.Quantum.ViaZero
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Final.RedPassword
import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Math.Final.LawsCost
/-! The register over independent oracles, and the adversary against independent oracles made from one on the model. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge
open Quantum
open Sylvanite.Comp hiding pure

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}
  {α : Type}
namespace Setting

/-- The register over independent oracles. -/
noncomputable abbrev regI (M : Reg Bytes) : Reg (TQ C N) := (Final.apart T.β).reg M

/-- The adversary against independent oracles. -/
noncomputable abbrev hat {G RG} (B : (T.qmodel M).Adv G RG α) : (qrom (TR C N) (T.regI M)).Adv G RG α :=
  viaAdv (Final.apart T.β) T.β.lower B

end Setting
end Sylvanite.Final
