import Sylvanite.Spec.Math.Quantum.PrfKeysExp
import Sylvanite.Spec.Math.Quantum.PrfWit
import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Final.QClaims
/-! The stand-in key. -/
open ENNReal
namespace Sylvanite
open Quantum Suite Seeding

namespace Final.QPrf
open Suite.QPrf Points

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- The zero key. It stands in for keys that were not made. -/
noncomputable def standIn (π : (C.suite N).pk.Proof) : (C.suite N).ServerKey :=
  let c : P.KeyCoins := ⟨0, 0, 0, 0, 0, 0⟩
  ⟨⟨Classical.arbitrary _, c.pub 0⟩, π, Classical.arbitrary _, 0, c⟩

end Final.QPrf
end Sylvanite
