import Sylvanite.Proof.Math.Leak.QPrfDefs
import Sylvanite.Proof.Math.Quantum.PrfNum
import Sylvanite.Proof.Math.Final.Slim
import Sylvanite.Proof.Math.Quantum.PrfIdeal
import Sylvanite.Proof.Math.Quantum.PrfPwNum
/-! The hypotheses that the quantum PRF bounds for slim adversaries need when KeyGen leaks: `Makes` and `KeyHyp`. -/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Quantum Suite Suite.QPrf QPrf Model Scheme Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  (kept : Kept C N)

/-- KeyGen asks only for matrices, the key proof's hashes and seeds, and its keys decrypt. -/
structure Makes : Prop where
  cost : ∀ s, ((typK L T).keyGen s).Cost QPrf.wKey 0
  ends : ∀ s, ((typK L T).keyGen s).Ends fun k => ∀ a, k.2 = some a → Decrypts a.1.1

/-- What the bounds need beside `PrfHyp`. -/
structure KeyHyp : Prop where
  makes : Makes L T
  step : ∃ z ≤ 2 ^ 43, KeyStep L T kept z (1 / 2 ^ 256)
  bare : ∀ k, (ownK L kept k).Cost wUse₂ 0
  fresh : (typK L T).FreshCore T.model (1 / 2 ^ num(digestBits - 23))

end Sylvanite.Final.QPrfL
