import Sylvanite.Proof.Math.Protocol.Bytes.Full
import Sylvanite.Spec.Instance
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Nizk.Wire
import Sylvanite.Proof.Math.Nizk.WireOracle
import Sylvanite.Spec.Math.Protocol.Bytes.Proofs
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Protocol.Bytes.Proofs
/-! Under the byte encoding of a suite's proof systems, the hash of the client proof's init query is `C.h0Cl`. -/
namespace Sylvanite.Consts
open Nizk Hash Params
variable {P : Params} (C : Consts P)

variable {C}
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] (c : ClientCfg P K) (k : KeyCfg P)

variable {c k}
theorem Hs_init_cl (h : C.Fits) (f : ProofFits c k) (O) (st : ClSt C.hashes) :
    Hs h (proofBytes h f) O (.inl (.inr (.inl (.inl (.init st))))) = C.h0Cl O st := by
  show digest (O (Fips202.bytesOfLane (tag (C.dom 0x40) 0) ++ _)) = _
  rw [frame_drop, show tag (C.dom 0x40) 0 = _ from C.tag_dom 0x40 0 0]; rfl

end Sylvanite.Consts
