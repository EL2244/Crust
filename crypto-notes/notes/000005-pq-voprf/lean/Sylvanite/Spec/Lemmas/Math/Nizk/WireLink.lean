import Sylvanite.Spec.Lemmas.Math.Nizk.WireSound
import Sylvanite.Spec.Lemmas.Math.Nizk.ClientNum
import Sylvanite.Spec.Math.Nizk.Key
import Sylvanite.Spec.Math.Protocol.Bytes.Proofs
/-! The words of the client's codec determine the proof. -/
open ENNReal
namespace Sylvanite.Consts
open Nizk Params
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)
include h f in
theorem cl_words_inj : Function.Injective (C.clCodec c).words := (clCodec_ok h f).words_inj

end Sylvanite.Consts
