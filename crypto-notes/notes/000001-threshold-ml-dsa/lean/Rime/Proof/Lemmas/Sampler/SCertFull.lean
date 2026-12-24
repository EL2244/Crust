import Rime.Proof.Lemmas.Sampler.SCertLightDefs
import Rime.Proof.Lemmas.Sampler.SKDefs

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def full (m : List ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let h := S.K.heavy m
  h.1 && light m h.2.1 h.2.2 rows

end Rime.Lemmas.Sampler.S.Cert
