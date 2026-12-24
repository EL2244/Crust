import Moulin.Proof.Nonce.Spec
import Moulin.Proof.Renyi.AdSpec

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi

noncomputable def ncK : Ad.NormC (Fin 4) where
  q := ![10, 6, 3, 1]
  N := ![1 / 2 ^ 20, 1 / 2 ^ 22, 1 / 2 ^ 42, 1 / 2 ^ 111]
  K1 := K1
  n1 k := (n1q k : ℝ)
  NA := 1 / 2 ^ 58

end Moulin.Proof.Nonce
