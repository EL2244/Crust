import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.HSpec

namespace Moulin.Proof.Renyi.H

noncomputable def ncH : Ad.NormC (Fin 4) where
  q := ![10, 6, 3, 1]
  N := ![1 / 2 ^ 19, 1 / 2 ^ 24, 1 / 2 ^ 46, 1 / 2 ^ 116]
  K1 := K1
  n1 k := (n1q k : ℝ)
  NA := 1 / 2 ^ 55

end Moulin.Proof.Renyi.H
