import Graupel.Proof.GNormSpec
import Graupel.Proof.Rejection.AdSpec

namespace Mldsa.LawG.At120

noncomputable def ncU : Ad.NormC (Fin 4) where
  q := ![10, 6, 3, 1]
  N := ![1 / 2 ^ 16, 1 / 2 ^ 21, 1 / 2 ^ 41, 1 / 2 ^ 110]
  K1 := K1
  n1 k := (n1q k : ℝ)
  NA := 1 / 2 ^ 47

end Mldsa.LawG.At120
