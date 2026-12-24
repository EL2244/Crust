import Digest.Statement
import Fips204.Proof.Sample

/-! # Two ranges of FIPS 204 at the parameters of ML-DSA-65 -/

namespace Digest

open Fips204

theorem coefficient_lt_of_norm {z : Vector R 5} (hz : norm z < ml65.gamma1 - ml65.beta) (m : Fin 5)
    (u : Fin 256) : z[m][u].natAbs < 524092 :=
  (norm_lt z (by decide)).1 hz m u

theorem ball_small {H : Xof} {b : Bound} {ct : Bytes} {a : R} (ha : sampleInBall ml65 H b ct = some a)
    (u : Fin 256) : a[u].natAbs ≤ 1 :=
  (sampleInBall_weight (by decide) ha).1 u

end Digest
