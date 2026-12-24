import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.IdealA
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.IdealB
-- A copy of `Rime.Proof.Lemmas.Smoothing.Ideal`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Smoothing
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul toPoly)
open Common.Smoothing (theta eps)

theorem one_le_SJ {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) : 1 ≤ SJ (th u) J := one_le_SJ' hu J
theorem SJ_mono {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (J : Finset (Fin 256)) :
    SJ (th u) J ≤ SJ (th u') J := SJ_mono' hu h J
theorem SJ_le_i {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J ≤ theta u 0 ^ (256 - #J) * th u 0 ^ #J := SJ_le_i' hu J
theorem SJ_le_ii {u T r2 : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (q : ℝ) ^ (2 * #J)) :
    SJ (th u) J - 1 ≤ T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * u))) * SJ (th u) J :=
  SJ_le_ii' hu hT hr J hJ
theorem SJ_le_iii {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (a : Fin 256) :
    SJ (th u) J ≤ q * SJ (th u) (insert a J) := SJ_le_iii' hu J a

end Rime.Lemmas.Smoothing
