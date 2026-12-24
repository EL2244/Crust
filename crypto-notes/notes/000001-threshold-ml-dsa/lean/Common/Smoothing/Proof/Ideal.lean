import Common.Smoothing.Proof.IdealCount
import Common.Smoothing.Proof.IdealShort
/-! # Gaussian sums over ideals -/
namespace Common.Smoothing
open Real Finset Matrix

theorem one_le_SJ {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) : 1 ≤ SJ (th u) J := one_le_SJ' hu J
theorem SJ_mono {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (J : Finset (Fin 256)) :
    SJ (th u) J ≤ SJ (th u') J := SJ_mono' hu h J
/-- The bound by counting free coefficients. -/
theorem SJ_le_i {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J ≤ theta u 0 ^ (256 - #J) * th u 0 ^ #J := SJ_le_i' hu J
/-- `λ₁ ≥ q^(j/n)`. -/
theorem lambda1 (J : Finset (Fin 256)) (x : Fin 256 → ℤ) (hx : x ≠ 0) (hJ : red x ∈ IJ J) :
    (q : ℤ) ^ (2 * #J) ≤ (∑ i, x i ^ 2) ^ 256 := lambda1' J x hx hJ
/-- Banaszczyk's tail bound with a free scale `T ≥ 1`. -/
theorem SJ_le_ii {u T r2 : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (q : ℝ) ^ (2 * #J)) :
    SJ (th u) J - 1 ≤ T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * u))) * SJ (th u) J :=
  SJ_le_ii' hu hT hr J hJ
/-- One slot fewer costs at most the factor `q`. -/
theorem SJ_le_iii {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (a : Fin 256) :
    SJ (th u) J ≤ q * SJ (th u) (insert a J) := SJ_le_iii' hu J a

end Common.Smoothing
