import Graupel.Proof.GLawGVCDefs
import Graupel.Proof.Rejection.AsmSpec

open Finset

namespace Mldsa.LawG.VC
open Mldsa.LawG.Ad (StepC NormC zOf xiSq)

variable {P : Type} [Fintype P]

namespace G

lemma exp_le {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + |x| ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  have h' := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h'
  norm_num at h'
  linarith

lemma cosh_le {y : ℝ} (hy : |y| ≤ 1) : Real.cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 * (5 / 96) := by
  have h1 := exp_le hy
  have h2 := exp_le (x := -y) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have h4 : |y| ^ 4 = y ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
  rw [h4] at h1 h2
  rw [Real.cosh_eq]
  nlinarith

lemma dsh_cast (τ m e : ℚ) : Dsh (τ : ℝ) m e = ((Dq τ m e : ℚ) : ℝ) := by
  unfold Dsh Dq; push_cast; ring

def tt' (x : Dat P) (i : ℕ) (π : P) : ℚ := x.t (min i x.ns) π
def Wc' (x : Dat P) (i : ℕ) : ℚ := x.Wc (min i x.ns)
def th' (x : Dat P) (i : ℕ) : ℕ := x.θ (min i x.ns)
def del' (x : Dat P) (i : ℕ) : ℚ := x.del (min i x.ns)

lemma tau_cast (x : Dat P) (i : ℕ) (hi : i ≤ x.ns) :
    ∑ π, ((tt' x i π : ℚ) : ℝ) = ((x.tau i : ℚ) : ℝ) := by
  unfold tt' Dat.tau; rw [min_eq_left hi]; push_cast; rfl

lemma zOf_cast (x : Dat P) (nc : NormC P) (hq : ∀ π, nc.q π = x.qv π)
    (hN : ∀ π, nc.N π = x.Nq π) (t : P → ℚ) :
    zOf nc (x.ω : ℝ) (x.eb : ℝ) (fun π => (t π : ℝ)) = ((x.zq t : ℚ) : ℝ) := by
  unfold zOf Dat.zq; push_cast; simp only [hq, hN]

lemma xi_mono {β gb gam ψ β' gb' gam' ψ' ch la l2 nk nk' : ℝ} (n H k : ℕ) (hβ : 0 ≤ β) (hβ' : β ≤ β')
    (hgb : 0 ≤ gb) (hgb' : gb ≤ gb') (hgam : 0 ≤ gam) (hgam' : gam ≤ gam') (hψ : 0 ≤ ψ)
    (hψ' : ψ ≤ ψ') (hla : 0 < la) (hl2 : 0 ≤ l2) (hnk : nk ^ 2 ≤ nk' ^ 2) (hch : 0 ≤ ch ^ 2) :
    xiSq n H k β gb gam ψ ch la l2 nk ≤ xiSq n H k β' gb' gam' ψ' ch la l2 nk' := by
  unfold xiSq
  have hl : 0 ≤ 1 + 1 / la := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h1 : gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4 ≤
      gb' + (1 + 1 / la) * (17 / 16) * gam' * (β' * k) / 4 := by
    have : (1 + 1 / la) * (17 / 16) * gam * (β * k) ≤ (1 + 1 / la) * (17 / 16) * gam' * (β' * k) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hgam' (by positivity)) (by gcongr) (mul_nonneg hβ hk)
        (mul_nonneg (by positivity) (hgam.trans hgam'))
    linarith
  have h0 : 0 ≤ gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hl (by norm_num : (0 : ℝ) ≤ 17 / 16)) hgam) (mul_nonneg hβ hk)
    linarith
  have h2 : β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) ≤
      β' * ch ^ 2 * (gb' + (1 + 1 / la) * (17 / 16) * gam' * (β' * k) / 4) * (k / H) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hβ' hch) h1 h0 (mul_nonneg (hβ.trans hβ') hch)
  have h3 : (1 + 1 / la) * 17 * ψ ^ 2 ≤ (1 + 1 / la) * 17 * ψ' ^ 2 := by gcongr
  have h4 : 0 ≤ (1 + la) ^ n * l2 ^ n * n := by positivity
  have h5 := add_le_add h2 h3
  have h6 : 0 ≤ (1 + la) ^ n * l2 ^ n * n * (β' * ch ^ 2 * (gb' + (1 + 1 / la) * (17 / 16) * gam' *
      (β' * k) / 4) * (k / H) + (1 + 1 / la) * 17 * ψ' ^ 2) := by
    refine mul_nonneg h4 (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hβ.trans hβ') hch) ?_)
      (by positivity)) (by positivity))
    have := mul_nonneg (mul_nonneg (mul_nonneg hl (by norm_num : (0 : ℝ) ≤ 17 / 16))
      (hgam.trans hgam')) (mul_nonneg (hβ.trans hβ') hk)
    linarith [hgb.trans hgb']
  calc _ ≤ (1 + la) ^ n * l2 ^ n * n * (β' * ch ^ 2 * (gb' + (1 + 1 / la) * (17 / 16) * gam' *
        (β' * k) / 4) * (k / H) + (1 + 1 / la) * 17 * ψ' ^ 2) * nk ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 h4) (sq_nonneg nk)
    _ ≤ _ := mul_le_mul_of_nonneg_left hnk h6

lemma xq_cast (n H k : ℕ) (β gb gam ψ1 ch la lam2 nk : ℚ) :
    xiSq n H k β gb gam ψ1 ch la lam2 nk = ((xq n H k β gb gam ψ1 ch la lam2 nk : ℚ) : ℝ) := by
  unfold xiSq xq; push_cast; ring

end G

end Mldsa.LawG.VC
