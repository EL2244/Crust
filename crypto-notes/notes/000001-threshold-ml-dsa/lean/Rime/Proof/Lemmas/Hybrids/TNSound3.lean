import Rime.Proof.Lemmas.Hybrids.TNCheck
import Rime.Proof.Lemmas.Hybrids.TNMaj

open Real

namespace Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (phi phi_pos ratF rup rdn le_rup rdn_le affine_le phi_le_exp)

lemma kLo_le (p : CP) (hp : p.Sound) {hi : ℚ} {b : ℝ} (hb : 0 < b) (hbh : b ≤ hi) (hk3 : 3 ≤ cKLo p hi)
    (hL0 : 0 < p.L) : (cKLo p hi : ℝ) ≤ kgT p.g p.L b := by
  have hsgLo : (0 : ℝ) < p.sgLo := by exact_mod_cast hp.sg0
  have hL0' : (0 : ℝ) < p.L := by exact_mod_cast hL0
  have hk3' : (3 : ℝ) ≤ cKLo p hi := by exact_mod_cast hk3
  unfold cKLo kgT at *
  push_cast at hk3' ⊢
  have hpos : 0 < (p.L : ℝ) / hi - hi / 2 := by
    by_contra hc; push Not at hc
    have : ((p.L : ℝ) / hi - hi / 2) * p.sgLo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hsgLo.le
    linarith
  have h1 : (p.L : ℝ) / hi - hi / 2 ≤ p.L / b - b / 2 := by
    have : (p.L : ℝ) / hi ≤ p.L / b := div_le_div_of_nonneg_left hL0'.le hb hbh
    linarith
  exact mul_le_mul h1 hp.lo hsgLo.le (by linarith)

lemma kg_le_kHi (p : CP) (hp : p.Sound) {lo : ℚ} {b : ℝ} (hlo0 : (0 : ℝ) < lo) (hlob : (lo : ℝ) ≤ b)
    (hk0 : 0 < kgT p.g p.L b) (hL0 : 0 < p.L) : kgT p.g p.L b ≤ (cKHi p lo : ℝ) := by
  have hL0' : (0 : ℝ) < p.L := by exact_mod_cast hL0
  have hg0 : (0 : ℝ) < p.g := by exact_mod_cast hp.g0
  have hsg := Real.sqrt_pos.2 hg0
  unfold cKHi kgT at *
  push_cast
  have hκ : 0 < (p.L : ℝ) / b - b / 2 := (mul_pos_iff_of_pos_right hsg).mp hk0
  have h1 : (p.L : ℝ) / b - b / 2 ≤ p.L / lo - lo / 2 := by
    have : (p.L : ℝ) / b ≤ p.L / lo := div_le_div_of_nonneg_left hL0'.le hlo0 hlob
    linarith
  exact mul_le_mul h1 hp.hi hsg.le (by linarith)

lemma T_ineq {L b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    2 * (L ^ 2 / c) - L ^ 2 / c ^ 2 * b ^ 2 ≤ L ^ 2 / b ^ 2 := by
  have : L ^ 2 / b ^ 2 - (2 * (L ^ 2 / c) - L ^ 2 / c ^ 2 * b ^ 2) = (L * (b ^ 2 - c) / (b * c)) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (L * (b ^ 2 - c) / (b * c))]

end Rime.Lemmas.Hybrids.TN
