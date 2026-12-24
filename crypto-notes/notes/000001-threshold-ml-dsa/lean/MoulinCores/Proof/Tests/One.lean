import MoulinCores.Proof.Tests.Masses
import MoulinCores.Proof.Tests.Total

/-! # One test: the far end and the moment -/
noncomputable section
namespace MoulinCores
open Common Classical Tests
open scoped ENNReal

theorem Tests.scaled_term {α : ℝ} {p : ℝ≥0∞} (p0 : p ≠ 0) (pt : p ≠ ⊤) (a0 : 1 ≤ α) (x y : ℝ≥0∞) :
    (p * x) ^ α / (p * y) ^ (α - 1) = p * (x ^ α / y ^ (α - 1)) := by
  have e : p ^ α = p * p ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, ENNReal.rpow_add _ _ p0 pt, ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ (by linarith), e, mul_comm p, mul_assoc,
    ENNReal.mul_div_mul_left _ _ (by simp [p0, pt]) (ENNReal.rpow_ne_top_of_nonneg (by linarith) pt), mul_div_assoc]

theorem oneTest (hv : Verdict) (ht : TableBounds) : OneTest := by
  intro k s₁ r known c D o α sc fit short a2 a3
  obtain ⟨hN, hM, hl, hf⟩ := ht k (scale c s₁) sc short
  have far := (trueTest_far k s₁ r known c D o).trans_le hf
  refine ⟨far, ?_⟩
  obtain ⟨top, btw⟩ := pass_between r known D hv sc fit short
  obtain ⟨t1, t2⟩ := topRate_mem sc
  have total := trueTest_total (trueTest k s₁ r known c D o)
  have some' := trueTest_some k s₁ r known c D o
  have p0 : 0 < passRate k r known c D := Real.exp_pos _
  have P1 : ENNReal.ofReal (passRate k r known c D) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  rw [tsum_option, coinTest_none k r known c D o rfl P1]
  simp only [coinTest_some k r known c D o rfl P1]
  have M := hM o α a2 a3
  generalize passRate k r known c D = p at *
  generalize trueTest k s₁ r known c D o = T at *
  generalize scale c s₁ = ν at *
  have a0 : 0 < α := by linarith
  have e0 : 0 < testError := Tests.bits_pos _
  have e41 : testError ≤ 1 / 2 ^ 41 := bits_le 41 (by norm_num)
  have n69 : bits 69.5 ≤ 1 / 2 ^ 69 := bits_le 69 (by norm_num)
  have l68 : bits 68.7 ≤ 1 / 2 ^ 68 := bits_le 68 (by norm_num)
  have l69 : 1 / 2 ^ 69 ≤ bits 68.7 := le_bits 69 (by norm_num)
  have f167 : bits 167 ≤ 1 / 2 ^ 167 := bits_le 167 (by norm_num)
  have b100 : bits 100 ≤ 1 / 2 ^ 100 := bits_le 100 (by norm_num)
  have X81 : bits 81.5 ≤ 1 / 2 ^ 81 := bits_le 81 (by norm_num)
  have n0 := Tests.bits_pos 69.5
  have X0 := Tests.bits_pos 81.5
  have b0 := Tests.bits_pos 100
  have f0 := Tests.bits_pos 167
  have l0 := Tests.bits_pos 68.7
  obtain ⟨N0, N1⟩ := abs_le.1 hN
  have Npos : 0 < tiltTotal k ν := by linarith
  -- the sums over the smoothed value
  have sumT : ∑' z, tiltedMass k ν o z = .ofReal (tiltTotal k ν) := by
    simp only [tiltedMass, tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one]
    exact (ENNReal.ofReal_toReal fun h => Npos.ne' (by rw [tiltTotal, h]; rfl)).symm
  have sumG : ∑' z, plainMass k o z = 1 := by simp only [plainMass, tsum_mean, PMF.tsum_coe, mean_const]
  let W (z) := mean table fun x => lackAt k ν x * smoothed k o x (z - ν)
  have sumW : ∑' z, W z = lack k ν := by
    simp only [W, tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one]; rfl
  have up (z) : T (False, some z) ≤ .ofReal (1 + testError) * (.ofReal p * tiltedMass k ν o z) := by
    rw [some', tiltedMass, ← mean_mul, ← mean_mul]
    exact mean_mono _ fun x _ => (mul_le_mul_left (btw x).1 _).trans_eq (by ring)
  have dn (z) : .ofReal (1 - testError) * (.ofReal p * tiltedMass k ν o z) ≤ T (False, some z) + .ofReal p * W z := by
    rw [some', tiltedMass, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add]
    exact mean_mono _ fun x _ => le_of_eq_of_le (by ring) ((mul_le_mul_left (btw x).2 (smoothed k o x (z - ν))).trans_eq (by ring))
  have P0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  have each (z) := between_mass (show 1 < α by linarith) e0.le (by linarith) (T.apply_ne_top (False, some z))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum z).trans_eq sumT)))
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := p)) (ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum z).trans_eq sumG)))
    (up z) (dn z)
  have all := ENNReal.tsum_le_tsum each
  have upS := ENNReal.tsum_le_tsum up
  have dnS := ENNReal.tsum_le_tsum dn
  simp only [scaled_term P0 ENNReal.ofReal_ne_top (show 1 ≤ α by linarith), ENNReal.tsum_add, ENNReal.tsum_mul_left, sumT, sumG, sumW,
    mul_one] at all upS dnS
  generalize (∑' z, T (False, some z) ^ α / (ENNReal.ofReal p * plainMass k o z) ^ (α - 1)) = P at *
  generalize (∑' z, tiltedMass k ν o z ^ α / plainMass k o z ^ (α - 1)) = S at *
  generalize (∑' z, T (False, some z)) = A at *
  generalize T (False, none) = R at *
  generalize T.toOuterMeasure {y | y.1} = F at *
  generalize lack k ν = L at *
  generalize tiltTotal k ν = N at *
  have m0 : 0 ≤ 1 + α * (N - 1) + α ^ 2 * bits 81.5 := by nlinarith [sq_nonneg α]
  have c0 : 0 ≤ (1 + testError) ^ α + (1 - testError) ^ α :=
    add_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  have all' := all.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_right (mul_le_mul_right M _) _) _) _) _)
  have At : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq total)
  have Rt : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_self.trans le_self_add).trans_eq total)
  have Ft : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top far
  have Lt : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have Pt : P ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) ((le_self_add.trans le_self_add).trans all')
  lift A to NNReal using At
  lift R to NNReal using Rt
  lift F to NNReal using Ft
  lift L to NNReal using Lt
  lift P to NNReal using Pt
  have q0 : 0 < 1 - p := by linarith
  simp only [← ENNReal.ofReal_coe_nnreal] at all' upS dnS total far hl ⊢
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p0.le, ENNReal.ofReal_rpow_of_nonneg R.coe_nonneg a0.le,
    ENNReal.ofReal_rpow_of_pos q0, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((add_comm 1 _).trans_le (Real.add_one_le_exp (α * loss k α))))
  have e1 : 0 ≤ 1 - testError := by linarith
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at all' upS dnS far hl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_one] at total
  rw [loss_eq]
  exact total_core (f₀ := bits 167) a0.le a3 p0 top t1 t2 e0.le n0.le (by linarith) X0.le (by unfold wholeError; linarith) (by unfold wholeError; linarith)
    (by nlinarith) (by linarith) X81 n69 hN hl F.coe_nonneg far R.coe_nonneg total upS dnS all'

end MoulinCores
