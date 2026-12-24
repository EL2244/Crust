import Ml87.Pingo.Proof.Base.Coin.Mass
import Ml87.Pingo.Proof.Base.Coin.Rows
-- A copy of `Pingo.Coin.Proof.Ripple`, cut to what is used here.
/-! # The tables against the geometric masses -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Classical
open scoped ENNReal

/-- A lower bound on `ρ₀`. -/
def rhoLo : ℚ := 1205656952001564158275611 / 2 ^ 80
/-- An upper bound on `ρ₀`. -/
def rhoHi : ℚ := 1205656952001564158275612 / 2 ^ 80
/-- A lower bound on `ε`. -/
def epsLo : ℚ := 6 / 5 / 2 ^ 43
/-- An upper bound on `ε`. -/
def epsHi : ℚ := 5 / 4 / 2 ^ 43

lemma rho_pos : 0 < rho := Real.rpow_pos_of_pos two_pos _

lemma rho_pow : rho ^ 256 = 2⁻¹ := by
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num [Real.rpow_neg_one]

lemma rho_eq_exp : rho = Real.exp (-delta) := by
  rw [rho, delta, Real.rpow_def_of_pos two_pos]
  congr 1
  ring

lemma rhoLo_pos : (0 : ℝ) < rhoLo := by exact_mod_cast (by decide +kernel : (0 : ℚ) < rhoLo)
lemma rhoHi_lt_one : (rhoHi : ℝ) < 1 := by exact_mod_cast (by decide +kernel : rhoHi < 1)

lemma rhoLo_le : (rhoLo : ℝ) ≤ rho := by
  rw [← pow_le_pow_iff_left₀ rhoLo_pos.le rho_pos.le (n := 256) (by norm_num), rho_pow]
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : rhoLo ^ 256 ≤ 2⁻¹)
  push_cast at this
  exact this

lemma le_rhoHi : rho ≤ (rhoHi : ℝ) := by
  have p : (0 : ℝ) ≤ rhoHi := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ rhoHi)
  rw [← pow_le_pow_iff_left₀ rho_pos.le p (n := 256) (by norm_num), rho_pow]
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : 2⁻¹ ≤ rhoHi ^ 256)
  push_cast at this
  exact this

lemma rho_lt_one : rho < 1 := le_rhoHi.trans_lt rhoHi_lt_one

lemma eps_pos : 0 < eps := Real.rpow_pos_of_pos two_pos _

lemma eps_pow : eps ^ 10 = 2⁻¹ ^ 427 := by
  rw [eps, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  norm_num

lemma epsLo_le : (epsLo : ℝ) ≤ eps := by
  have p : (0 : ℝ) ≤ epsLo := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ epsLo)
  rw [← pow_le_pow_iff_left₀ p eps_pos.le (n := 10) (by norm_num), eps_pow]
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : epsLo ^ 10 ≤ 2⁻¹ ^ 427)
  rwa [Rat.cast_pow, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this

lemma le_epsHi : eps ≤ (epsHi : ℝ) := by
  have p : (0 : ℝ) ≤ epsHi := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ epsHi)
  rw [← pow_le_pow_iff_left₀ eps_pos.le p (n := 10) (by norm_num), eps_pow]
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : 2⁻¹ ^ 427 ≤ epsHi ^ 10)
  rwa [Rat.cast_pow, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this

lemma eps_lt_one : eps < 1 := le_epsHi.trans_lt (by exact_mod_cast (by decide +kernel : epsHi < 1))

lemma geometric_pos (e : ℤ) : 0 < geometric e := mul_pos (sub_pos.2 rho_lt_one) (zpow_pos rho_pos e)

lemma geometric_step (K : ℤ) (j : ℕ) : geometric (256 * K + j) = 2 ^ (-K) * ((1 - rho) * rho ^ j) := by
  rw [geometric, zpow_add₀ rho_pos.ne', zpow_mul, show rho ^ (256 : ℤ) = rho ^ 256 from zpow_natCast rho 256, rho_pow,
    inv_zpow', zpow_natCast]
  ring

lemma geometric_mem (j : ℕ) :
    (1 - (rhoHi : ℝ)) * rhoLo ^ j ≤ (1 - rho) * rho ^ j ∧ (1 - rho) * rho ^ j ≤ (1 - (rhoLo : ℝ)) * rhoHi ^ j :=
  ⟨mul_le_mul (by linarith [le_rhoHi]) (pow_le_pow_left₀ rhoLo_pos.le rhoLo_le j) (pow_pos rhoLo_pos j).le
      (sub_pos.2 rho_lt_one).le,
    mul_le_mul (by linarith [rhoLo_le]) (pow_le_pow_left₀ rho_pos.le le_rhoHi j) (pow_pos rho_pos j).le
      (by linarith [rhoLo_le, rho_lt_one])⟩

lemma two_zpow (z : ℤ) : (2 : ℝ≥0∞) ^ z = ENNReal.ofReal (2 ^ z) := by
  have := ENNReal.coe_zpow (r := 2) two_ne_zero z
  rw [ENNReal.coe_ofNat] at this
  rw [← this, ← ENNReal.ofReal_coe_nnreal]
  push_cast
  rfl

variable {t₀ t₁ : Table}

/-- The continued mass as a real number. -/
lemma continued_real (h₀ : ∀ c, t₀.th c < 2 ^ 43) (h₁ : ∀ c, t₁.th c < 2 ^ 43) (K : ℤ) (J₀ J₁ : Fin 16) :
    continued t₀ t₁ Set.univ (256 * K + (16 * J₁.val + J₀.val : ℕ)) =
      ENNReal.ofReal (2 ^ (-K) * (t₁.mass J₁ * t₀.mass J₀ / 2 ^ 95)) := by
  have := J₀.2
  have := J₁.2
  have c : ∀ m : ℕ, (m : ℝ≥0∞) / 2 ^ 47 = ENNReal.ofReal (m / 2 ^ 47) := fun m => by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  rw [continued_eq, if_pos (Set.mem_univ _), show (256 * K + (16 * J₁.val + J₀.val : ℕ)) / 256 = K by omega,
    show (256 * K + (16 * J₁.val + J₀.val : ℕ)) % 256 = 16 * J₁.val + J₀.val by omega, digitsLaw_apply h₀ h₁, c, c,
    two_zpow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
  ring

lemma split (e : ℤ) : ∃ (K : ℤ) (J₀ J₁ : Fin 16), e = 256 * K + (16 * J₁.val + J₀.val : ℕ) :=
  ⟨e / 256, ⟨(e % 16).toNat, by omega⟩, ⟨(e % 256 / 16).toNat, by omega⟩, by push_cast; omega⟩

/-- The inequalities between rationals that put two tables near the geometric masses. -/
def Fits (t₀ t₁ : Table) : Prop := ∀ J₁ J₀ : Fin 16,
  (1 - epsLo) * ((1 - rhoLo) * rhoHi ^ (16 * J₁.val + J₀.val)) ≤ t₁.mass J₁ * t₀.mass J₀ / 2 ^ 95 ∧
    (t₁.mass J₁ * t₀.mass J₀ / 2 ^ 95 : ℚ) ≤ (1 + epsLo) * ((1 - rhoHi) * rhoLo ^ (16 * J₁.val + J₀.val))

lemma fits : Fits low high := by
  unfold Fits
  decide +kernel

lemma near_of_fits (h₀ : ∀ c, t₀.th c < 2 ^ 43) (h₁ : ∀ c, t₁.th c < 2 ^ 43) (h : Fits t₀ t₁) : Near t₀ t₁ := by
  intro e
  obtain ⟨K, J₀, J₁, rfl⟩ := split e
  obtain ⟨a, b⟩ := h J₁ J₀
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  obtain ⟨g1, g2⟩ := geometric_mem (16 * J₁.val + J₀.val)
  have p : (0 : ℝ) < 2 ^ (-K) := zpow_pos two_pos _
  have g0 : 0 ≤ (1 - rho) * rho ^ (16 * J₁.val + J₀.val) := (mul_pos (sub_pos.2 rho_lt_one) (pow_pos rho_pos _)).le
  have g3 : 0 ≤ (1 - (rhoHi : ℝ)) * rhoLo ^ (16 * J₁.val + J₀.val) :=
    (mul_pos (sub_pos.2 rhoHi_lt_one) (pow_pos rhoLo_pos _)).le
  rw [Within, continued_real h₀ h₁, geometric_step]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ a') p.le
    exact mul_le_mul (by linarith [epsLo_le]) g2 g0 (by linarith [epsLo_le, eps_lt_one])
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (b'.trans ?_) p.le
    exact mul_le_mul (by linarith [epsLo_le]) g1 g3 (by linarith [eps_pos])

theorem near : Near low high := near_of_fits low_lt high_lt fits

lemma within_coinInf (e : ℤ) : Within (coinInf e) (geometric e) := near e

end Pingo.Coin.Proof
