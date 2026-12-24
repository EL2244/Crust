import Sylvanite.Spec.Math.Numbers.Bits
import Sylvanite.Proof.Math.Nizk.NumCheck
import Sylvanite.Proof.Math.Privacy.Numeric
import Sylvanite.Proof.Math.Renyi.Suites
import Sylvanite.Proof.Math.Sample.Total
/-! Bounds of the form `x ≤ 2^(-t/10)` from checks on natural numbers. -/
open ENNReal
namespace Sylvanite.Numbers
open Privacy Sample Spec.Sample Math.Renyi Nizk

/-- `n` units of `2^-320`. -/
noncomputable def un (n : ℕ) : ℝ≥0∞ := n / 2 ^ 320

/-- `x / y` rounded up to units. -/
def up (x y : ℕ) : ℕ := x * 2 ^ 320 / y + 1

/-- A rational rounded up to units. -/
def upQ (r : ℚ) : ℕ := up r.num.toNat r.den

def le2 (n t : ℕ) : Bool := Nat.ble (n ^ 10 * 2 ^ t) (2 ^ 3200)

theorem un_add (a b : ℕ) : un (a + b) = un a + un b := by simp [un, ENNReal.add_div]
theorem un_mul (a b : ℕ) : un (a * b) = a * un b := by simp [un, mul_div_assoc]

theorem div_le_up (x : ℕ) {y : ℕ} (hy : 0 < y) : (x : ℝ≥0∞) / y ≤ un (up x y) := by
  have h : x * 2 ^ 320 ≤ up x y * y := by
    have := Nat.lt_div_mul_add (a := x * 2 ^ 320) hy
    rw [up, add_mul, one_mul]; exact this.le
  rw [un, ENNReal.div_le_iff (by simpa using hy.ne') (by simp), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h

theorem ofReal_le_upQ {x : ℝ} {r : ℚ} (h : x ≤ r) : ENNReal.ofReal x ≤ un (upQ r) := by
  refine le_trans ?_ (div_le_up _ r.den_pos)
  refine (ENNReal.ofReal_le_ofReal (h.trans (?_ : (r : ℝ) ≤ (r.num.toNat : ℝ) / r.den))).trans_eq ?_
  · rw [Rat.cast_def]; gcongr; exact_mod_cast Int.self_le_toNat _
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast r.den_pos)]; simp

theorem Le2.of_un {x : ℝ≥0∞} {n t : ℕ} (hx : x ≤ un n) (h : le2 n t = true) : Le2 x t := by
  refine hx.trans ((ENNReal.pow_le_pow_left_iff (n := 10) (by norm_num)).1 ?_)
  have h' : (n : ℝ≥0∞) ^ 10 * 2 ^ t ≤ 2 ^ 3200 := by exact_mod_cast Nat.le_of_ble_eq_true h
  have e : ((2 : ℝ≥0∞) ^ (-(t : ℝ) / 10)) ^ 10 = (2 ^ t)⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg]
    congr 1; push_cast; ring
  rw [e, un, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact h'

theorem inv_le_up {y : ℕ} (hy : 0 < y) : (y : ℝ≥0∞)⁻¹ ≤ un (up 1 y) := by
  simpa using div_le_up 1 hy

theorem epsDeg_le (N d a : ℕ) {q : ℕ} (hq : 0 < q) (η : ℕ) : epsDeg N d a q η ≤
    un (up (N.fast_choose (d + 2)) (max 1 (a.fast_choose (d + 1)) * q ^ η)) := by
  rw [← Nat.choose_eq_fast_choose]
  exact div_le_up _ (by positivity)

theorem epsQuery_le {N l : ℕ} (h : l ≤ N) (a g : ℕ) :
    epsQuery N l a g ≤ un (up (a.fast_choose l) (2 ^ g * N.fast_choose l)) := by
  rw [← Nat.choose_eq_fast_choose]
  exact div_le_up _ (Nat.mul_pos (by positivity) (Nat.choose_pos h))

theorem binTail_le (n k F s : ℕ) {u : ℕ} (hu : 0 < u) :
    ENNReal.ofReal (binTail n k F s u) ≤
      un (up (rising n 1 k * rising F s k) ((2 * u) ^ k * rising 1 1 k)) := by
  have h1 : (rising 1 1 k : ℝ) = gm k := by simp [rising_cast, gm]
  have h0 : 0 < rising 1 1 k := by
    have := gm_pos k; rw [← h1] at this; exact_mod_cast this
  refine le_trans (le_of_eq ?_) (div_le_up _ (by positivity))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (_ * _),
    ← ENNReal.ofReal_div_of_pos (by positivity), binTail_eq]
  push_cast [rising_cast, h1]
  congr 1
  simp only [mul_one, gm]; ring

theorem overflow_le' (m : ℕ) :
    overflow m ≤ un (up (m.fast_choose 17 * 549 ^ 17) (2 ^ (31 * 17))) := by
  rw [← Nat.choose_eq_fast_choose]
  refine le_trans (le_of_eq ?_) (div_le_up _ (by positivity))
  rw [overflow, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, div_eq_mul_inv]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

/-- A partial sum of the exponential series. -/
def expLo (y : ℚ) : ℚ := ∑ i ∈ Finset.range 400, y ^ i / i.factorial

theorem exp_neg_le {x : ℝ} {y : ℚ} (h0 : 0 ≤ y) (h : (y : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((expLo y)⁻¹ : ℚ) := by
  have h0' : (0 : ℝ) ≤ y := by exact_mod_cast h0
  have h1 : ((expLo y : ℚ) : ℝ) ≤ Real.exp y := by
    rw [expLo]; push_cast; exact Real.sum_le_exp_of_nonneg h0' 400
  have h2 : (0 : ℝ) < (expLo y : ℚ) := by
    rw [expLo]; push_cast
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
  rw [Real.exp_neg]; push_cast
  exact inv_anti₀ h2 (h1.trans (Real.exp_le_exp.2 h))

/-- A rational bound on `eps1`, from a rational `y ≤ π η²` whose partial sum `expLo y` is at least `2^10`. -/
theorem eps1_le' {η : ℝ} (hη : 0 < η) {y : ℚ} (h0 : 0 ≤ y) (h : (y : ℝ) ≤ Real.pi * η ^ 2)
    (hs : (expLo y)⁻¹ ≤ 1 / 1024) :
    eps1 η ≤ (2 * (expLo y)⁻¹ * (1 + 1 / 10 ^ 8) : ℚ) := by
  have hx := exp_neg_le h0 h
  have hs' : (((expLo y)⁻¹ : ℚ) : ℝ) ≤ 1 / 1024 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hs
  refine (eps1_le hη).trans ?_
  rw [neg_mul]
  set x := Real.exp (-(Real.pi * η ^ 2))
  have x0 : 0 < x := Real.exp_pos _
  have x3 : x ^ 3 ≤ (1 / 1024) ^ 3 := pow_le_pow_left₀ x0.le (hx.trans hs') 3
  push_cast at hx hs' ⊢
  rw [div_le_iff₀ (by norm_num at x3 ⊢; linarith)]
  have : (1 : ℝ) ≤ (1 + 1 / 10 ^ 8) * (1 - x ^ 3) := by norm_num at x3 ⊢; nlinarith
  nlinarith

theorem cosetErr_le' (κ : ℕ) {S : ℝ} {r : ℕ} (hr : 0 < r) (h : (r : ℝ) ≤ S) :
    cosetErr κ S (1 / 2 ^ 128) ≤ (31416 / 10000 / (4 * r ^ 2) +
      4 * (1 / 2 ^ 64 + 2 ^ κ * (1 / 2 ^ 128)) / r + 1 / 2 ^ 150 : ℚ) := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  have := Real.pi_lt_d4
  rw [cosetErr]; push_cast
  gcongr
  linarith

theorem ofReal_le_two_rpow {c : ℚ} {t : ℕ} (h : c ^ 100 ≤ 2 ^ t) :
    ENNReal.ofReal c ≤ 2 ^ ((t : ℝ) / 100) := by
  refine (ENNReal.pow_le_pow_left_iff (n := 100) (by norm_num)).1 ?_
  have e : ((2 : ℝ≥0∞) ^ ((t : ℝ) / 100)) ^ 100 = 2 ^ t := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
    congr 1; push_cast; ring
  rcases le_total (c : ℝ) 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  rw [e, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by simpa using (Rat.cast_le (K := ℝ)).2 h)

end Sylvanite.Numbers
