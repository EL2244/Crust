import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Proof.GPlanStat
import Common.Tools.GaussVec
/-! # Key generation: the tails of the key's autocorrelation -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Common Common.Spectral
open Checks (P')
open scoped ENNReal
namespace KeyTail
open Graupel.Proof.Signer.Gate (auto_zero auto_anti fold)

/-! ## The side coefficients against the constant one -/
/-- The constant coefficient of the autocorrelation. -/
def weighted (s : Pair) : ℕ := square s.1 + 36 * square s.2
theorem zero_eq (s : Pair) : correlation 1 36 s s 0 = weighted s := by
  simp only [correlation, auto_zero, weighted, square_parts s.1, square_parts s.2, ← square_int]
  push_cast; ring
theorem ev_auto (y : Fin 256 → ℤ) (j : ℕ) :
    ev (toR (polyMul y (polyConj y))) (zz j) = (‖ev (toR y) (zz j)‖ ^ 2 : ℝ) := by
  have e : toR (polyMul y (polyConj y)) = nmul (toR y) (toR (polyConj y)) := funext fun k => by
    simp only [toR, polyMul, nmul]; push_cast; rfl
  rw [e, ev_nmul _ _ (zz_pow j), Proof.Sign.Ball.ev_conj y (zz_pow j) (zz_norm j), Complex.mul_conj', Complex.ofReal_pow]
/-- The value of the autocorrelation at a root. -/
def energy (s : Pair) (j : ℕ) : ℝ :=
  ∑ p, ‖ev (toR (part s.1 p)) (zz j)‖ ^ 2 + 36 * ∑ p, ‖ev (toR (part s.2 p)) (zz j)‖ ^ 2
theorem ev_correlation (s : Pair) (j : ℕ) : ev (toR (correlation 1 36 s s)) (zz j) = energy s j := by
  rw [energy, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [← ev_auto]
  simp only [ev, toR, correlation]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 6))), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, ← sum_mul]
  push_cast; ring
theorem sum_energy (s : Pair) : ∑ j : Fin 128, energy s j = 128 * weighted s := by
  have one {n : ℕ} (v : Vec n ℤ) : ∑ j : Fin 128, ∑ p, ‖ev (toR (part v p)) (zz j)‖ ^ 2 = 128 * square v := by
    rw [sum_comm, square_parts, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun p _ => by rw [parseval128, square_cast]; rfl
  simp only [energy]
  rw [sum_add_distrib, ← mul_sum, one, one, weighted]
  push_cast; ring
/-- By Parseval's identity, since the values at the roots are not negative. -/
theorem sides_le (s : Pair) : 2 * sideSum (correlation 1 36 s s · ^ 2) ≤ 127 * (weighted s : ℤ) ^ 2 := by
  have anti (m) (hm : m ≠ 0) : correlation 1 36 s s (-m) = -correlation 1 36 s s m := by
    simp only [correlation, auto_anti _ m hm, sum_neg_distrib]; ring
  have f := fold _ _ anti anti
  have p := parseval128 (toR (correlation 1 36 s s))
  simp only [ev_correlation, Complex.norm_real, Real.norm_eq_abs, sq_abs] at p
  have c := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset (Fin 128))) (f := fun j : Fin 128 => energy s j) fun j _ =>
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [p, sum_energy] at c
  have d : ∑ k, toR (correlation 1 36 s s) k ^ 2 ≤ 128 * (weighted s : ℝ) ^ 2 := by nlinarith
  have e : ∑ k, correlation 1 36 s s k ^ 2 ≤ 128 * (weighted s : ℤ) ^ 2 := by
    simp only [toR] at d; exact_mod_cast d
  simp only [← sq, zero_eq] at f
  linarith
theorem value_zero (κ : Made) : κ.value (.auto 0) = weighted κ.s := zero_eq κ.s
theorem tested_one (κ : Made) :
    κ.tested 1 = 171500 * (weighted κ.s : ℤ) + sideSum (correlation 1 36 κ.s κ.s · ^ 2) := by
  rw [Proof.Plan.sides_eq, ← value_zero]
  refine congrArg (171500 * κ.value (.auto 0) + ·) ?_
  rw [sum_filter]
  exact sum_congr rfl fun k _ => ite_not ..

/-! ## Chernoff's bound on the exact generating function -/
/-- The mean of r ^ (x ^ 2) for x uniform on [-4, 4]. -/
def gen (r : ℝ) : ℝ := (1 + 2 * (r + r ^ 4 + r ^ 9 + r ^ 16)) / 9
theorem mean_box (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    mean (boxInt n (-4) 8) (fun v => .ofReal (r ^ square v)) = .ofReal (gen r ^ (n * 256)) := by
  have one : mean (unif (Fin (8 + 1))) (fun j => ENNReal.ofReal (r ^ (-4 + (j.val : ℤ)).natAbs ^ 2)) = .ofReal (gen r) := by
    rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => pow_nonneg hr _, gen, ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 2
    · simp [Fin.sum_univ_succ]; ring
    · simp
  have g0 : 0 ≤ gen r := by unfold gen; positivity
  rw [boxInt, mean_map', unif_pi]
  simp only [square, ← prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => pow_nonneg hr _]
  rw [Gauss.mean_each_prod _ fun _ (j : Fin (8 + 1)) => ENNReal.ofReal (r ^ (-4 + (j.val : ℤ)).natAbs ^ 2)]
  simp only [one, prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow g0]
theorem mean_key {r : ℝ} (hr : 0 ≤ r) :
    mean Stock.key (fun s => .ofReal (r ^ weighted s)) = .ofReal (gen r ^ 1280 * gen (r ^ 36) ^ 1536) := by
  have g0 : 0 ≤ gen r := by unfold gen; positivity
  simp only [Stock.key, mean_bind', mean_pure', weighted, pow_add, pow_mul r 36, ENNReal.ofReal_mul (pow_nonneg hr _), mean_mul,
    mean_box _ (pow_nonneg hr 36), mean_mul_const, mean_box _ hr, ENNReal.ofReal_mul (pow_nonneg g0 _)]
theorem chernoff {r : ℝ} (hr : 0 < r) (U : ℕ) {E : Pair → Prop} (hE : ∀ s, E s → r ^ U ≤ r ^ weighted s)
    (h : gen r ^ 1280 * gen (r ^ 36) ^ 1536 * 2 ^ 151 ≤ r ^ U) :
    mean Stock.key (fun s => ind (E s)) ≤ .ofReal (2 ^ (-151 : ℝ)) := by
  have m := markov Stock.key (fun s => .ofReal (r ^ weighted s)) (.ofReal (r ^ U))
  rw [mean_key hr.le] at m
  refine (mean_ind_mono Stock.key fun s _ e => ENNReal.ofReal_le_ofReal (hE s e)).trans ?_
  refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (r ^ U)) (by positivity) ENNReal.ofReal_ne_top).1 (m.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast h
/-- The numerator of the generating function at a / b. -/
def top (a b : ℕ) : ℕ := b ^ 16 + 2 * (a * b ^ 15 + a ^ 4 * b ^ 12 + a ^ 9 * b ^ 7 + a ^ 16)
theorem gen_div (a : ℕ) {b : ℕ} (hb : 0 < b) : gen (a / b) = top a b / (9 * b ^ 16) := by
  unfold gen top; push_cast; field_simp
set_option exponentiation.threshold 2000 in
theorem numbers (a b U : ℕ) (hb : 0 < b) (h : top a b ^ 1280 * top (a ^ 36) (b ^ 36) ^ 1536 * 2 ^ 151 * b ^ U ≤
      a ^ U * ((9 * b ^ 16) ^ 1280 * (9 * (b ^ 36) ^ 16) ^ 1536)) :
    gen (a / b) ^ 1280 * gen ((a / b) ^ 36) ^ 1536 * 2 ^ 151 ≤ (a / b : ℝ) ^ U := by
  rw [div_pow _ _ 36, ← Nat.cast_pow a, ← Nat.cast_pow b, gen_div _ hb, gen_div _ (pow_pos hb 36), div_pow, div_pow, div_pow,
    div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h
theorem low : mean Stock.key (fun s => ind (weighted s ≤ 257176)) ≤ .ofReal (2 ^ (-151 : ℝ)) :=
  chernoff (by norm_num) 257176 (fun _ e => pow_le_pow_of_le_one (by norm_num) (by norm_num) e)
    (numbers 511 512 _ (by decide) (by decide +kernel))
theorem high : mean Stock.key (fun s => ind (508000 ≤ weighted s)) ≤ .ofReal (2 ^ (-151 : ℝ)) :=
  chernoff (by norm_num) 508000 (fun _ e => pow_le_pow_right₀ (by norm_num) e)
    (numbers 513 512 _ (by decide) (by decide +kernel))
theorem mean_made (g : Pair → ℝ≥0∞) : mean Made.law (fun κ => g κ.s) = mean Stock.key g := by
  simp only [Made.law, mean_bind', mean_pure', mean_const]
end KeyTail
open KeyTail

theorem tailKey : TailKey := by
  refine ⟨?_, fun κ _ h => ?_⟩
  · refine (mean_ind_mono _ (E' := fun κ => weighted κ.s ≤ 257176 ∨ 508000 ≤ weighted κ.s) fun κ _ h => ?_).trans ?_
    · by_contra c
      refine h ⟨by rw [value_zero]; omega, ?_⟩
      have s := sides_le κ.s
      have a : (weighted κ.s : ℤ) ≤ 508000 := by omega
      have b := pow_le_pow_left₀ (Int.natCast_nonneg _) a 2
      rw [tested_one, P']
      generalize sideSum (correlation 1 36 κ.s κ.s · ^ 2) = y at s ⊢
      generalize (weighted κ.s : ℤ) = x at s a b ⊢
      norm_num at b ⊢
      linarith
    · rw [mean_made fun s => ind (weighted s ≤ 257176 ∨ 508000 ≤ weighted s)]
      refine (mean_ind_or_le ..).trans ((add_le_add low high).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul, ← Real.rpow_one_add' zero_le_two (by norm_num)]
      norm_num
  · rw [tested_one] at h
    rw [KeyTest, zero_eq]
    have s0 : 0 ≤ sideSum (correlation 1 36 κ.s κ.s · ^ 2) := sum_nonneg fun _ _ => sq_nonneg _
    generalize sideSum (correlation 1 36 κ.s κ.s · ^ 2) = y at h s0 ⊢
    generalize (weighted κ.s : ℤ) = x at h ⊢
    have h' : 171500 * (x : ℝ) + y ≤ 82261899999 := by exact_mod_cast h
    have y0 : (0 : ℝ) ≤ y := by exact_mod_cast s0
    have r2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1250 * y)
    nlinarith [sq_nonneg (√(1250 * (y : ℝ)) - 4375000)]
end Graupel.Keygen.Whole
