import Adaptive.Tables.Proof.WeakGap
import Graupel.Moves.Quantum.Witness.Size
import Graupel.Moves.Quantum.Witness.WeakSizeSpec
/-! # Across resharing, by weak tests: the size of the bound, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Sizes
open Real Finset Graupel.Proof.Two.Flood Graupel.Sizes
open Graupel.Adaptive.Sizes (error_le')
open Graupel.Reshare.Moves.Steady.Sizes (root Inner inner deep shallow Close above under')
open Adaptive.Tables.Box (reach)
set_option exponentiation.threshold 600

theorem sigma_four : 1.28623 ≤ Quantum.Weak.sigma (log 4) ∧ Quantum.Weak.sigma (log 4) ≤ 1.28624 := by
  have p : 0 < √((4 + 4⁻¹) / 2 : ℝ) := sqrt_pos.2 (by norm_num)
  have a : (1.4577379 : ℝ) ≤ √((4 + 4⁻¹) / 2) := le_sqrt_of_sq_le (by norm_num)
  have b : √((4 + 4⁻¹) / 2 : ℝ) ≤ 1.457738 := root (by norm_num) (by norm_num)
  rw [Quantum.Weak.sigma, sinh_eq, cosh_eq, exp_neg, exp_log (by norm_num), le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith
/-- The walk with steps of length ln 4 that ends at the root of the depth. -/
theorem reach_four {J d : ℕ} (hd : d = 16 ^ J) (X W : ℝ) :
    reach (log 4) J d X W = (J * Quantum.Weak.sigma (log 4) + 1) * √X + 2 * (2 * 4 ^ J - 1) * √W := by
  have e : exp (J * log 4) = 4 ^ J := by rw [exp_nat_mul, exp_log (by norm_num)]
  have s : √(d : ℝ) = 4 ^ J := by
    rw [hd, show ((16 ^ J : ℕ) : ℝ) = (4 ^ J) ^ 2 by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num]; exact sqrt_sq (by positivity)
  rw [reach, exp_neg, e, s, mul_inv_cancel₀ (by positivity)]; ring
theorem factor : Factor := fun X W => by
  obtain ⟨a, b⟩ := sigma_four
  have x := sqrt_nonneg X; have w := sqrt_nonneg W
  have a' := mul_le_mul_of_nonneg_right a x; have b' := mul_le_mul_of_nonneg_right b x
  rw [reach_four (J := 16) (by norm_num), reach_four (J := 10) (by norm_num)]
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
theorem far {D : ℝ} (h : D ≤ 1.0001 * 2 ^ 192) : Inner D (2 ^ (-58 : ℤ) * 1) (1 / 2 ^ 29) :=
  inner (s := 1.0001 / 2 ^ 30) (s' := 1.4143 / 2 ^ 30) (x := -59) (b := -58) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (le_trans (by norm_num) (le_two (-59) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
    (two_le (-58) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith)
theorem busy {D : ℝ} (h : D ≤ 3.0001 * 2 ^ 128) : Inner D (2 ^ (-121 : ℤ) * 1) (1.225 / 2 ^ 61) :=
  inner (s := 1.7321 / 2 ^ 62) (s' := 1.2248 / 2 ^ 61) (x := -122) (b := -121) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (le_trans (by norm_num) (le_two (-122) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
    (two_le (-121) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith)
/-- The bound is at least the square of a sum of three roots. -/
theorem three {D ε o X U m c x y r : ℝ} (D0 : 0 ≤ D) (o0 : 0 ≤ o) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (r0 : 0 ≤ r) (l : x ≤ X) (hy : y ^ 2 ≤ ε + U)
    (hr : r ^ 2 ≤ D / 2 ^ 251) : (y + r + x) ^ 2 ≤ bound D ε o X U m c := by
  refine le_add_of_nonneg_of_le o0 (pow_le_pow_left₀ (by positivity) (add_le_add (le_add_of_le_of_nonneg
    (add_le_add (le_sqrt_of_sq_le (hy.trans ?_)) (le_sqrt_of_sq_le hr)) (div_nonneg D0 (pow_nonneg zero_le_two _))) l) 2)
  exact le_add_of_le_of_nonneg (add_le_add (le_add_of_nonneg_right (rpow_nonneg zero_le_two _)) le_rfl)
    (rpow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _)
/-- The size lies between two numbers that close values of its roots give. -/
theorem between {t : ℕ → ℕ} {last k u J q d h : ℕ} {p x x' w r : ℝ} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ y r' y' : ℝ) (i : ℤ) (j : ℕ) (m : ℝ)
    (i' : ℤ) (j' : ℕ) (m' : ℝ) (inn : Inner (d * q + Adaptive.calls (q + h) (2 ^ 64)) w r)
    (ends : d = 16 ^ J ∧ x = i + j / (10 : ℕ) ∧ 0 ≤ m ∧ 2 ^ j ≤ m ^ 10 ∧ x' = i' + j' / (10 : ℕ) ∧ 0 ≤ m' ∧ m' ^ 10 ≤ 2 ^ j')
    (all : let s : ℝ := (last + 1) * 128 * k; let N : ℝ := 256 * ((last + 1) * k); let c : ℝ := h + 2 ^ 24 * ((2 ^ 64 : ℕ) + 1)
      let h' : ℝ := h + 2 ^ 10 * ((last + 1) * k); let b := s * p + s * (s - 1) / 2 ^ 256
      let ρ := (2 * (1 + s * p) + s * (s - 1) / 2 ^ 256) / (2 ^ 256 - (8 * d * q + h'))
      let e := 3 * c * (128 * (last + 1) + 1 + (last + 1) + 4 * u + 2 * u) / 2 ^ 256 + 2 * b + 3 * (N ^ 2 * (1 / 2 ^ 256)) + s * N * (1 / 2 ^ 256)
      let X (σ : ℝ) := 4 * (a₀ + a₁ + a₂ + a₃) + 2 * ((J * σ + 1) * a₄ + 2 * (2 * 4 ^ J - 1) * a₅)
      Close a₀ (d * q * (128 * (last + 1) + 1) / 2 ^ 256) ∧ Close a₁ (d * q * (last + 1) / 2 ^ 256) ∧
      Close a₂ (d * q * (4 * u) / 2 ^ 256) ∧ Close a₃ (d * q * (2 * u) / 2 ^ 256) ∧ Close a₄ b ∧ Close a₅ (q * ρ) ∧ Close a₆ (h' * ρ) ∧
      Close a₇ (d * q * ρ) ∧ 0 ≤ y ∧ 0 ≤ r' ∧ 0 ≤ y' ∧ r' ^ 2 ≤ (d * q + Adaptive.calls (q + h) (2 ^ 64)) / 2 ^ 251 ∧
      y ^ 2 ≤ 2 ^ (-131 : ℤ) * 1.064 + e + 2 * (a₆ + 2 * a₇) ^ 2 + 3 * (s * (2 ^ (-175 : ℤ) * 1.148)) ∧
      2 ^ (-131 : ℤ) * 1.0718 + 1 / 2 ^ 193 + e + 2 * (1.0002 * (a₆ + 2 * a₇)) ^ 2 + 3 * (s * (2 ^ (-175 : ℤ) * 1.149)) + w ≤ y' ^ 2 ∧
      2 ^ i * m ≤ (y + r' + X 1.28623) ^ 2 ∧ (y' + r + 1.0002 * X 1.28624) ^ 2 ≤ 2 ^ i' * m') :
    Within x (even t last k u J q d h p) x' := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, y0, r0, y1, hr, hy, hy', lo, hi⟩ := all
  obtain ⟨hd, ex, m0, em, ex', m1, em'⟩ := ends
  have e₁ : slots (L := ⟨last, t, fun _ => 128⟩) (fun _ => k) = (last + 1) * 128 * k := by simp [slots, filter_true_of_mem, mul_assoc]
  have e₂ : ((∑ _r : Fin (last + 1), k : ℕ) : ℝ) = (last + 1) * k := by simp
  have e₃ : (strings (L := ⟨last, t, fun _ => 128⟩) (fun _ => k) h : ℝ) = h + 2 ^ 10 * ((last + 1) * k) := by
    rw [strings]; push_cast; rw [← Nat.cast_sum, e₂]; norm_num
  have s0 : (0 : ℝ) ≤ (last + 1) * 128 * k := by positivity
  have g := mul_le_mul_of_nonneg_left Moves.Sizes.failure_le s0
  have g' := mul_le_mul_of_nonneg_left (le_two (x := -174.8) (-175) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) s0
  have f := le_two (x := -130.91) (-131) 9 100 1.064 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have D0 : 0 ≤ d * q + Adaptive.calls (q + h) (2 ^ 64) := by unfold Adaptive.calls; positivity
  have T0 : (0 : ℝ) ≤ 2 * (2 * 4 ^ J - 1) := by linarith [one_le_pow₀ (M₀ := ℝ) (a := 4) (n := J) (by norm_num)]
  have J0 : (0 : ℝ) ≤ J := J.cast_nonneg
  obtain ⟨σ₀, σ₁⟩ := sigma_four
  obtain ⟨p₀, l₀, u₀⟩ := h₀.root; obtain ⟨p₁, l₁, u₁⟩ := h₁.root; obtain ⟨p₂, l₂, u₂⟩ := h₂.root; obtain ⟨p₃, l₃, u₃⟩ := h₃.root
  obtain ⟨p₄, l₄, u₄⟩ := h₄.root; obtain ⟨p₅, l₅, u₅⟩ := h₅.root; obtain ⟨p₆, l₆, u₆⟩ := h₆.root; obtain ⟨p₇, l₇, u₇⟩ := h₇.root
  have c₀ := mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left σ₀ J0) 1) l₄ p₄ (by positivity)
  have c₁ := mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left σ₁ J0) 1) u₄ (sqrt_nonneg _) (by positivity)
  have t₀ := mul_le_mul_of_nonneg_left l₅ T0
  have t₁ := mul_le_mul_of_nonneg_left u₅ T0
  have z₀ := pow_le_pow_left₀ (by positivity) (add_le_add l₆ (mul_le_mul_of_nonneg_left l₇ zero_le_two)) 2
  have z₁ := pow_le_pow_left₀ (by positivity) ((add_le_add u₆ (mul_le_mul_of_nonneg_left u₇ zero_le_two)).trans_eq
    (show _ = 1.0002 * (a₆ + 2 * a₇) by ring)) 2
  have X0 : 0 ≤ 4 * (a₀ + a₁ + a₂ + a₃) + 2 * ((J * 1.28623 + 1) * a₄ + 2 * (2 * 4 ^ J - 1) * a₅) := by positivity
  simp only [Within, even, size, beside, under, rate, equal, e₁, e₂, e₃, reach_four hd, Fin.sum_univ_four, meets, Matrix.cons_val]
  refine ⟨((two_le i j 10 m ex (by norm_num) m0 em).trans lo).trans (three D0 le_rfl X0 y0 r0 (by linarith) (hy.trans (by linarith)) hr),
    (under' D0 inn (X0.trans (by linarith)) (by linarith) y1 (le_trans ?_ hy')).trans (hi.trans (le_two i' j' 10 m' ex' (by norm_num) m1 em'))⟩
  linarith [error_le']
theorem once : Once := fun _ =>
  ⟨between (1.00193 / 2 ^ 60) (1.41419 / 2 ^ 64) (1.41419 / 2 ^ 63) (0.99998 / 2 ^ 63) (1.99996 / 2 ^ 113) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.00411 / 2 ^ 62) (1.41419 / 2 ^ 62) (1.45359 / 2 ^ 62) (-115) 5 1.4143 (-115) 7 1.6244 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 72) (1.41419 / 2 ^ 76) (1.41419 / 2 ^ 75) (0.99998 / 2 ^ 75) (1.99996 / 2 ^ 113) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.45875 / 2 ^ 66) (1.41695 / 2 ^ 74) (1.48022 / 2 ^ 66) (-131) 2 1.1488 (-131) 4 1.3194 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 60) (1.41419 / 2 ^ 64) (1.41419 / 2 ^ 63) (0.99998 / 2 ^ 63) (0.99998 / 2 ^ 55) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.41421 / 2 ^ 55) (1.41419 / 2 ^ 62) (1.41428 / 2 ^ 55) (-100) 8 1.7412 (-99) 0 1 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 72) (1.41419 / 2 ^ 76) (1.41419 / 2 ^ 75) (0.99998 / 2 ^ 75) (0.99998 / 2 ^ 67) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.62109 / 2 ^ 66) (1.41695 / 2 ^ 74) (1.64045 / 2 ^ 66) (-125) 8 1.7412 (-124) 0 1 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])⟩
theorem often : Often := fun _ =>
  ⟨between (1.00193 / 2 ^ 60) (1.41419 / 2 ^ 64) (0.99998 / 2 ^ 47) (1.41419 / 2 ^ 48) (1.99997 / 2 ^ 89) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.00713 / 2 ^ 62) (1.41419 / 2 ^ 62) (1.45568 / 2 ^ 62) (-89) 5 1.4143 (-89) 6 1.5156 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 72) (1.41419 / 2 ^ 76) (0.99998 / 2 ^ 59) (1.41419 / 2 ^ 60) (1.99997 / 2 ^ 89) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.91922 / 2 ^ 66) (1.41695 / 2 ^ 74) (1.93571 / 2 ^ 66) (-113) 5 1.4143 (-113) 6 1.5156 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 60) (1.41419 / 2 ^ 64) (0.99998 / 2 ^ 47) (1.41419 / 2 ^ 48) (0.99998 / 2 ^ 43) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.41419 / 2 ^ 43) (1.41419 / 2 ^ 62) (1.41424 / 2 ^ 43) (-76) 9 1.8662 (-75) 0 1 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.00193 / 2 ^ 72) (1.41419 / 2 ^ 76) (0.99998 / 2 ^ 59) (1.41419 / 2 ^ 60) (0.99998 / 2 ^ 55) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.41419 / 2 ^ 55) (1.41695 / 2 ^ 74) (1.41424 / 2 ^ 55) (-101) 7 1.6246 (-101) 8 1.741 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])⟩
theorem chain : Chain := ⟨fun _ =>
  ⟨between (1.41419 / 2 ^ 50) (0.99998 / 2 ^ 53) (1.41419 / 2 ^ 52) (0.99998 / 2 ^ 52) (0.99998 / 2 ^ 90) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.00437 / 2 ^ 62) (1.41419 / 2 ^ 62) (1.45377 / 2 ^ 62) (-94) 1 1.0719 (-94) 3 1.231 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.41419 / 2 ^ 62) (0.99998 / 2 ^ 65) (1.41419 / 2 ^ 64) (0.99998 / 2 ^ 64) (0.99998 / 2 ^ 90) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.50379 / 2 ^ 66) (1.41695 / 2 ^ 74) (1.52466 / 2 ^ 66) (-118) 1 1.0719 (-118) 3 1.231 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.41419 / 2 ^ 50) (0.99998 / 2 ^ 53) (1.41419 / 2 ^ 52) (0.99998 / 2 ^ 52) (0.99998 / 2 ^ 44) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64)
      (1.41419 / 2 ^ 44) (1.41419 / 2 ^ 62) (1.41424 / 2 ^ 44) (-78) 8 1.7412 (-77) 0 1 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.41419 / 2 ^ 62) (0.99998 / 2 ^ 65) (1.41419 / 2 ^ 64) (0.99998 / 2 ^ 64) (0.99998 / 2 ^ 56) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 76)
      (1.41419 / 2 ^ 56) (1.41695 / 2 ^ 74) (1.41424 / 2 ^ 56) (-103) 6 1.5158 (-103) 8 1.741 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])⟩, fun _ =>
  ⟨between (1.41419 / 2 ^ 18) (0.99998 / 2 ^ 21) (1.41419 / 2 ^ 20) (0.99998 / 2 ^ 20) (0.99998 / 2 ^ 12) (1.41419 / 2 ^ 64) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 32)
      (1.41419 / 2 ^ 12) (1.41419 / 2 ^ 30) (1.41424 / 2 ^ 12) (-14) 9 1.8662 (-13) 0 1 (far (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.41419 / 2 ^ 30) (0.99998 / 2 ^ 33) (1.41419 / 2 ^ 32) (0.99998 / 2 ^ 32) (0.99998 / 2 ^ 24) (1.41419 / 2 ^ 64) (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 44)
      (1.41419 / 2 ^ 24) (1.41419 / 2 ^ 42) (1.41458 / 2 ^ 24) (-39) 7 1.6246 (-39) 8 1.741 (far (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])⟩⟩
theorem wide : Wide := fun _ =>
  ⟨between (1.41419 / 2 ^ 50) (0.99998 / 2 ^ 53) (0.99998 / 2 ^ 47) (1.41419 / 2 ^ 48) (0.99998 / 2 ^ 67) (1.41419 / 2 ^ 96) (0.99998 / 2 ^ 95) (1.41419 / 2 ^ 64)
      (1.85605 / 2 ^ 57) (1.41419 / 2 ^ 62) (1.85720 / 2 ^ 57) (-89) 8 1.7412 (-89) 9 1.866 (deep (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls]),
    between (1.41419 / 2 ^ 62) (0.99998 / 2 ^ 65) (0.99998 / 2 ^ 59) (1.41419 / 2 ^ 60) (0.99998 / 2 ^ 67) (1.41419 / 2 ^ 96) (0.99998 / 2 ^ 95) (1.41419 / 2 ^ 76)
      (1.85578 / 2 ^ 57) (1.41695 / 2 ^ 74) (1.85664 / 2 ^ 57) (-111) 8 1.7412 (-111) 9 1.866 (shallow (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])⟩
theorem quiet : Quiet := fun _ =>
  between (1.00193 / 2 ^ 60) (1.41419 / 2 ^ 64) 0 0 0 (1.41419 / 2 ^ 96) (1.41419 / 2 ^ 64) (1.41419 / 2 ^ 64)
      (1.78219 / 2 ^ 60) (1.22472 / 2 ^ 61) (1.91741 / 2 ^ 60) (-115) 7 1.6246 (-115) 9 1.866 (busy (by norm_num [Adaptive.calls])) (by norm_num) (by norm_num [Close, price, Adaptive.calls])
theorem reads : Reads := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => by
  simp only [limit, size, bound, h, h', mul_zero, zero_add]
theorem room : Room := fun L n q d h a => by
  rw [strings, mul_assoc]
  generalize ∑ r, n r = k at a
  rcases a with ⟨a, b, c⟩ | a
  · omega
  · nlinarith [Nat.zero_le (d * (h + 2 ^ 10 * k)), Nat.zero_le q, Nat.zero_le (h + 2 ^ 10 * k)]
theorem empty : Empty := fun _ _ _ _ L _ F B _ _ _ _ q d h M n u s J a a' s0 big => by
  have p : (0 : ℝ) ≤ d * q := by positivity
  have l0 : (0 : ℝ) ≤ L.last := by positivity
  have x0 := mul_nonneg zero_le_two (Adaptive.Tables.reach_nonneg s0 J d (a + equal n) (q * rate n a' q d h))
  have D0 : 0 ≤ d * q + Adaptive.calls (q + h) M := by unfold Adaptive.calls; positivity
  have low {a m k : ℝ} (k0 : 0 ≤ k) (hk : k ≤ d * q) (m0 : 0 ≤ m) {m' : ℝ} (hm : m ≤ m') (h : a ^ 2 ≤ k * m / 2 ^ 256) :
      a ≤ √(d * q * m' / 2 ^ 256) :=
    le_sqrt_of_sq_le (h.trans (div_le_div_of_nonneg_right (mul_le_mul hk hm m0 p) (by positivity)))
  have key (l : 1 ≤ ∑ i, 4 * √(d * q * meets L u i / 2 ^ 256)) {ε o U m c : ℝ} (o0 : 0 ≤ o) :
      1 ≤ bound (d * q + Adaptive.calls (q + h) M) ε o (beside n u s J a a' q d h) U m c :=
    (one_pow 2).symm.trans_le (above D0 o0 zero_le_one (le_add_of_le_of_nonneg l x0))
  have z₀ := sqrt_nonneg (d * q * (128 * (L.last + 1) + 1) / 2 ^ 256 : ℝ); have z₁ := sqrt_nonneg (d * q * (L.last + 1) / 2 ^ 256 : ℝ)
  have z₂ := sqrt_nonneg (d * q * (4 * u) / 2 ^ 256 : ℝ); have z₃ := sqrt_nonneg (d * q * (2 * u) / 2 ^ 256 : ℝ)
  simp only [Fin.sum_univ_four, meets, Matrix.cons_val] at key
  rcases big with b | ⟨b, b', c⟩ | ⟨b, c⟩ | b
  · have := low (a := 1 / 4) (m := 129) (m' := 128 * (L.last + 1) + 1) (k := 2 ^ 245) (by positivity) (by exact_mod_cast b) (by norm_num)
      (by linarith) (by norm_num)
    exact key (by linarith) ENNReal.toReal_nonneg
  · have b : (2 : ℝ) ^ 222 ≤ d * q := by exact_mod_cast b
    have b' : (2 : ℝ) ^ 22 ≤ L.last := by exact_mod_cast b'
    have c : (2 : ℝ) ^ 23 ≤ u := by exact_mod_cast c
    have r₀ := low (a := 0.176) (m := 2 ^ 29) (m' := 128 * (L.last + 1) + 1) (by positivity) b (by positivity) (by linarith) (by norm_num)
    have r₁ := low (a := 0.015) (m := 2 ^ 22) (m' := L.last + 1) (by positivity) b (by positivity) (by linarith) (by norm_num)
    have r₂ := low (a := 0.044) (m := 2 ^ 25) (m' := 4 * u) (by positivity) b (by positivity) (by linarith) (by norm_num)
    have r₃ := low (a := 0.031) (m := 2 ^ 24) (m' := 2 * u) (by positivity) b (by positivity) (by linarith) (by norm_num)
    exact key (by linarith) ENNReal.toReal_nonneg
  · have b : (2 : ℝ) ^ 217 ≤ d * q := by exact_mod_cast b
    have c : (2 : ℝ) ^ 32 ≤ u := by exact_mod_cast c
    have r₂ := low (a := 0.17) (m := 2 ^ 34) (m' := 4 * u) (by positivity) b (by positivity) (by linarith) (by norm_num)
    have r₃ := low (a := 0.125) (m := 2 ^ 33) (m' := 2 * u) (by positivity) b (by positivity) (by linarith) (by norm_num)
    exact key (by linarith) ENNReal.toReal_nonneg
  · have b : (2 : ℝ) ^ 249 ≤ h := by exact_mod_cast b
    have : 1 ≤ (d * q + Adaptive.calls (q + h) M) / 2 ^ 250 := by
      rw [one_le_div (by positivity), Adaptive.calls]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) M]
    exact le_add_of_nonneg_of_le ENNReal.toReal_nonneg (one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) this)
      (add_nonneg (sum_nonneg fun _ _ => by positivity) x0)))
theorem equal_nonneg {L : Line} (n : L.Place → ℕ) : 0 ≤ slots n ∧ 0 ≤ equal n := by
  rw [equal, slots, ← Nat.cast_sum]
  generalize ∑ s : Seat L with s.2.val < L.n s.1, n s.1 = m
  refine ⟨m.cast_nonneg, div_nonneg ?_ (by positivity)⟩
  rcases m with _ | m
  · simp
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
theorem costly : Costly := fun _ _ _ _ L _ F B _ ε δ γ q h M n u a a' e0 d0 g0 a0 => by
  obtain ⟨s0, k0⟩ := equal_nonneg n
  have w0 : 0 ≤ ∑ i, meets L u i := by simp only [Fin.sum_univ_four, meets, Matrix.cons_val]; positivity
  have one {J d : ℕ} {c k o m f : ℝ} (c0 : 0 ≤ c) (o0 : 0 ≤ o) (hc : ∀ X W, c * √X ≤ reach (log 4) J d X W) (hk : k ≤ (1.41421 + 2 * c) ^ 2) :
      k * a ≤ bound (d * q + Adaptive.calls (q + h) M) ε o (beside n u (log 4) J a a' q d h) (under n u a a' δ γ q d h M) m f := by
    have r := sqrt_nonneg a
    have x := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right k0 : a ≤ _)) c0).trans (hc _ (q * rate n a' q d h))
    refine le_trans ?_ (three (x := 2 * (c * √a)) (y := 1.41421 * √a) (r := 0) (by unfold Adaptive.calls; positivity) o0 (by positivity)
      (by positivity) le_rfl (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) (by linarith)) ?_
      ((zero_pow two_ne_zero).trans_le (by unfold Adaptive.calls; positivity)))
    · rw [show (1.41421 * √a + 0 + 2 * (c * √a)) ^ 2 = (1.41421 + 2 * c) ^ 2 * √a ^ 2 by ring, sq_sqrt a0]; gcongr
    · rw [mul_pow, sq_sqrt a0]
      refine le_add_of_nonneg_of_le e0 (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_)
        (by positivity)) (by positivity))
      nlinarith [sq_nonneg (√(strings n h * rate n a' q d h) + 2 * √(d * q * rate n a' q d h))]
  have c (J d : ℕ) (hd : d = 16 ^ J) (X W : ℝ) : (J * 1.28623 + 1) * √X ≤ reach (log 4) J d X W := by
    rw [reach_four hd]
    have : (0 : ℝ) ≤ 2 * (2 * 4 ^ J - 1) := by linarith [one_le_pow₀ (M₀ := ℝ) (a := 4) (n := J) (by norm_num)]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr; exact sigma_four.1
  exact ⟨one (by positivity) ENNReal.toReal_nonneg (c 16 _ (by norm_num)) (by norm_num),
    one (by positivity) ENNReal.toReal_nonneg (c 10 _ (by norm_num)) (by norm_num)⟩
theorem claims : Claims := ⟨factor, once, often, chain, wide, quiet, reads, room, empty, costly⟩
end Graupel.Reshare.Moves.Steady.Weak.Sizes
