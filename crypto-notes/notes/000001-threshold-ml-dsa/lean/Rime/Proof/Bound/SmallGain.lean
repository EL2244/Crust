import Rime.Proof.Bound.Statement.Small
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Bound
open Real Shared.Games Common
structure Low (v : Gains) (B : ℕ) : Prop where
  hideX : ∀ k ≤ 8, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ 8, ∀ n ≤ B, ∀ μ, 0 ≤ μ → 0 ≤ v.hideE k n μ ∧ v.hideE k n μ ≤ 2 ^ 141 * μ
  collide : ∀ k ≤ 8, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.collide k n μ ≤ 2 ^ 424 * μ
  fresh : ∀ k ≤ 8, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(2 ^ 141 * m * μ) ∧
    v.freshE k n m μ ≤ 2 ^ 141 * m * μ
  factor : ∀ k ≤ 8, ∀ n ≤ B, ∀ M, v.factor k n M ≤ 2 ^ 426 / M
theorem Low.under {v : Gains} {B B' n₀ : ℕ} {c : ℕ → ℕ} (h : Low v B) (hc : ∀ k ≤ 8, c k ≤ 8) (hB : B' + 8 * n₀ ≤ B) :
    Low (v.under c n₀) B' :=
  have l : ∀ k ≤ 8, ∀ n ≤ B', n + k * n₀ ≤ B := fun k hk n hn => by have := Nat.mul_le_mul_right n₀ hk; omega
  ⟨fun k hk n => h.hideX _ (hc k hk) _, fun k hk n hn => h.hideE _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.collide _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.fresh _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.factor _ (hc k hk) _ (l k hk n hn)⟩
theorem sqrt_le {a A : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) : √a ≤ A := sqrt_le_iff.2 ⟨hA, h⟩
theorem root_le {a x A X : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) (h0 : 0 ≤ x) (hx : x ≤ X) : (√a + x) ^ 2 ≤ (A + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) h0) (add_le_add (sqrt_le hA h) hx) 2
theorem root_at {κ a x A X : ℝ} (hκ : 1 ≤ κ) (hA : 0 ≤ A) (h : a ≤ κ * A ^ 2) (h0 : 0 ≤ x) (hx : x ≤ X) :
    (√a + x) ^ 2 ≤ κ * (A + X) ^ 2 := by
  have r : 1 ≤ √κ := one_le_sqrt.2 hκ
  rw [show κ * (A + X) ^ 2 = (√κ * A + √κ * X) ^ 2 by rw [← mul_add, mul_pow, sq_sqrt (by linarith)]]
  exact root_le (by positivity) (h.trans (le_of_eq (by rw [mul_pow, sq_sqrt (by linarith)]))) h0
    (hx.trans (le_mul_of_one_le_left (h0.trans hx) r))
theorem exists_scale {δ : ℝ} (h : 1 / 2 ^ 73 ≤ δ) : ∃ κ, 1 ≤ κ ∧ δ = κ * (1 / 2 ^ 73) := ⟨2 ^ 73 * δ, by linarith, by ring⟩
theorem low_quantum {q d h N : ℕ} (w : Within q d h N) : Low (Gains.quantum q d h) (2 ^ 140) := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  have q' : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w2
  have d' : (d : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w1.trans w2
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have kh (k : ℕ) (hk : k ≤ 8) : (k : ℝ) * h ≤ 8 * 2 ^ 90 :=
    mul_le_mul (by exact_mod_cast hk) h' (Nat.cast_nonneg _) (by norm_num)
  have kq (k : ℕ) (hk : k ≤ 8) : (k : ℝ) * q ≤ 8 * 2 ^ 120 :=
    mul_le_mul (by exact_mod_cast hk) q' (Nat.cast_nonneg _) (by norm_num)
  have nn (n : ℕ) (hn : n ≤ 2 ^ 140) : (n : ℝ) ≤ 2 ^ 140 := by exact_mod_cast hn
  refine ⟨fun k hk n μ hμ => ⟨by simp only [Gains.quantum]; positivity, ?_⟩, fun k hk n hn μ hμ => ⟨by simp only [Gains.quantum]; positivity, ?_⟩,
    fun k hk n hn μ hμ => ?_, fun k hk n hn m μ hμ => ?_, fun k hk n hn M => ?_⟩
  · have : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul this dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
    exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
  · exact mul_le_mul_of_nonneg_right (by linarith [kh k hk, nn n hn]) hμ
  · have k' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 16 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 16 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 16 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 125 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((show _ ≤ ((2 : ℝ) ^ 141) ^ 2 * 2 ^ 141 from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith [nn n hn]) 2) (by linarith [nn n hn]) (by positivity) (by positivity)).trans (by norm_num)) hμ
  · have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ 2 ^ 141 * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith [kh k hk, kq k hk, nn n hn]
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · have s : 2 * (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith [kh k hk, kq k hk, nn n hn]
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * (2 ^ 141) ^ 3 := by gcongr
    linarith [show (4 : ℝ) ^ 2 * (2 ^ 141) ^ 3 / 3 ≤ 2 ^ 426 by norm_num]
theorem rpow_small {x θ : ℝ} (n : ℕ) (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ (n + 1)) (hθ : n / (n + 1 : ℝ) ≤ θ) : x ^ θ ≤ 1 / 2 ^ n := by
  have p : (0 : ℝ) < n + 1 := by positivity
  refine (rpow_le_rpow h0 h (le_trans (by positivity) hθ)).trans
    ((rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) hθ).trans (le_of_eq ?_))
  rw [← one_div_pow, ← one_div_pow, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast]
  congr 1; push_cast; field_simp
theorem exp_le {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) (h1 : y < 1) : exp x ≤ 1 / (1 - y) :=
  (exp_le_exp.2 h).trans (exp_bound_div_one_sub_of_interval h0 h1)
theorem rpow_near {x c η : ℝ} (h0 : 0 ≤ x) (h : x ≤ c) (hc : 1 / 2 ^ 76 ≤ c) (η0 : 0 ≤ η) (η1 : 76 * η < 1) :
    x ^ (1 - η) ≤ c * (1 / (1 - 76 * η)) := by
  have p : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have l : -76 ≤ log c := by
    have := log_le_log (by norm_num) hc
    rw [one_div, log_inv, log_pow] at this
    push_cast at this; linarith [log_two_lt_d9]
  refine (rpow_le_rpow h0 h (by linarith)).trans ?_
  rw [rpow_sub p, rpow_one, div_eq_mul_inv, ← rpow_neg p.le, rpow_def_of_pos p]
  exact mul_le_mul_of_nonneg_left (exp_le (by nlinarith) (by positivity) η1) p.le
theorem search_le {q d h N n : ℕ} (w : Within q d h N) (hn : n ≤ 2 ^ 140) : (Gains.quantum q d h).search 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 200 := by
  obtain ⟨-, -, w3, w4, -⟩ := w
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have n' : (n : ℝ) ≤ 2 ^ 140 := by exact_mod_cast hn
  have b : √(((1 : ℕ) : ℝ) * d * q * (1 / 2 ^ 384)) ≤ 1 / 2 ^ 110 := sqrt_le (by norm_num) (by
    rw [Nat.cast_one, one_mul]; exact (mul_le_mul_of_nonneg_right dq (by norm_num)).trans (by norm_num))
  refine (root_le (A := 1 / 2 ^ 110) (X := 2 * (1 / 2 ^ 110)) (by norm_num) ?_ (by positivity) (by linarith)).trans (by norm_num)
  rw [Nat.cast_one, one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add n' h') (by norm_num)).trans (by norm_num)
theorem search_corner_lt (μ : ℝ) (h : 0 < μ) : 2 ^ 152 * μ < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 μ := by
  have a : 0 < √((((0 : ℕ) : ℝ) + (1 : ℕ) * (2 ^ 90 : ℕ)) * μ) := sqrt_pos.2 (by positivity)
  have b := sq_sqrt (show 0 ≤ ((1 : ℕ) : ℝ) * (2 ^ 30 : ℕ) * (2 ^ 120 : ℕ) * μ by positivity)
  have c := sqrt_nonneg (((1 : ℕ) : ℝ) * (2 ^ 30 : ℕ) * (2 ^ 120 : ℕ) * μ)
  simp only [Gains.quantum]
  generalize √((((0 : ℕ) : ℝ) + (1 : ℕ) * (2 ^ 90 : ℕ)) * μ) = x at *
  generalize √(((1 : ℕ) : ℝ) * (2 ^ 30 : ℕ) * (2 ^ 120 : ℕ) * μ) = y at *
  push_cast at b
  nlinarith [mul_nonneg a.le c, mul_pos a a]
theorem search_price_le {q d h n : ℕ} (w : d * q ≤ 2 ^ 150) (hh : h ≤ 2 ^ 115) (hn : n ≤ 2 ^ 146) {μ : ℝ} (h0 : 0 ≤ μ) :
    (Gains.quantum q d h).search 1 n μ ≤ 1266 / 1000 * 2 ^ 152 * μ := by
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w
  have h' : (h : ℝ) ≤ 2 ^ 115 := by exact_mod_cast hh
  have n' : (n : ℝ) ≤ 2 ^ 146 := by exact_mod_cast hn
  have r := sqrt_nonneg μ
  have b : √(((1 : ℕ) : ℝ) * d * q * μ) ≤ 2 ^ 75 * √μ := sqrt_le (mul_nonneg (by norm_num) r) (by
    rw [Nat.cast_one, one_mul, mul_pow, sq_sqrt h0]; exact mul_le_mul_of_nonneg_right (dq.trans (by norm_num)) h0)
  refine (root_le (A := 10001 / 10000 * 2 ^ 73 * √μ) (X := 2 * (2 ^ 75 * √μ)) (by positivity) ?_ (by positivity) (by linarith)).trans ?_
  · rw [Nat.cast_one, one_mul, mul_pow, sq_sqrt h0]
    exact mul_le_mul_of_nonneg_right ((add_le_add n' h').trans (by norm_num)) h0
  · rw [← mul_assoc, ← add_mul, mul_pow, sq_sqrt h0]
    exact mul_le_mul_of_nonneg_right (by norm_num) h0
end Rime.Bound
