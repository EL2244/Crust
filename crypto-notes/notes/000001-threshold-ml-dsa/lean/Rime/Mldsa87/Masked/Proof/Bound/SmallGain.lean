import Rime.Mldsa87.Masked.Statement.Number
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Bound
open Real Finset Shared.Games Common
structure Low (v : Gains) (B : ℕ) : Prop where
  hideX : ∀ k ≤ 16, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ 16, ∀ n ≤ B, ∀ μ, 0 ≤ μ → 0 ≤ v.hideE k n μ ∧ v.hideE k n μ ≤ 2 ^ 142 * μ
  collide : ∀ k ≤ 16, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.collide k n μ ≤ 2 ^ 426 * μ
  fresh : ∀ k ≤ 16, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(2 ^ 142 * m * μ) ∧
    v.freshE k n m μ ≤ 2 ^ 142 * m * μ
  factor : ∀ k ≤ 16, ∀ n ≤ B, ∀ M, v.factor k n M ≤ 2 ^ 429 / M
theorem Low.under {v : Gains} {B B' n₀ : ℕ} {c : ℕ → ℕ} (h : Low v B) (hc : ∀ k ≤ 16, c k ≤ 16) (hB : B' + 16 * n₀ ≤ B) :
    Low (v.under c n₀) B' :=
  have l : ∀ k ≤ 16, ∀ n ≤ B', n + k * n₀ ≤ B := fun k hk n hn => by have := Nat.mul_le_mul_right n₀ hk; omega
  ⟨fun k hk n => h.hideX _ (hc k hk) _, fun k hk n hn => h.hideE _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.collide _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.fresh _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.factor _ (hc k hk) _ (l k hk n hn)⟩
theorem sqrt_le {a A : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) : √a ≤ A := sqrt_le_iff.2 ⟨hA, h⟩
theorem root_le {a x A X : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) (h0 : 0 ≤ x) (hx : x ≤ X) : (√a + x) ^ 2 ≤ (A + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) h0) (add_le_add (sqrt_le hA h) hx) 2
theorem low_looks {q d h N : ℕ} (w : Within q d h N) : Low (looks q d h) (3 * 2 ^ 140) := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  have q' : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w2
  have d' : (d : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w1.trans w2
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have kh (k : ℕ) (hk : k ≤ 16) : (k : ℝ) * h ≤ 16 * 2 ^ 90 := by exact_mod_cast Nat.mul_le_mul hk w4
  have kq (k : ℕ) (hk : k ≤ 16) : (k : ℝ) * q ≤ 16 * 2 ^ 120 := by exact_mod_cast Nat.mul_le_mul hk w2
  have nn (n : ℕ) (hn : n ≤ 3 * 2 ^ 140) : (n : ℝ) ≤ 3 * 2 ^ 140 := by exact_mod_cast hn
  refine ⟨fun k hk n μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, ?_⟩,
    fun k hk n hn μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, ?_⟩,
    fun k hk n hn μ hμ => (min_le_left _ _).trans ?_, fun k hk n hn m μ hμ => ?_, fun k hk n hn M => (min_le_left _ _).trans ?_⟩
  · have : (k : ℝ) ≤ 16 := by exact_mod_cast hk
    have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul this dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
    exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
  · exact mul_le_mul_of_nonneg_right (by linarith [kh k hk, nn n hn]) hμ
  · have k' : (k : ℝ) ≤ 16 := by exact_mod_cast hk
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 31 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 31 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 31 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 125 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((show _ ≤ ((2 : ℝ) ^ 142) ^ 2 * 2 ^ 142 from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith [nn n hn]) 2) (by linarith [nn n hn]) (by positivity) (by positivity)).trans (by norm_num)) hμ
  · have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ 2 ^ 142 * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ 2 ^ 142 := by linarith [kh k hk, kq k hk, nn n hn]
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · have s : 2 * (k : ℝ) * q + (n + k * h) ≤ 2 ^ 142 := by linarith [kh k hk, kq k hk, nn n hn]
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * (2 ^ 142) ^ 3 := by gcongr
    linarith [show (4 : ℝ) ^ 2 * (2 ^ 142) ^ 3 / 3 ≤ 2 ^ 429 by norm_num]
theorem hop_le {v : Gains} {B : ℕ} (L : Low v B) {k n : ℕ} (hk : k ≤ 16) (hn : n ≤ B) {μ : ℝ} (j : ℕ) (h0 : 0 ≤ μ)
    (h : μ ≤ 1 / 2 ^ (2 * j)) : 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 / 2 ^ j ∧ v.hideE k n μ ≤ 2 ^ 142 / 2 ^ (2 * j) :=
  ⟨(L.hideX k hk n μ h0).1, (L.hideX k hk n μ h0).2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ j) (by positivity)
    (h.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (le_of_eq (by ring))),
    (L.hideE k hk n hn μ h0).2.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (le_of_eq (by ring)))⟩
theorem search_le {q d h N n : ℕ} (w : Within q d h N) (hn : n ≤ 2 ^ 140) : (looks q d h).search 1 n (1 / 2 ^ 512) ≤ 1 / 2 ^ 200 := by
  obtain ⟨-, -, w3, w4, -⟩ := w
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have n' : (n : ℝ) ≤ 2 ^ 140 := by exact_mod_cast hn
  have b : √(((1 : ℕ) : ℝ) * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 110 := sqrt_le (by norm_num) (by
    rw [Nat.cast_one, one_mul]; exact (mul_le_mul_of_nonneg_right dq (by norm_num)).trans (by norm_num))
  refine (root_le (A := 1 / 2 ^ 110) (X := 2 * (1 / 2 ^ 110)) (by norm_num) ?_ (by positivity) (by linarith)).trans (by norm_num)
  rw [Nat.cast_one, one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add n' h') (by norm_num)).trans (by norm_num)

theorem exp_le {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) (h1 : y < 1) : exp x ≤ 1 / (1 - y) :=
  (exp_le_exp.2 h).trans (exp_bound_div_one_sub_of_interval h0 h1)
theorem exp_parts {x y : ℝ} (n : ℕ) (h : x ≤ n * y) (h0 : 0 ≤ y) (h1 : y < 1) : exp x ≤ (1 / (1 - y)) ^ n :=
  (exp_le_exp.2 h).trans (by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le (exp_le le_rfl h0 h1) n)
theorem rpow_by {x c η E : ℝ} (j : ℕ) (h0 : 0 ≤ x) (h : x ≤ c) (hc : 1 / 2 ^ j ≤ c) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (hE : exp (j * 0.6932 * η) ≤ E) : x ^ (1 - η) ≤ c * E := by
  have p : 0 < c := lt_of_lt_of_le (by positivity) hc
  have l : -(j * 0.6932) ≤ log c := by
    have := log_le_log (by positivity) hc
    rw [one_div, log_inv, log_pow] at this
    have : (j : ℝ) * log 2 ≤ j * 0.6932 := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg _)
    linarith
  refine (rpow_le_rpow h0 h (by linarith)).trans ?_
  rw [rpow_sub p, rpow_one, div_eq_mul_inv, ← rpow_neg p.le, rpow_def_of_pos p]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by nlinarith)).trans hE) p.le
theorem sum_le {ι : Type} (s : Finset ι) {f : ι → ℝ} {ε : ℝ} {m : ℕ} (h : ∀ i, f i ≤ ε) (h0 : 0 ≤ ε) (hm : #s ≤ m) : ∑ i ∈ s, f i ≤ m * ε :=
  (sum_le_card_nsmul s f ε fun i _ => h i).trans (by rw [nsmul_eq_mul]; gcongr)
theorem over_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) / s ≤ c) : (0 : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ c :=
  ⟨by positivity, le_trans (by gcongr) hc⟩
theorem square_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) ^ 2 / s ≤ c) : (a : ℝ) ^ 2 / s ≤ c := le_trans (by gcongr) hc
end Rime.Mldsa87.MaskedForm.Bound
