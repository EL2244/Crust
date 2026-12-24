import Rime.Mldsa87.Stamped.Statement.Small
import Rime.Proof.Bound.SmallGain
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.Bound
open Real Shared.Games Common
open Rime.Bound (sqrt_le root_le)
structure Low (v : Gains) (κ B : ℕ) : Prop where
  hideX : ∀ k ≤ κ, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ κ, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.hideE k n μ ≤ 2 ^ 141 * μ
  search : ∀ k ≤ κ, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.search k n μ ≤ 2 ^ 157 * μ
  collide : ∀ k ≤ κ, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.collide k n μ ≤ 2 ^ 424 * μ
  fresh : ∀ k ≤ κ, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(2 ^ 141 * m * μ) ∧
    v.freshE k n m μ ≤ 2 ^ 141 * m * μ
  factor : ∀ k ≤ κ, ∀ n ≤ B, ∀ M, v.factor k n M ≤ 2 ^ 426 / M
  plus : v.Plus
structure LowM (g : More) (κ B : ℕ) : Prop where
  part : ∀ k ≤ κ, ∀ n ≤ B, 0 ≤ g.partX k n (2 ^ 440) ∧ g.partX k n (2 ^ 440) ≤ 1 / 2 ^ 62 ∧ g.partE k n (2 ^ 440) ≤ 0
  backX : ∀ k ≤ κ, ∀ n μ, 0 ≤ μ → g.backX k n μ ≤ 2 ^ 78 * √μ
  backE : ∀ k ≤ κ, ∀ n ≤ B, ∀ μ, 0 ≤ μ → g.backE k n μ ≤ 2 ^ 141 * μ
  mark : ∀ k ≤ κ, ∀ n ≤ B, g.mark k n ≤ 8 * (2 ^ 76) ^ 2
  back : ∀ k n μ, 0 ≤ μ → 0 ≤ g.backX k n μ ∧ 0 ≤ g.backE k n μ
variable {κ κ' B B' n₀ : ℕ} {c : ℕ → ℕ}
theorem own_le (hB : B' + κ' * n₀ ≤ B) : ∀ k ≤ κ', ∀ n ≤ B', n + k * n₀ ≤ B := fun k hk n hn => by
  have := Nat.mul_le_mul_right n₀ hk; omega
theorem Low.under {v : Gains} (h : Low v κ B) (hc : ∀ k ≤ κ', c k ≤ κ) (hB : B' + κ' * n₀ ≤ B) : Low (v.under c n₀) κ' B' :=
  have l := own_le hB
  ⟨fun k hk _ => h.hideX _ (hc k hk) _, fun k hk n hn => h.hideE _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.search _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.collide _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.fresh _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.factor _ (hc k hk) _ (l k hk n hn),
    fun _ _ => h.plus _ _⟩
theorem LowM.under {g : More} (h : LowM g κ B) (hc : ∀ k ≤ κ', c k ≤ κ) (hB : B' + κ' * n₀ ≤ B) : LowM (g.under c n₀) κ' B' :=
  have l := own_le hB
  ⟨fun k hk n hn => h.part _ (hc k hk) _ (l k hk n hn), fun k hk _ => h.backX _ (hc k hk) _,
    fun k hk n hn => h.backE _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.mark _ (hc k hk) _ (l k hk n hn),
    fun _ _ => h.back _ _⟩
variable {q d h N : ℕ} (w : Inside q d h N)
include w
theorem inside {k n : ℕ} (hk : k ≤ 16) (hn : n ≤ 2 ^ 140) : (k : ℝ) ≤ 16 ∧ (q : ℝ) ≤ 2 ^ 120 ∧ (d : ℝ) ≤ 2 ^ 120 ∧
    (d : ℝ) * q ≤ 2 ^ 150 ∧ (k : ℝ) * h ≤ 16 * 2 ^ 90 ∧ (k : ℝ) * q ≤ 16 * 2 ^ 120 ∧ (n : ℝ) ≤ 2 ^ 140 ∧ (h : ℝ) ≤ 2 ^ 90 := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  exact ⟨by exact_mod_cast hk, by exact_mod_cast w2, by exact_mod_cast w1.trans w2, by exact_mod_cast w3,
    by exact_mod_cast Nat.mul_le_mul hk w4, by exact_mod_cast Nat.mul_le_mul hk w2, by exact_mod_cast hn, by exact_mod_cast w4⟩
theorem layers_le {k : ℕ} (hk : k ≤ 16) {μ : ℝ} (hμ : 0 ≤ μ) : 2 * √(k * d * q * μ) ≤ 2 ^ 78 * √μ := by
  obtain ⟨k', -, -, dq, -⟩ := inside w hk (Nat.zero_le _)
  have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
    rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul k' dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
  exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
theorem own_mul {k n : ℕ} (hk : k ≤ 16) (hn : n ≤ 2 ^ 140) {μ : ℝ} (hμ : 0 ≤ μ) : ((n : ℝ) + k * h) * μ ≤ 2 ^ 141 * μ := by
  obtain ⟨-, -, -, -, kh, -, n', -⟩ := inside w hk hn
  exact mul_le_mul_of_nonneg_right (by linarith) hμ
theorem low_looks : Low (looks q d h) 16 (2 ^ 140) := by
  refine ⟨fun k hk n μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, layers_le w hk hμ⟩, fun k hk n hn μ hμ => own_mul w hk hn hμ,
    fun k hk n hn μ hμ => ?_, fun k hk n hn μ hμ => (min_le_left _ _).trans ?_, fun k hk n hn m μ hμ => ?_,
    fun k hk n hn M => (min_le_left _ _).trans ?_,
    fun _ _ _ _ _ => by simp only [looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity⟩
  · have a : ((n : ℝ) + k * h) * μ ≤ (2 ^ 71 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ]; exact (own_mul w hk hn hμ).trans (mul_le_mul_of_nonneg_right (by norm_num) hμ)
    refine (root_le (by positivity) a (by positivity) (layers_le w hk hμ)).trans ?_
    rw [← add_mul, mul_pow, sq_sqrt hμ]; exact mul_le_mul_of_nonneg_right (by norm_num) hμ
  · obtain ⟨k', q', d', -, kh, -, n', -⟩ := inside w hk hn
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 31 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 31 * 2 ^ 120 := by gcongr
      linarith
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 31 * 2 ^ 120 := by gcongr
      linarith
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 125 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((show _ ≤ ((2 : ℝ) ^ 141) ^ 2 * 2 ^ 141 from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith) 2) (by linarith) (by positivity) (by positivity)).trans (by norm_num)) hμ
  · obtain ⟨-, -, -, -, kh, kq, n', -⟩ := inside w hk hn
    have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ 2 ^ 141 * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · obtain ⟨-, -, -, -, kh, kq, n', -⟩ := inside w hk hn
    have s : 2 * (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * (2 ^ 141) ^ 3 := by gcongr
    linarith [show (4 : ℝ) ^ 2 * (2 ^ 141) ^ 3 / 3 ≤ 2 ^ 426 by norm_num]
theorem lowM_looks : LowM (.looks q d h) 16 (2 ^ 140) := by
  refine ⟨fun k hk n hn => ⟨le_min (by simp only [More.quantum]; positivity) (by positivity), (min_le_right _ _).trans ?_, le_rfl⟩,
    fun k hk n μ hμ => layers_le w hk hμ, fun k hk n hn μ hμ => own_mul w hk hn hμ, fun k hk n hn => ?_,
    fun _ _ _ _ => by simp only [More.looks, More.quantum]; constructor <;> positivity⟩
  · obtain ⟨k', -, -, dq, kh, kq, n', -⟩ := inside w hk hn
    have N' : (n : ℝ) + k * h ≤ 2 ^ 141 := by linarith
    have a : √((2 * k * q + ((n : ℝ) + k * h)) * d * q) ≤ 2 ^ 146 := sqrt_le (by norm_num) (by
      rw [mul_assoc]; exact (mul_le_mul (show _ ≤ (2 : ℝ) ^ 142 by linarith) dq (by positivity) (by norm_num)).trans (by norm_num))
    have b : √(2 * k * q * ((n : ℝ) + k * h)) ≤ 2 ^ 133 := sqrt_le (by norm_num)
      ((mul_le_mul (show _ ≤ (2 : ℝ) ^ 125 by linarith) N' (by positivity) (by norm_num)).trans (by norm_num))
    have e := mul_le_mul (mul_le_mul_of_nonneg_left k' (show (0 : ℝ) ≤ 74 by norm_num)) a (sqrt_nonneg _) (by norm_num)
    have r : √((2 ^ 440 : ℕ) : ℝ) = 2 ^ 220 := by rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    rw [r, div_le_iff₀ (by positivity)]
    norm_num at e b N' ⊢; linarith
  · obtain ⟨-, -, -, dq, -, -, n', h'⟩ := inside w hk hn
    have a : √((d : ℝ) * q) ≤ 2 ^ 75 := sqrt_le (by norm_num) (dq.trans (by norm_num))
    have b : √((n : ℝ) + h) ≤ 2 ^ 71 := sqrt_le (by norm_num) (by linarith [show (2 : ℝ) ^ 140 + 2 ^ 90 ≤ (2 ^ 71) ^ 2 by norm_num])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [show (2 : ℝ) ^ 75 + 2 ^ 71 / 2 ≤ 2 ^ 76 by norm_num]) 2)
      (by norm_num)
omit w in
theorem hop_le {v : Gains} (L : Low v κ B) {k n : ℕ} (hk : k ≤ κ) (hn : n ≤ B) {μ : ℝ} (j : ℕ) (h0 : 0 ≤ μ) (h : μ ≤ 1 / 2 ^ (2 * j)) :
    0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 / 2 ^ j ∧ v.hideE k n μ ≤ 2 ^ 141 / 2 ^ (2 * j) :=
  ⟨(L.hideX k hk n μ h0).1, (L.hideX k hk n μ h0).2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ j) (by positivity)
    (h.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (le_of_eq (by ring))),
    (L.hideE k hk n hn μ h0).trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (le_of_eq (by ring)))⟩
end Rime.Mldsa87.Bound
