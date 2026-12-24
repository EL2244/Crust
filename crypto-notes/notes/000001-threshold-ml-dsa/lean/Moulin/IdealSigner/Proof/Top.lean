import Moulin.IdealSigner.Proof.Lattices
import Moulin.IdealSigner.Proof.Stock
import Moulin.Proof.Rows.Num
/-! # The bound on the ideal signer -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Real
set_option exponentiation.threshold 6000
variable (C : Caps)

theorem bound_of {α : ℝ} (r : Range C α) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : Proof.Rows.Small v (34 * C.attempts + 6) C.attempts) {Y : ℝ}
    (hY : (sim C real verdict).chance A ≤ Y + 1 / 2 ^ 5000) : (game C .mu).chance A ≤ bound C.resharings C.attempts α Y := by
  obtain ⟨ha, hb, h1, h2⟩ := r
  obtain ⟨kv, ks⟩ := caller_keeps hv hs
  have small' : Proof.Rows.Small (v.under id 0) (34 * (caps C).opens + 6) (caps C).opens := by
    simpa only [Proof.Rows.Small, Gains.under, id, mul_zero, add_zero, caps] using small
  have main := (enter C A).trans (Proof.Rows.signs_figure (caps C) h1 h2 (hb.trans (by norm_num)) ha _ _ _ kv ks small' (exit C A))
  have x0 := Hop.chance_nonneg (sim C real verdict) A
  generalize (sim C real verdict).chance A = X at *
  have θ : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have t : (1 / 2 ^ 5000 : ℝ) + 1 / 2 ^ 4900 ≤ 1 / 2 ^ 4000 := by norm_num
  have z0 : 0 ≤ Y + 1 / 2 ^ 4000 := by have : (0 : ℝ) ≤ 1 / 2 ^ 4900 := by positivity
                                       linarith
  have e : (1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4900 ≤ 1.00001 * (Y + 1 / 2 ^ 4000) := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 4900 := by positivity
    have : (1 + 1 / 2 ^ 180) * X ≤ 1.00001 * X := mul_le_mul_of_nonneg_right (by norm_num) x0
    generalize (1 / 2 ^ 5000 : ℝ) = a at *; generalize (1 / 2 ^ 4900 : ℝ) = b at *; generalize (1 / 2 ^ 4000 : ℝ) = c at *
    nlinarith
  have p := (rpow_le_rpow (by positivity) e (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans ((mul_rpow (by norm_num) z0).trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg z0 _)))
  have q : (1.00225 * ((1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + (1 + C.attempts) / 2 ^ 198) ^ (1 - 1 / α) ≤
      (1.0023 * (Y + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) + (1 + C.attempts) / 2 ^ 198) ^ (1 - 1 / α) := by
    refine rpow_le_rpow (by positivity) (add_le_add ?_ le_rfl) θ
    have := rpow_nonneg z0 (511 / 512)
    linarith
  have up : exp ((1 + C.resharings) * α * (98 / 10 ^ 14)) ≤ exp ((1 + C.resharings) * α / 10 ^ 12) := by
    have : (0 : ℝ) ≤ (1 + C.resharings) * α := by positivity
    exact exp_le_exp.2 (by linarith)
  rw [bound, mul_add, add_comm]
  exact main.trans (add_le_add (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
    (mul_le_mul up q (by positivity) (exp_pos _).le))
theorem secure {α : ℝ} (r : Range C α) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : Proof.Rows.Small v (34 * C.attempts + 6) C.attempts)
    (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure C A α v M :=
  ⟨bound_of C r A v M hv hs small ((to_forgery C A v M hv hs).trans (by rw [max_eq_right pos]; exact le_add_of_nonneg_right (by positivity))),
    bound_of C r A v M hv hs small (to_lattices C A), (message_le C A).trans (add_le_add le_rfl (clash_le C A v M hv hs))⟩
theorem room {n M a : ℕ} (ha : a ≤ 2 ^ 60) (q : n + M ≤ 2 ^ 256) : n + (34 * a + 6) ≤ 2 ^ 300 :=
  (add_le_add (le_self_add.trans q) (add_le_add (Nat.mul_le_mul_left 34 ha) le_rfl)).trans (by norm_num)
theorem room' {n M a : ℕ} (ha : a ≤ 2 ^ 60) (q : n + M ≤ 2 * 2 ^ 256) : n + (34 * a + 6) ≤ 2 ^ 300 :=
  (add_le_add (le_self_add.trans q) (add_le_add (Nat.mul_le_mul_left 34 ha) le_rfl)).trans (by norm_num)
theorem classical : Classical := fun C _ A n M r hn hs q => secure C r A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs
  (Proof.Rows.small_counted (room r.1 q) r.1) (by unfold Gains.counted; positivity)
theorem quantum : Quantum := fun C _ A n d h M r hn hs q => secure C r _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs
  (Proof.Rows.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact room r.1 q) r.1) (sq_nonneg _)

theorem atStock : AtStock := fun C _ A n d h M pre S N L r hn hs q l l' => by
  have hv := ((Hop.meets _ _ _ _ _).2 A n d h hn)
  refine bound_of C r _ _ M hv hs (Proof.Rows.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact room r.1 q) r.1) ((to_forgery C _ _ M hv hs).trans ?_)
  rw [max_eq_right (show 0 ≤ (Gains.quantum n d h).search 1 _ _ from sq_nonneg _)]
  exact (add_le_add (toStock_holds C _ pre S N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
theorem positive : Positive := fun C A =>
  ((Hop.chance_nonneg _ _).trans (to_lattices C A)).trans (add_le_add le_rfl (by norm_num))
theorem bound_figure {Q N : ℕ} (hQ : Q ≤ 2 ^ 22) (hN : N ≤ 2 ^ 60) {Y Z w : ℝ} (w1 : w ≤ 1) (z0 : 0 ≤ Y + 1 / 2 ^ 4000) (hZ : Y + 1 / 2 ^ 4000 ≤ Z)
    (h : w ≤ bound Q N 4096 Y) : w ≤ 1.02 * Z ^ (0.9978 : ℝ) + 1 / 2 ^ 137 := by
  have Z0 := z0.trans hZ
  rcases le_or_gt 1 Z with one | one
  · have := one_le_rpow one (show (0 : ℝ) ≤ 0.9978 by norm_num)
    have : (0 : ℝ) ≤ 1 / 2 ^ 137 := by positivity
    linarith
  have hQ' : (Q : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hQ
  have a : exp ((1 + Q) * 4096 / 10 ^ 12) ≤ 1.0175 :=
    (exp_le_exp.2 (show _ ≤ 1718 / 10 ^ 5 by nlinarith)).trans (Proof.Chain.exp_le (by norm_num) (by norm_num) (by norm_num))
  have b : (1.0023 * (Y + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) + (1 + N) / 2 ^ 198) ^ (1 - 1 / 4096 : ℝ) ≤
      1.0023 * Z ^ (0.9978 : ℝ) + 1.04 / 2 ^ 138 := by
    have hN' : (N : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hN
    refine (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [mul_rpow (by norm_num) (rpow_nonneg z0 _), ← rpow_mul z0]
      refine mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num)) ((rpow_le_rpow z0 hZ (by norm_num)).trans
        (rpow_le_rpow_of_exponent_ge' Z0 one.le (by norm_num) (by norm_num))) (rpow_nonneg z0 _) (by norm_num)
    · refine (rpow_le_rpow (by positivity) (show _ ≤ 1.001 * (1 / 2 ^ 138) by linarith) (by norm_num)).trans ?_
      rw [mul_rpow (by norm_num) (by positivity), rpow_sub (x := 1 / 2 ^ 138) (by positivity), rpow_one]
      have u : (1 / 1.03 : ℝ) ≤ (1 / 2 ^ 138) ^ (1 / 4096 : ℝ) := by
        rw [rpow_def_of_pos (by positivity), one_div (2 ^ 138 : ℝ), log_inv, log_pow]
        have := log_two_lt_d9
        refine le_trans ?_ (add_one_le_exp _)
        push_cast; linarith
      exact (mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num))
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) u) (by positivity) (by norm_num)).trans (by norm_num)
  have c := mul_le_mul a (add_le_add b (le_refl (1 / 2 ^ 1000 : ℝ))) (by positivity) (by norm_num)
  have := rpow_nonneg Z0 (0.9978 : ℝ)
  have t : 1.0175 * (1 / 2 ^ 1000 : ℝ) + 1.0175 * (1.04 / 2 ^ 138) ≤ 1 / 2 ^ 137 := by norm_num
  unfold bound at h
  linarith
theorem figure : Figure := fun C A n d h M r hQ hn hs hd q => by
  obtain ⟨a, b, -⟩ := quantum C _ A n d h M r hn hs ((by omega : n + h + M ≤ n + h + 64 * (M + 2)).trans (q.trans (by norm_num)))
  have one : (game C .mu).chance A.shadow ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery C A.shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have l0 := (Hop.chance_nonneg _ _).trans (to_lattices C A.shadow)
  have t : (1 / 2 ^ 5000 : ℝ) ≤ 1 / 2 ^ 4000 := by norm_num
  refine ⟨bound_figure hQ r.1 one (add_nonneg (add_nonneg f0 (sq_nonneg _)) (by positivity)) ?_ a, bound_figure hQ r.1 one (by linarith) le_rfl b⟩
  have e1 : √((((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 166 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) ≤ 2 ^ 180 := by
      have : 64 * (M + 2) + 1 * h ≤ 2 ^ 180 := (by omega : _ ≤ n + h + 64 * (M + 2)).trans q
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have e2 : √(((1 : ℕ) : ℝ) * d * n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 76 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : ((1 : ℕ) : ℝ) * d * n ≤ 2 ^ 360 := by
      have : 1 * d * n ≤ 2 ^ 180 * 2 ^ 180 := Nat.mul_le_mul ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
        ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have := pow_le_pow_left₀ (by positivity) (add_le_add e1 (mul_le_mul_of_nonneg_left e2 zero_le_two)) 2
  have u : ((1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
  change _ + (_ + _) ^ 2 + _ ≤ _
  linarith
end Moulin.IdealSigner
