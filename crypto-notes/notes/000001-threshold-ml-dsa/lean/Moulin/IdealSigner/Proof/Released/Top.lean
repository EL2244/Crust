import Moulin.IdealSigner.Proof.Released.Hidden
/-! # The bound for late approval -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Real
set_option exponentiation.threshold 6000

theorem late_bound (W : Wraps) {C : Caps} {α : ℝ} (r : Range C α) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : ∀ k ≤ 34 * C.attempts + 6 + 34 * (M + 2), Proof.Rows.Small v k C.attempts) {Y : ℝ}
    (hY : (spare C real unwritten).chance A ≤ Y + 1 / 2 ^ 5000) : (game C .mu).chance A ≤ bound C.resharings C.attempts α (late Y) := by
  obtain ⟨wrap, hw⟩ := W
  obtain ⟨a, b, c⟩ := hw C A
  obtain ⟨kv, ks⟩ := c v M hv hs
  refine a.trans (bound_of C r _ _ _ kv ks ?_ (b.trans ((spares C A v M r.1 hv hs (small _ (by omega))).trans ?_)))
  · simpa only [Proof.Rows.Small, Gains.under, id] using small (34 * C.attempts + 6 + 1 * (8 * (M + 2))) (by omega)
  · have t : 2.545 * (1 / 2 ^ 5000) ≤ (1 / 2 ^ 200 : ℝ) := by norm_num
    have : (0 : ℝ) ≤ 1 / 2 ^ 5000 := by positivity
    unfold late
    generalize (1 / 2 ^ 5000 : ℝ) = u at *; generalize (1 / 2 ^ 200 : ℝ) = u' at *
    linarith
theorem few_calls {n M a k : ℕ} (ha : a ≤ 2 ^ 60) (q : n + M ≤ 2 ^ 256) (hk : k ≤ 34 * a + 6 + 34 * (M + 2)) : n + k ≤ 2 ^ 300 :=
  (add_le_add (le_self_add.trans q) (hk.trans (add_le_add (add_le_add (Nat.mul_le_mul_left 34 ha) le_rfl)
    (Nat.mul_le_mul_left 34 (add_le_add (le_add_self.trans q) le_rfl))))).trans (by norm_num)
variable (W : Wraps) (E : Ends) (D : Digests)
include W E D
theorem secure {C : Caps} {α : ℝ} (r : Range C α) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : ∀ k ≤ 34 * C.attempts + 6 + 34 * (M + 2), Proof.Rows.Small v k C.attempts)
    (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure C A α v M :=
  ⟨late_bound W r A v M hv hs small (((E C A).1 v M hv hs).trans (by rw [max_eq_right pos]; exact le_add_of_nonneg_right (by positivity))),
    late_bound W r A v M hv hs small (E C A).2, D C A v M hv hs⟩
theorem classical_of : Classical := fun _ _ A n M r hn hs q => secure W E D r A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs
  (fun _ hk => Proof.Rows.small_counted (few_calls r.1 q hk) r.1) (by unfold Gains.counted; positivity)
theorem quantum_of : Quantum := fun _ _ A n d h M r hn hs q => secure W E D r _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs
  (fun _ hk => Proof.Rows.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact few_calls r.1 q hk) r.1) (sq_nonneg _)
omit D in
theorem atStock_of (S : ∀ C A pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → toForgery C A ≤ toStock C A pre S N L) : AtStock :=
  fun C _ A n d h M pre s N L r hn hs q l l' => by
  have hv := (Hop.meets _ _ _ _ _).2 A n d h hn
  refine late_bound W r _ _ M hv hs (fun _ hk => Proof.Rows.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact few_calls r.1 q hk) r.1)
    (((E C _).1 _ M hv hs).trans ?_)
  rw [max_eq_right (show 0 ≤ (Gains.quantum n d h).search 1 _ _ from sq_nonneg _)]
  exact (add_le_add (S C _ pre s N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
omit W D in
theorem positive_of : Positive := fun C A => by
  have := (Hop.chance_nonneg _ _).trans (E C A).2
  have t : 2.545 * (1 / 2 ^ 5000) ≤ (1 / 2 ^ 198 : ℝ) := by norm_num
  unfold late
  generalize (1 / 2 ^ 5000 : ℝ) = u at *; generalize (1 / 2 ^ 198 : ℝ) = u' at *
  linarith
omit W E D in
theorem late_figure {Q N : ℕ} (hQ : Q ≤ 2 ^ 22) (hN : N ≤ 2 ^ 60) {Y Z w : ℝ} (w1 : w ≤ 1) (z0 : 0 ≤ late Y)
    (hZ : late Y + 1 / 2 ^ 4000 ≤ 2.545 * Z) (h : w ≤ bound Q N 4096 (late Y)) : w ≤ 2.6 * Z ^ (0.9978 : ℝ) + 1 / 2 ^ 137 := by
  have y0 : 0 ≤ late Y + 1 / 2 ^ 4000 := add_nonneg z0 (by positivity)
  have Z0 : 0 ≤ Z := by linarith
  refine (bound_figure hQ hN w1 y0 hZ h).trans (add_le_add ?_ le_rfl)
  rw [mul_rpow (by norm_num) Z0]
  have := mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (show (1 : ℝ) ≤ 2.545 by norm_num) (show (0.9978 : ℝ) ≤ 1 by norm_num))
    (rpow_nonneg Z0 0.9978)
  have := rpow_nonneg Z0 (0.9978 : ℝ)
  linarith
theorem figure_of : Figure := fun C A n d h M r hQ hn hs hd q => by
  obtain ⟨a, b, -⟩ := quantum_of W E D C _ A n d h M r hn hs ((by omega : n + h + M ≤ n + h + 64 * (M + 2)).trans (q.trans (by norm_num)))
  have one := Hop.chance_le_one (game C .mu) A.shadow
  have f0 : 0 ≤ toForgery C A.shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s0 : 0 ≤ (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512) := sq_nonneg _
  refine ⟨late_figure hQ r.1 one (by unfold late; positivity) ?_ a, late_figure hQ r.1 one (positive_of E C _) ?_ b⟩
  swap
  · have t : 1 / 2 ^ 198 + 1 / 2 ^ 4000 ≤ (2.545 * (1 / 2 ^ 199) : ℝ) := by norm_num
    unfold late; linarith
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
  have u : (2.545 * (1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 + 1 / 2 ^ 198 + 1 / 2 ^ 4000 : ℝ) ≤ 2.545 * (1 / 2 ^ 148) := by norm_num
  change 2.545 * (_ + (_ + _) ^ 2) + _ + _ ≤ _
  linarith
end Moulin.IdealSigner.Released
