import Ml87.Glaze.Centred.Game.Proof.Fixed.TailLog
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailPlace` at the constants of ML-DSA-87.
/-! # The row and the place that the program reads, and the chain of the longer series -/
noncomputable section
namespace Glaze.Game.Fixed.Tail
open Real Set Spec

theorem invert_place {p : ℕ} (lo : 2 ^ 96 ≤ p) (hi : p ≤ 2 ^ 191) : ∃ i < 7, ∃ w ∈ Icc (-2 : ℝ) 2,
    chance i w = p / 2 ^ 192 ∧ ∃ τ : ℤ, |τ / 2 ^ 112 - w / 2| ≤ 25 / 2 ^ 88 / 2 ^ i ∧ ∀ rows, invert rows p = chebyshev (rows.getD i []) τ := by
  have p0 : p ≠ 0 := by omega
  have n1 : 96 ≤ Nat.log 2 p := Nat.le_log_of_pow_le one_lt_two lo
  have n2 : Nat.log 2 p ≤ 191 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow one_lt_two _)
  have m1 := Nat.mul_le_mul_right (2 ^ (191 - Nat.log 2 p)) (Nat.pow_log_le_self 2 p0)
  have m2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self one_lt_two p) (Nat.two_pow_pos (191 - Nat.log 2 p))
  rw [← pow_add, show Nat.log 2 p + (191 - Nat.log 2 p) = 191 by omega] at m1
  rw [← pow_add, show (Nat.log 2 p).succ + (191 - Nat.log 2 p) = 192 by omega] at m2
  unfold invert
  have k1 : 191 - Nat.log 2 p ≤ 95 := by omega
  generalize 191 - Nat.log 2 p = k at *
  have i1 : Nat.log 2 k < 7 := by
    rcases k.eq_zero_or_pos with rfl | k0
    exacts [by simp, Nat.log_lt_of_lt_pow k0.ne' (by omega)]
  have i2 : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ (Nat.log 2 k).succ : ℕ) := Nat.cast_le.2 (Nat.lt_pow_succ_log_self one_lt_two k)
  have i3 : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (max 1 k : ℕ) := Nat.cast_le.2 (by
    rcases k.eq_zero_or_pos with rfl | k0
    exacts [by simp, (Nat.pow_log_le_self 2 k0.ne').trans (le_max_right _ _)])
  have f1 : ((2 ^ 113 : ℕ) : ℝ) ≤ (p * 2 ^ k / 2 ^ 78 : ℕ) := Nat.cast_le.2 (by omega)
  have f2 : ((p * 2 ^ k / 2 ^ 78 * 2 ^ 78 : ℕ) : ℝ) ≤ (p * 2 ^ k : ℕ) := Nat.cast_le.2 (by omega)
  have f3 : ((p * 2 ^ k : ℕ) : ℝ) ≤ ((p * 2 ^ k / 2 ^ 78 + 1) * 2 ^ 78 : ℕ) := Nat.cast_le.2 (by omega)
  have m1 := (Nat.cast_le (α := ℝ)).2 m1
  have m2 := (Nat.cast_le (α := ℝ)).2 m2.le
  have hi := (Nat.cast_le (α := ℝ)).2 hi
  have p0 : (0 : ℝ) < p := by positivity
  refine ⟨_, i1, 4 * -logb 2 (p / 2 ^ 192) / 2 ^ Nat.log 2 k - 6, ?_, ?_, _, ?_, fun _ => rfl⟩ <;> clear i1 n1 n2 lo <;>
    generalize Nat.log 2 k = i at * <;> generalize p * 2 ^ k / 2 ^ 78 = f at * <;> push_cast at *
  on_goal 2 =>
    have := log_pos one_lt_two
    refine (congrArg exp ?_).trans (exp_log (by positivity))
    rw [logb]; field_simp; ring
  all_goals
    have e : -logb 2 (p / 2 ^ 192) = k - logb 2 (p * 2 ^ k / 2 ^ 192) := by
      rw [mul_div_right_comm, logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one one_lt_two]; ring
    have two : (0 : ℝ) < 2 ^ i := by positivity
  · have half (y : ℝ) (y0 : 0 < y) : (y ≤ 1 / 2 → logb 2 y ≤ -1) ∧ (1 / 2 ≤ y → -1 ≤ logb 2 y) := by
      rw [logb_le_iff_le_rpow one_lt_two y0, le_logb_iff_rpow_le one_lt_two y0, rpow_neg_one, one_div]; exact ⟨id, id⟩
    have a := (half (p / 2 ^ 192) (by positivity)).1 (by linarith)
    have b := (half (p * 2 ^ k / 2 ^ 192) (by positivity)).2 (by linarith)
    have c := logb_nonpos one_lt_two (x := p * 2 ^ k / 2 ^ 192) (by positivity) (by linarith)
    have d := i3.trans (max_le (c := -logb 2 (p / 2 ^ 192)) (by linarith) (by linarith))
    rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ two, div_le_iff₀ two]
    rw [pow_succ] at i2
    constructor <;> linarith
  · have a := log_near (f - 3 * 2 ^ 112) (by push_cast; rw [abs_le]; constructor <;> linarith)
    have f0 : (0 : ℝ) < f := by linarith
    have b : |logb 2 (p * 2 ^ k / 2 ^ 192) - logb 2 (f / 2 ^ 114)| ≤ 1 / 2 ^ 112 := by
      have r1 : 1 ≤ p * 2 ^ k / 2 ^ 192 / (f / 2 ^ 114 : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
      have r2 : p * 2 ^ k / 2 ^ 192 / (f / 2 ^ 114 : ℝ) ≤ 1 + 1 / 2 ^ 113 := by rw [div_le_iff₀ (by positivity)]; linarith
      rw [← logb_div (by positivity) (by positivity), abs_of_nonneg (logb_nonneg one_lt_two r1), logb, div_le_iff₀ (log_pos one_lt_two)]
      linarith [log_le_sub_one_of_pos (one_pos.trans_le r1), log_two_gt_d9]
    rw [show (3 + ((f - 3 * 2 ^ 112 : ℤ) : ℝ) / 2 ^ 112) / 4 = f / 2 ^ 114 by push_cast; ring] at a
    push_cast at a
    generalize chebyshev logTable _ = V at a ⊢
    have c := abs_le.1 (floor_near (2 * (k * 5192296858534827628530496329220096 + V)) i)
    push_cast at c
    generalize ((2 * (k * 5192296858534827628530496329220096 + V) / 2 ^ i : ℤ) : ℝ) = τ at c ⊢
    have i4 : 1 / 95 ≤ ((2 : ℝ) ^ i)⁻¹ := by
      rw [one_div]; exact inv_anti₀ two (i3.trans (max_le (by norm_num) (by exact_mod_cast k1)))
    have d : |V / 2 ^ 112 + logb 2 (p * 2 ^ k / 2 ^ 192)| * (2 ^ i)⁻¹ ≤ 12 / 2 ^ 88 * (2 ^ i)⁻¹ :=
      mul_le_mul_of_nonneg_right (by rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]) (by positivity)
    rw [← abs_of_pos (inv_pos.2 two), ← abs_mul, abs_of_pos (inv_pos.2 two), abs_le] at d
    rw [e, abs_le, div_eq_mul_inv _ (2 ^ i : ℝ), div_eq_mul_inv _ (2 ^ i : ℝ)]
    rw [div_eq_mul_inv] at c
    constructor <;> linarith [c.1, c.2, d.1, d.2]

set_option exponentiation.threshold 600 in
theorem ev_residual (i : ℕ) (a : List ℤ) (w : ℝ) : ev (residual i a) w =
    2 ^ 517 * (real (der (der a)) w - real a w * real (der a) w ^ 2 + 2 ^ i / 4 * (lnTwo / 2 ^ 140) * real (der a) w) := by
  simp only [residual, ev_plus, ev_times, ev_mul, real, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  ring

variable {σ lo hi : ℤ} {rows fix : List (List ℤ)} (h : Shaped σ rows fix lo hi) {i : ℕ} {w : ℝ}
include h

theorem row_near (hσ : |(σ : ℝ)| = 1) (hi' : i < 7) (hw : w ∈ Icc (-2 : ℝ) 2) {τ : ℤ} (hτ : |τ / 2 ^ 112 - w / 2| ≤ 25 / 2 ^ 88 / 2 ^ i) :
    |σ * (chebyshev (rows.getD i []) τ / 2 ^ 112) - real (inPowers (long σ rows fix i)) w| ≤ 2⁻¹ ^ 82 := by
  obtain ⟨-, -, d1, d2, d3⟩ := h i (by omega)
  obtain ⟨-, -, r1, r2, r3⟩ := d3 hi'
  have two : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have near := abs_le.1 (hτ.trans (div_le_self (by positivity) two))
  have x1 : |(τ : ℝ) / 2 ^ 112| ≤ 1 + 2⁻¹ ^ 20 := abs_le.2 ⟨by linarith [near.1, hw.1], by linarith [near.2, hw.2]⟩
  have a := chebyshev_near_of (rows.getD i []) τ fun k hk => cheb_le_two x1 (by omega)
  have b := series_le_two r2 x1
  have c := near_of_slope (a := -2 - 2⁻¹ ^ 19) (b := 2 + 2⁻¹ ^ 19) (C := 2 ^ i / 2) (x := w) (y := 2 * (τ / 2 ^ 112)) (fun t ht =>
    ⟨real_der (inPowers (long σ rows fix i)) t, by
      have e := series_le_two d2 (x := t / 2) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have d := (Int.cast_le (R := ℝ)).2 d1
      rw [series_inBasis] at e
      rw [real, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 125 by positivity), div_le_iff₀ (by positivity)]
      push_cast at d; linarith⟩) ⟨by linarith [hw.1], by linarith [hw.2]⟩
    ⟨by linarith [(abs_le.1 x1).1], by linarith [(abs_le.1 x1).2]⟩
  have c' : (2 : ℝ) ^ i / 2 * |2 * (τ / 2 ^ 112) - w| ≤ 25 / 2 ^ 88 := by
    rw [le_div_iff₀ (by positivity)] at hτ
    rw [show 2 * ((τ : ℝ) / 2 ^ 112) - w = 2 * (τ / 2 ^ 112 - w / 2) by ring, abs_mul, abs_two]; linarith
  have r1 : ((rows.getD i []).length : ℝ) ≤ 32 := by exact_mod_cast r1
  have r3 := (Int.cast_le (R := ℝ)).2 r3
  rw [← one_mul |_|, ← hσ, ← abs_mul] at a
  rw [real, ev_inPowers, mul_div_cancel_left₀ _ two_ne_zero, long, series_plus, series_times, ← long] at c
  push_cast at c r3
  have c := c.trans c'
  rw [abs_le] at a b c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem chain_of {G φ ψ : ℝ → ℝ} (anti : Antitone G)
    (tail : ∀ x ∈ Icc (lo - 1 : ℝ) (hi + 1), HasDerivAt G (-exp (φ x)) x ∧ HasDerivAt φ (ψ x) x ∧ |ψ x| ≤ 128)
    (res : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, let a := inPowers (long σ rows fix i); real a w ∈ Icc (lo : ℝ) hi → 1 / 16 ≤ real (der a) w →
      |ψ (real a w) * real (der a) w + real (der (der a)) w / real (der a) w + 2 ^ i / 4 * (lnTwo / 2 ^ 140)| ≤ 2⁻¹ ^ 96)
    (last : let x := real (inPowers (long σ rows fix 7)) 2; 0 ≤ G x ∧ G x ≤ 2⁻¹ ^ 190) :
    let a (i : ℕ) := inPowers (long σ rows fix i)
    Chain G φ ψ lo hi (fun i => real (a i)) (fun i => real (der (a i))) fun i => real (der (der (a i))) := by
  refine ⟨anti, tail, fun i w => ⟨real_der _ w, real_der _ w⟩, fun i hi' w hw => ?_, fun i hi' => ?_, last⟩
  · obtain ⟨a, b, -⟩ := h i hi'
    obtain ⟨a1, a2⟩ := a.mem (half hw)
    obtain ⟨b1, b2⟩ := b.mem (half hw)
    rw [series_inBasis] at b1 b2
    push_cast at a1 a2 b1 b2
    have m : real (inPowers (long σ rows fix i)) w ∈ Icc (lo : ℝ) hi := by
      rw [real, ev_inPowers]; constructor <;> linarith
    have s : 1 / 16 ≤ real (der (inPowers (long σ rows fix i))) w := by rw [real]; linarith
    refine ⟨m, by linarith, by rw [real]; linarith, ?_⟩
    have r := abs_le.1 (res i hi' w hw m s)
    have two : (2 : ℝ) ^ i ≤ 2 ^ 7 := pow_le_pow_right₀ one_le_two (by omega)
    have l1 := mul_le_mul_of_nonneg_left Score.log_two_mem.1 (show (0 : ℝ) ≤ 2 ^ i by positivity)
    have l2 := mul_le_mul_of_nonneg_left Score.log_two_mem.2 (show (0 : ℝ) ≤ 2 ^ i by positivity)
    rw [lnTwo] at r
    push_cast at r
    rw [abs_le]
    constructor <;> linarith [r.1, r.2]
  · obtain ⟨-, -, -, -, d⟩ := h i (by omega)
    obtain ⟨a, b, -⟩ := d hi'
    simp only [(real_int _).1, (real_int _).2]
    rw [a, b]; push_cast
    exact ⟨rfl, mul_div_assoc _ _ _⟩

end Glaze.Game.Fixed.Tail
