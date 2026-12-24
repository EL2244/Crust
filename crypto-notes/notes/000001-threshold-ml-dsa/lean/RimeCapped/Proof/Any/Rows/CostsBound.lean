import RimeCapped.Proof.Any.Rows.CostsProgram
import RimeCapped.Proof.Rows.CostsBound
/-! # The parts of the program are sound -/
namespace RimeCapped.Any.Rows
open Real RimeCapped.Num
open RimeCapped.Rows (Setting Tails enUp placeDown plusUp bendUp clip_le flag_le release_le cast_half real_le_up)

attribute [local irreducible] up expUp plusUp bendUp placeDown

/-- The pair x bounds both exponentials at the length ν, and the clipped mass is at most 1/2. -/
def Covers (κ : Choice) (M ν : ℝ) (x : ℚ × ℚ) : Prop :=
  exp (κ.R * κ.flagCost M ν) ≤ x.1 ∧ exp (κ.R * max (κ.releaseCost M ν - κ.Γ0) 0) ≤ x.2 ∧ κ.clip M ν ≤ 1 / 2

section
variable {s : Setting} {κ : Choice} (tails : Tails) (f : s.Fits κ)
include tails f
theorem pair_sound {v : ℚ} {k : ℚ → ℚ → Bool} (h : pair s v k = true) : ∃ F H, Covers κ (exp s.l) √v (F, H) ∧ k F H = true := by
  simp only [pair, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hv', hx, hc, hb, hp, hf, hh⟩, hk⟩ := h
  exact ⟨_, _, ⟨exp_le_of_le (flag_le tails f hv hx rfl hp) hf, exp_le_of_le (release_le tails f hv hx hv' hc hb) hh,
    (clip_le tails f hv hx).2.trans (cast_half hc)⟩, hk⟩
theorem collect_sound {v : ℕ → ℚ} {k : (ℕ → ℚ × ℚ) → Bool} : ∀ (n : ℕ) (g : ℕ → ℚ × ℚ), collect s v k n g = true →
    ∃ g', k g' = true ∧ (∀ z < n, Covers κ (exp s.l) √(v z) (g' z)) ∧ ∀ z, n ≤ z → g' z = g z
  | 0, g, h => ⟨g, h, by simp, fun _ _ => rfl⟩
  | n + 1, g, h => by
    simp only [collect, fix_eq] at h
    obtain ⟨F, H, c, h⟩ := pair_sound tails f h
    obtain ⟨g', hk, h1, h2⟩ := collect_sound n _ h
    refine ⟨g', hk, fun z hz => (Nat.lt_succ_iff_lt_or_eq.1 hz).elim (h1 z) fun e => ?_, fun z hz => ?_⟩
    · rw [e, h2 n le_rfl, if_pos rfl]; exact c
    · rw [h2 z (by omega), if_neg (by omega)]
end

theorem total_sound {f : ℕ → ℚ} {k : ℚ → Bool} : ∀ (n : ℕ) (acc : ℚ), total f k n acc = true →
    ∃ S, k S = true ∧ acc + ∑ z ∈ Finset.range n, f z ≤ S
  | 0, acc, h => ⟨acc, h, by simp⟩
  | n + 1, acc, h => by
    simp only [total, fix_eq] at h
    obtain ⟨S, hS, le⟩ := total_sound n _ h
    exact ⟨S, hS, by rw [Finset.sum_range_succ]; linarith [le_up (acc + f n)]⟩

/-- The bound on ψ_h, from bounds on the two exponentials at h = 1. -/
theorem le_psiUp {a b M R : ℝ} {lo : ℚ} {x : ℚ × ℚ} (h : ℕ) (b0 : 0 ≤ R * b) (lo0 : 0 < lo) (hM : lo ≤ M) (ha : exp (R * a) ≤ x.1)
    (hb : exp (R * b) ≤ x.2) : (1 - 1 / M ^ h) * exp (h * R * a) + 1 / M ^ h * exp (h * R * a + h * R * b) - 1 ≤ psiUp lo h x := by
  have l0 : (0 : ℝ) < lo := by exact_mod_cast lo0
  have F : exp (h * R * a) ≤ up (x.1 ^ h) := real_le_up (by
    rw [mul_assoc, exp_nat_mul, Rat.cast_pow]; exact pow_le_pow_left₀ (exp_pos _).le ha h)
  have H : exp (h * R * b) ≤ up (x.2 ^ h) := real_le_up (by
    rw [mul_assoc, exp_nat_mul, Rat.cast_pow]; exact pow_le_pow_left₀ (exp_pos _).le hb h)
  have H1 : 1 ≤ exp (h * R * b) := one_le_exp (by rw [mul_assoc]; positivity)
  simp only [psiUp, fix_eq]
  refine real_le_up ?_
  rw [exp_add]
  push_cast
  have p := exp_pos (h * R * a)
  generalize exp (h * R * a) = u at F p ⊢
  generalize exp (h * R * b) = y at H H1 ⊢
  have k := div_le_div₀ (mul_nonneg (p.le.trans F) (by linarith)) (mul_le_mul F (sub_le_sub_right H 1) (by linarith) (p.le.trans F))
    (pow_pos l0 h) (pow_le_pow_left₀ l0.le hM h)
  calc _ = u - 1 + u * (y - 1) / M ^ h := by ring
    _ ≤ _ := by linarith

theorem level_le_squareUp (r : Ints) (t : Tests r) (z : ℕ) : (r.row t).level z ≤ √(squareUp r z) := by
  show (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) ≤ _
  unfold squareUp
  split_ifs
  · have a := sqrt_le_sqrtUp ((r.lv + z * r.dl) / 2 ^ 24)
    have b := sqrt_le_sqrtUp r.rounding
    push_cast at a ⊢
    rw [sqrt_sq (add_nonneg ((sqrt_nonneg _).trans a) ((sqrt_nonneg _).trans b))]
    exact add_le_add a b
  · push_cast; exact le_rfl
theorem level_eq_squareUp (r : Ints) (t : Tests r) {z : ℕ} (h : r.counts.length ≤ z) : (r.row t).level z = √(squareUp r z) := by
  show (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) = _
  rw [squareUp, if_neg h.not_gt, if_neg h.not_gt]; push_cast; rfl
theorem level_nonneg (r : Ints) (t : Tests r) (z : ℕ) : 0 ≤ (r.row t).level z := by
  show 0 ≤ (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ)
  split_ifs <;> positivity
end RimeCapped.Any.Rows
