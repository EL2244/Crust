import RimeCapped.Levers.Proof.Share.Signs
import RimeCapped.Levers.Proof.Share.Spectrum
import RimeCapped.Proof.Rows.Num
import Common.Tools.ChallengeLaw
/-! # The share of fit challenges -/
noncomputable section
namespace RimeCapped.Levers.Share
open Classical Finset Function Real Common RimeCapped.Num
open Common.Challenge (mem_ball card_ball ball_eq)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball Ball expUp

/-- Adding c° carries each challenge that vanishes on its places into the challenges of weight 49 that agree with it. -/
theorem rests_le {c₀ : Challenge} (h : ∀ i, c₀ i ∈ ({-1, 0, 1} : Finset ℤ)) {w : ℕ} (hw : w + #{i | c₀ i ≠ 0} = 49) :
    #{d ∈ rests {i | c₀ i ≠ 0} w | Filters d} ≤ #{c ∈ Ball | (∀ i, c₀ i ≠ 0 → c i = c₀ i) ∧ Filters (c - c₀)} := by
  refine card_le_card_of_injOn (· + c₀) (fun d hd => ?_) fun _ _ _ _ => add_right_cancel
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hd)
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
  obtain ⟨h5, h6⟩ := mem_ball.1 h3
  have z (i) (hi : c₀ i ≠ 0) : d i = 0 := h4 i (mem_filter.2 ⟨mem_univ _, hi⟩)
  refine mem_coe.2 (mem_filter.2 ⟨ball_eq ▸ mem_ball.2 ⟨fun i => ?_, ?_⟩, fun i hi => by simp [z i hi], by simpa using h2⟩)
  · by_cases e : c₀ i = 0
    · simpa [e] using h5 i
    · simpa [z i e] using h i
  · have apart : Disjoint ({k | d k ≠ 0} : Finset (Fin 256)) ({i | c₀ i ≠ 0} : Finset (Fin 256)) := disjoint_left.2 fun i a b =>
      (mem_filter.1 a).2 (z i (mem_filter.1 b).2)
    rw [← hw, ← h6, Challenge.weight, Challenge.weight, ← card_union_of_disjoint apart]
    refine congrArg card (Finset.ext fun i => ?_)
    by_cases e : c₀ i = 0
    · simp [e]
    · simp [e, z i e]
/-- The challenges that pass both filters, from below. -/
theorem passing (F : Finset (Fin 256)) {w : ℕ} (hw : w ≤ 256) {x : ℝ} (h0 : 0 ≤ x) (hx : w * x < 1) :
    Nat.choose (256 - #F) w * 2 ^ w * (1 - ((w : ℝ) ^ 2 - w) / (2 * 2049)) - 128 * (Nat.choose 256 w * 2 ^ w * (exp (-(x * 489)) / (1 - w * x))) ≤
      #{d ∈ rests F w | Filters d} := by
  have a := few_long (F := F) (w := w)
  have b := few_peaks (P := 489) hw h0 hx
  have c : #(rests F w) ≤ #{d ∈ rests F w | Filters d} + #{d ∈ rests F w | 2048 < squares d} + #{d ∈ Challenge.ball w | ¬ Peak 489 d} := by
    refine (card_le_card fun d hd => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    by_cases p : Peak 489 d
    · by_cases s : 2048 < squares d
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hd, s⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hd, not_lt.1 s, p⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hd).1, p⟩)
  have c' := (Nat.cast_le (α := ℝ)).2 c
  rw [card_ball, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at b
  rw [card_rests] at a c'
  push_cast at c'
  linarith

theorem numbers : (0.013 : ℚ) * (Nat.choose 256 49 * 2 ^ 49) ≤ Nat.choose 255 48 * 2 ^ 48 * (1 - (48 ^ 2 - 48) / (2 * 2049)) -
      128 * (Nat.choose 256 48 * 2 ^ 48 * (expUp (-(0.0188 * 489)) / (1 - 48 * 0.0188))) ∧
    (0.0012 : ℚ) * (Nat.choose 256 49 * 2 ^ 49) ≤ Nat.choose 254 47 * 2 ^ 47 * (1 - (47 ^ 2 - 47) / (2 * 2049)) -
      128 * (Nat.choose 256 47 * 2 ^ 47 * (expUp (-(0.0192 * 489)) / (1 - 47 * 0.0192))) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem share_of {c₀ : Challenge} (h : ∀ i, c₀ i ∈ ({-1, 0, 1} : Finset ℤ)) {f w : ℕ} (hf : #{i | c₀ i ≠ 0} = f) (hw : w + f = 49) {x p : ℚ} (h0 : 0 ≤ x)
    (hx : w * x < 1) (n : p * (Nat.choose 256 49 * 2 ^ 49) ≤ Nat.choose (256 - f) w * 2 ^ w * (1 - ((w : ℚ) ^ 2 - w) / (2 * 2049)) -
      128 * (Nat.choose 256 w * 2 ^ w * (expUp (-(x * 489)) / (1 - w * x)))) :
    (p : ℝ) ≤ #{c ∈ Ball | (∀ i, c₀ i ≠ 0 → c i = c₀ i) ∧ Filters (c - c₀)} / (#Ball : ℝ) := by
  have hx' : (w * x : ℝ) < 1 := by exact_mod_cast hx
  have a := passing {i | c₀ i ≠ 0} (w := w) (by omega) (x := x) (by exact_mod_cast h0) hx'
  have b := (Nat.cast_le (α := ℝ)).2 (rests_le h (w := w) (hf ▸ hw))
  have e := exp_le_expUp (x := -(x * 489)) (by have : 0 ≤ x * 489 := by positivity
                                               linarith [show (0 : ℚ) < 2 ^ 64 by norm_num])
  have n' := (Rat.cast_le (K := ℝ)).2 n
  rw [hf] at a
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg] at e n'
  rw [le_div_iff₀ (Nat.cast_pos.2 Ball_nonempty.card_pos), card_Ball, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine n'.trans (le_trans (sub_le_sub_left ?_ _) (a.trans b))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e (sub_pos.2 hx').le) (by positivity)) (by norm_num)
theorem fitShare : FitShare := by
  intro x hx c₀ h hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact le_trans (by norm_num) (share_of h hf (w := 48) (x := 0.0188) (p := 0.013) rfl (by norm_num) (by norm_num) numbers.1)
  · exact le_trans (by norm_num) (share_of h hf (w := 47) (x := 0.0192) (p := 0.0012) rfl (by norm_num) (by norm_num) numbers.2)
end RimeCapped.Levers.Share
