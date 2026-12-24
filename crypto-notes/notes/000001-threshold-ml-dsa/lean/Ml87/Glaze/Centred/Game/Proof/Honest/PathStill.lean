import Ml87.Glaze.Centred.Game.Proof.Honest.Provable
import Ml87.Glaze.Centred.Game.Proof.Premises.Extra
import Ml87.Glaze.Centred.Game.Witness.Defs
-- A copy of `Glaze.Centred.Game.Proof.Honest.PathStill` at the constants of ML-DSA-87.
/-! # A proof can hold under the rotation that turns nothing -/
noncomputable section
namespace Glaze.Game.Path
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Prem Witness
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {c : Chal}

/-- A ball around a unit vector has a positive chance on the sphere. -/
theorem sphereLaw_ball {n : ℕ} {u : Vec n} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) : sphereLaw n (Metric.ball u ε) ≠ 0 := by
  rw [sphereLaw, Measure.smul_apply, Measure.map_apply measurable_subtype_coe measurableSet_ball, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) ((Metric.isOpen_ball.preimage continuous_subtype_val).measure_ne_zero _
    ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, (Metric.mem_ball_self hε : u ∈ _)⟩)
theorem narrow_shell : ∃ s < 3, endAt (s + 1) - endAt s ≤ 6 := by
  by_contra none
  push Not at none
  have := none 0 (by norm_num); have := none 1 (by norm_num); have := none 2 (by norm_num)
  have := Extra.endAt_mono (s := 3) (t := 63) (by norm_num) le_rfl
  norm_num at *
  linarith [ends_mem.1, ends_mem.2]
theorem four_zeros (f : Fit c) : ∃ Z : Finset (Fin 256), #Z = 4 ∧ ∀ k ∈ Z, c k = 0 := by
  have a : (#{k | ¬ c k = 0} : ℤ) ≤ 60 := by
    rw [← f.1, card_filter]
    push_cast
    exact sum_le_sum fun k _ => by
      split_ifs with e
      exacts [sq_nonneg _, Int.add_one_le_of_lt (sq_pos_of_ne_zero e)]
  have b := card_filter_add_card_filter_not (s := univ) fun k => c k = 0
  rw [card_univ, Fintype.card_fin] at b
  obtain ⟨Z, sub, e⟩ := exists_subset_card_eq (s := {k | c k = 0}) (n := 4) (by omega)
  exact ⟨Z, e, fun k hk => (mem_filter.1 (sub hk)).2⟩
theorem flat_mul {k : Fin 256} (h : c k = 0) : polyMul (selfAdjoint flat) c k = 0 := sum_eq_zero fun e _ => by
  have z : ∀ t : Fin 256, t ≠ 0 → selfAdjoint flat t = 0 := by decide +kernel
  by_cases s : e = k
  · rw [s, h, mul_zero]
  · rw [z _ (sub_ne_zero.2 (Ne.symm s)), neg_zero, ite_self, zero_mul]
theorem mild_half (h : ρ ∈ rows) : Mild ρ (-ρ.half) := by
  have u := Grid.unit_mem
  have B := (rowFacts h).B
  have a := abs_le.1 (abs_sub_round (ρ.B ^ 2 / 2 / unit))
  have b : ρ.B ^ 2 / 2 / unit * unit = ρ.B ^ 2 / 2 := div_mul_cancel₀ _ u.1.ne'
  have p : 0 ≤ ρ.B ^ 2 / 2 / unit := by have := u.1; positivity
  have d : |((-ρ.half : ℤ) : ℝ)| ≤ ρ.B ^ 2 / 2 / unit + 1 / 2 := by
    rw [Int.cast_neg, abs_neg, Row.half, units]
    exact abs_le.2 ⟨by linarith [a.2], by linarith [a.1]⟩
  refine (mul_le_mul_of_nonneg_right d u.1.le).trans ?_
  rw [add_mul, b]
  nlinarith [B.1, u.2]

/-- With no rotation and a constant `κ`, a direction on four places where the challenge is zero has the score `-B²/2`. -/
theorem possible_still (h : ρ ∈ rows) (f : Fit c) (room : ∑ t, polyMul (selfAdjoint flat) c t ^ 2 ≤ ρ.b ^ 2) :
    Possible ρ still flat c := by
  obtain ⟨w, hw⟩ := still.twist.support_nonempty
  obtain ⟨s, s3, narrow⟩ := narrow_shell
  obtain ⟨Z, four, zero⟩ := four_zeros f
  set Y := Z.map Fin.castSuccEmb with hY
  have four' : #Y = 4 := (card_map _).trans four
  let a : Fin 257 → ℤ := fun t => if t ∈ Y then 2048 else 0
  let u : Vec 257 := WithLp.toLp 2 fun t => if t ∈ Y then 2⁻¹ else 0
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [u, apply_ite (‖·‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_mem, univ_inter,
      sum_const, four']
    norm_num
  let j : ZMod 32 × ZMod 32 := (s - w.shift, 0)
  have sh : shell (j.1 + w.shift) (j.2 + w.shift') = s := by
    have : ((s : ZMod 32)).val = s := ZMod.val_cast_of_lt (by omega)
    rw [shell, sub_add_cancel, this, if_pos (by omega)]
  have s63 : s < 63 := by omega
  have := within_prob s63
  refine ⟨w, hw, j, fun z => ?_⟩
  have z := measure_mono_null (s := Metric.ball u (2⁻¹ ^ 13) ×ˢ Set.Ico (endAt s) (endAt (s + 1))) (fun z hz => ?_) z
  · rw [source, sh, Measure.prod_prod, within, cond_apply_self
      (by rw [chi_shell s63]; exact (ENNReal.ofReal_pos.2 (levelAt_pos s63)).ne') (measure_ne_top _ _), mul_one] at z
    exact sphereLaw_ball hu (by positivity) z
  have e : entryOf flat j z = ⟨flat, a, j.1, j.2⟩ := congrArg (Entry.mk flat · j.1 j.2) (funext fun t => by
    have d := abs_lt.1 ((PiLp.norm_apply_le (z.1 - u) t).trans_lt (mem_ball_iff_norm.1 hz.1))
    rw [PiLp.sub_apply] at d
    rw [round_eq_iff]
    simp only [a, u] at d ⊢
    split_ifs at d ⊢ <;> constructor <;> push_cast <;> linarith [d.1, d.2])
  have top : Entry.top ρ ⟨flat, a, j.1, j.2⟩ w c = 0 := by
    rw [Entry.top, sum_eq_zero fun i _ => ?_]
    · rfl
    by_cases m : i ∈ Y
    · obtain ⟨k, hk, rfl⟩ := mem_map.1 m
      exact mul_eq_zero_of_left ((Fin.snoc_castSucc ..).trans (flat_mul (zero k hk))) _
    · refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => ?_)
      by_cases e : i = t
      · exact mul_eq_zero_of_right _ (if_neg (e ▸ m))
      · refine mul_eq_zero_of_left ?_ _
        have := (w.coins i t).2
        have d : still.computed w.word i t = 0 := if_neg e
        rw [Twist.rounded, d]
        omega
  have lo : lowEnd s ≤ radiusOf z := by
    rw [radiusOf, round_eq]
    exact Int.floor_mono (by linarith [hz.2.1])
  have hi : radiusOf z ≤ highEnd s := by
    have : (radiusOf z : ℝ) ≤ 2 ^ 10 * z.2 + 1 / 2 := round_le_add_half _
    have : 2 ^ 10 * endAt (s + 1) ≤ highEnd s := Int.le_ceil _
    exact Int.lt_add_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by push_cast; linarith [hz.2.2]))
  have wide : highEnd s - lowEnd s ≤ 6560 := by
    have := Int.lt_floor_add_one (2 ^ 10 * endAt s)
    have := Int.ceil_lt_add_one (2 ^ 10 * endAt (s + 1))
    exact (Int.cast_le (R := ℝ)).1 (by rw [lowEnd, highEnd]; push_cast; linarith)
  refine ⟨-ρ.half, mild_half h, e ▸ ⟨⟨fun t => ?_, fun t => ?_, ?_, sub_nonneg.2 room, ?_⟩, ?_, ?_, 0, by decide, ?_⟩⟩
  · simp only [a]; split_ifs <;> norm_num
  · simp only [flat]; split_ifs <;> norm_num
  · simp only [a, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_mem, univ_inter, sum_const, four']
    norm_num
  · rw [top]; norm_num
  · rw [Entry.shell, sh]; constructor <;> omega
  · rw [Entry.shell, sh]; constructor <;> omega
  · rw [top]; simp

end Glaze.Game.Path
