import RimeCapped.Levers.Proof.Check.Moment
import RimeCapped.Proof.Check.Binomial
import RimeCapped.Levers.Statement.Lemmas
/-! # The sampled key check, on fit challenges -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Real Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice}

namespace Check
/-- For one pair, a piece passes the test of norms with a shift over ν at most at the mean rate. -/
theorem over_pair (F : Fit ρ κ) {ν : ℝ} (hν : 0 ≤ ν) (y : ρ.Places × Challenge) :
    mean ρ.piece (fun x => ind (ρ.excess (real x) ≤ 0 ∧ ρ.Over x ν y)) ≤ .ofReal (meanRate ρ ν) := by
  by_cases h : ρ.admits y.1 y.2
  · have χ := F.pieces.2.2.1
    calc _ ≤ mean ρ.piece fun x => .ofReal (exp (-(ρ.χ * ν ^ 2))) * .ofReal (exp (ρ.χ * nu y.1 y.2 (real x) ^ 2 - ρ.excess (real x))) :=
          mean_mono _ fun x _ => by
            by_cases hx : ρ.excess (real x) ≤ 0 ∧ ρ.Over x ν y
            · rw [ind_pos hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal, one_le_exp_iff]
              linarith [hx.1, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν hx.2.2.le 2) χ.le]
            · simp [ind_neg hx]
      _ ≤ .ofReal (exp (-(ρ.χ * ν ^ 2))) * (2 * .ofReal (exp ρ.Ω0)) := by
          rw [mean_mul]; exact mul_le_mul_right (moment F (F.admits _ _ h)) _
      _ = _ := by
          rw [meanRate, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, sub_eq_neg_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le,
            mul_left_comm]
  · simp [Row.Over, h]

/-- The mean over pieces of the share of pairs has the same bound. -/
theorem over_share (F : Fit ρ κ) {ν : ℝ} (hν : 0 ≤ ν) :
    mean ρ.piece (fun x => ind (ρ.excess (real x) ≤ 0) * .ofReal (share ρ (ρ.Over x ν))) ≤ .ofReal (meanRate ρ ν) := by
  set S : Finset (ρ.Places × Challenge) := univ ×ˢ fits ρ with hS
  have card : (Fintype.card ρ.Places * #(fits ρ) : ℝ) = #S := by rw [hS, card_product, card_univ, Nat.cast_mul]
  rcases S.eq_empty_or_nonempty with h | h
  · have zero (E) : share ρ E = 0 := by rw [share, card, h, card_empty, Nat.cast_zero, div_zero]
    simp only [zero, ENNReal.ofReal_zero, mul_zero, mean_const, zero_le]
  have pos : (0 : ℝ) < #S := Nat.cast_pos.2 h.card_pos
  have e (x : Pair) : ind (ρ.excess (real x) ≤ 0) * .ofReal (share ρ (ρ.Over x ν)) =
      (#S : ℝ≥0∞)⁻¹ * ∑ y ∈ S, ind (ρ.excess (real x) ≤ 0 ∧ ρ.Over x ν (y.1, y.2 - ρ.fixed)) := by
    simp only [ind_and, ← mul_sum]
    rw [mul_left_comm, share, card, ← hS, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
      card_filter]
    simp only [ind, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [e]
  rw [mean_mul, mean_sum]
  refine (mul_le_mul_right (sum_le_card_nsmul S _ _ fun y _ => over_pair F hν _) _).trans_eq ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 h.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Markov's inequality over pieces. -/
theorem over_rate (F : Fit ρ κ) {ν p : ℝ} (hν : 0 ≤ ν) (hp : 0 < p) :
    mean ρ.piece (fun x => ind (ρ.excess (real x) ≤ 0 ∧ p < share ρ (ρ.Over x ν))) ≤ .ofReal (min 1 (meanRate ρ ν / p)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, le_min_iff, ENNReal.ofReal_div_of_pos hp,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hp).ne') (.inl ENNReal.ofReal_ne_top), ← mean_mul_const]
  refine ⟨mean_ind_le_one .., le_trans (mean_mono _ fun x _ => ?_) (over_share F hν)⟩
  by_cases hx : ρ.excess (real x) ≤ 0 ∧ p < share ρ (ρ.Over x ν)
  · rw [ind_pos hx, ind_pos hx.1]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hx.2.le) _
  · simp [ind_neg hx]

theorem level_nonneg (F : Fit ρ κ) : ∀ z ≤ ρ.Z, 0 ≤ ρ.level z
  | 0, _ => F.levels.1
  | z + 1, h => (level_nonneg F z (by omega)).trans (F.levels.2 z h).1
end Check
open Levers.Check RimeCapped.Check

theorem keyCheck : KeyCheck := by
  intro ρ κ F D N
  let bad (z : ℕ) (p : ℝ) (x : Pair) : Prop := ρ.excess (real x) ≤ 0 ∧ p < share ρ (ρ.Over x (ρ.level z))
  have one (x : Pair) : mean D.samples (fun s => ind (ρ.check x s ∧ ¬ GoodKey ρ κ x)) ≤
      ∑ z ∈ range ρ.Z, ind (bad z (κ.p z) x) * .ofReal (binomial ρ.nc (ρ.count z) (κ.p z)) + ind (bad ρ.Z (topRate ρ) x) := by
    by_cases top : bad ρ.Z (topRate ρ) x
    · exact (mean_ind_le_one ..).trans (ind_pos top ▸ le_add_self)
    by_cases h : ∃ z < ρ.Z, bad z (κ.p z) x
    · obtain ⟨z, hz, b⟩ := h
      refine le_trans ?_ (le_add_right (single_le_sum (f := fun z => ind (bad z (κ.p z) x) * .ofReal (binomial ρ.nc (ρ.count z) (κ.p z)))
        (fun _ _ => zero_le) (mem_range.2 hz)))
      rw [ind_pos b, one_mul]
      refine le_trans (mean_ind_mono _ fun s _ hs => ?_)
        (few_hits D.pair (fun s => ∀ y ∈ s, ρ.Over x (ρ.level z) y) (F.levels.2 z hz).2.1.le (b.2.le.trans (N.pair _)) ρ.nc (ρ.count z))
      convert (F.check x s hs.1).2 z hz
    · refine le_of_eq_of_le ((mean_ind_eq_zero ..).2 fun s _ hs => hs.2 ?_) zero_le
      have ex := (F.check x s hs.1).1
      exact ⟨fun z hz => not_lt.1 fun lt => h ⟨z, hz, ex, lt⟩, not_lt.1 fun lt => top ⟨ex, lt⟩⟩
  have rate : 0 < meanRate ρ (ρ.level ρ.Z) := by unfold meanRate; positivity
  have low (z : ℕ) (hz : z ∈ range ρ.Z) : mean ρ.piece (fun x => ind (bad z (κ.p z) x) * .ofReal (binomial ρ.nc (ρ.count z) (κ.p z))) ≤
      .ofReal (1 / 2 ^ 130) := by
    obtain ⟨-, p0, p1, h⟩ := F.levels.2 z (mem_range.1 hz)
    rw [mean_mul_const, mul_comm]
    refine (mul_le_mul_right (over_rate F (level_nonneg F z (mem_range.1 hz).le) p0) _).trans ?_
    rw [← ENNReal.ofReal_mul (binomial_nonneg p0.le p1)]
    exact ENNReal.ofReal_le_ofReal h
  have high : mean ρ.piece (fun x => ind (bad ρ.Z (topRate ρ) x)) ≤ .ofReal (1 / 2 ^ 130) :=
    (over_rate F (level_nonneg F _ le_rfl) (by unfold topRate; positivity)).trans (ENNReal.ofReal_le_ofReal ((min_le_right ..).trans_eq (by
      unfold topRate; field_simp)))
  refine (mean_mono _ fun x _ => one x).trans ?_
  rw [mean_add, mean_sum]
  refine (add_le_add (sum_le_card_nsmul _ _ _ low) high).trans_eq ?_
  rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
end RimeCapped.Levers
