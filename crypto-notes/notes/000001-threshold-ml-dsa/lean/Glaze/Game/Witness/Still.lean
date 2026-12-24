import Glaze.Game.Statement.Needed
import Glaze.Game.Proof.Figures.HonestLack
import Glaze.Game.Proof.Figures.Tables
import Glaze.Game.Proof.Figures.Derived
/-! # With no rotation the lack is large -/
noncomputable section
namespace Glaze.Game.Witness.Still
open Common hiding Vec
open Real Classical JointTest Qty Qty.Honest
open Finset hiding image
open scoped ENNReal

abbrev same : Rotation := ⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩
/-- No key bound, and a direction against the pad. -/
def aligned : Entry := ⟨0, fun t => if t = Fin.last 256 then -3280 else 0, 0, 0⟩
/-- The value `n₁` of this entry, for the bound `b`. -/
def topAt (b : ℤ) : ℤ := (b * (2 ^ 14 * -3280) + 265720) / 9 ^ 6
variable {ρ : Row} (w : Twist same) (c : Chal)

theorem rounded_eq (i t : Fin 257) : w.rounded i t = if i = t then 2 ^ 14 else 0 := by
  have := (w.coins i t).isLt
  unfold Twist.rounded
  dsimp only
  split_ifs <;> omega
theorem product_zero : polyMul (selfAdjoint aligned.κ) c = 0 := by
  have : selfAdjoint aligned.κ = 0 := by funext t; simp [selfAdjoint, aligned]
  rw [this]; funext k; simp [polyMul]
theorem room_eq : aligned.room ρ c = ρ.b ^ 2 := by simp [Entry.room, product_zero]
theorem top_eq (b0 : 0 ≤ ρ.b) : aligned.top ρ w c = topAt ρ.b := by
  have s : (ρ.b ^ 2).sqrt = ρ.b := by rw [sq, Int.sqrt_eq, Int.natAbs_of_nonneg b0]
  simp only [Entry.top, room_eq, product_zero, s, rounded_eq, topAt]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp [aligned]
theorem rows_far : ∀ ρ ∈ rows, 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N ∧ 0 < bAt ρ lnHi ∧ topAt (bAt ρ lnHi) ≤ 0 ∧ -21523360 ≤ topAt (bAt ρ lnHi) ∧
    unitsAt (ρ.level / 100) lnHi + 3 * 2 ^ 37 + 6 * 10 ^ 11 ≤
      (ρ.T - 1 : ℕ) * (-halfAt ρ lnLo - ρ.m₀ * 15066 * topAt (bAt ρ lnHi)) := by decide +kernel
theorem high_ge (j j' : ZMod 32) : 15066 ≤ highEnd (shell j j') := by
  have s : shell j j' < 63 := by have := j'.val_lt; unfold shell; split_ifs <;> omega
  rw [(tables _ s).2]
  exact_mod_cast (by decide +kernel : ∀ s < 63, 15066 ≤ highTable.getD s 0) _ s
theorem inRange (h : ρ ∈ rows) : aligned.InRange ρ w c := by
  obtain ⟨-, -, b0, t0, t1, -⟩ := rows_far ρ h
  rw [← b_eq h] at b0 t0 t1
  refine ⟨fun t => ?_, fun t => ?_, ?_, by rw [room_eq]; positivity, by rw [top_eq w c b0.le, abs_le]; omega⟩
  · simp only [aligned]; split_ifs <;> norm_num
  · simp only [aligned, Pi.zero_apply]; split_ifs <;> norm_num
  · simp only [aligned, ite_pow]; norm_num
theorem most_ge (h : ρ ∈ rows) {C : Finset (Party ρ)} (hC : #C = ρ.T - 1) (ω : Party ρ → Twist same) :
    ρ.start + 3 * 2 ^ 37 + 6 * 10 ^ 11 ≤ most C (fun _ => some aligned) ω c := by
  obtain ⟨-, -, b0, t0, -, far⟩ := rows_far ρ h
  rw [← b_eq h, ← half_eq h, ← start_eq h, ← hC] at far
  rw [← b_eq h] at b0 t0
  refine far.trans ?_
  rw [most, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l _ => le_trans ?_ (add_le_add (le_max_right ..) (by norm_num [slack] : (0 : ℤ) ≤ slack))
  have := high_ge (aligned.j + (ω l).shift) (aligned.j' + (ω l).shift')
  simp only [scoreAt, Option.elim, top_eq _ c b0.le, Entry.shell, add_zero]
  have m : (0 : ℤ) ≤ ρ.m₀ := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg m (sub_nonneg.2 this)) (neg_nonneg.2 t0)]

/-- One honest score lies above minus one nat with a chance of 0.9 or more. -/
theorem above (h : ρ ∈ rows) : .ofReal 0.9 ≤ ∑' n, uncut ρ 1 n * ind (-(6 * 10 ^ 11) ≤ n) := by
  have one : ∑' n, uncut ρ 1 n = 1 := PMF.tsum_coe _
  have low : (∑' n, uncut ρ 1 n * ind (¬ (-(6 * 10 ^ 11) ≤ n))) ≤ .ofReal 0.1 := by
    have step (n : ℤ) : ind (¬ (-(6 * 10 ^ 11) ≤ n)) ≤ .ofReal (exp (-10)) * weigh (-10) n := ind_le fun a => by
      rw [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
      have a : (n : ℝ) ≤ -(6 * 10 ^ 11) := by exact_mod_cast (not_le.1 a).le
      nlinarith [unit_near.1]
    refine (ENNReal.tsum_le_tsum fun n => (mul_le_mul_right (step n) _).trans_eq (mul_left_comm ..)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (mgf_uncut ρ (by norm_num) (by norm_num)) _).trans ?_
    have p : ((1 : ℝ≥0∞) + 2⁻¹ ^ 200) ^ 16 ≤ .ofReal 2 := by
      have e : ((1 : ℝ≥0∞) + 2⁻¹ ^ 200) = .ofReal (1 + 2⁻¹ ^ 200) := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [e, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (pow_le_pow_left₀ (by positivity) (b := 1.01) ?_ 16) (by norm_num))
      have : (2⁻¹ : ℝ) ^ 200 ≤ 2⁻¹ ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      linarith
    refine (mul_le_mul_right (mul_le_mul_left p _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have s : Qty.spread ρ 1 ≤ 0.03 := by
      have := B_range h; have := unit_near
      unfold Qty.spread Prem.s2
      push_cast
      nlinarith
    have : exp (-10 + Qty.spread ρ 1 * (10 ^ 2 + 10) / 2) ≤ 0.05 :=
      (exp_le_exp.2 (by push_cast; linarith)).trans ((exp_neg_le 8).trans (by norm_num))
    linarith
  have split : (1 : ℝ≥0∞) = (∑' n, uncut ρ 1 n * ind (-(6 * 10 ^ 11) ≤ n)) + ∑' n, uncut ρ 1 n * ind (¬ (-(6 * 10 ^ 11) ≤ n)) := by
    rw [← ENNReal.tsum_add, ← one]
    refine tsum_congr fun n => ?_
    rw [← mul_add]
    by_cases a : -(6 * 10 ^ 11) ≤ n
    · rw [ind_pos a, ind_neg (not_not.2 a), add_zero, mul_one]
    · rw [ind_neg a, ind_pos a, zero_add, mul_one]
  refine (ENNReal.add_le_add_iff_right (a := .ofReal 0.1) ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (0.9 : ℝ) + 0.1 = 1 by norm_num, ENNReal.ofReal_one, split]
  exact add_le_add le_rfl low
/-- The term `K = -1` of the lack. -/
theorem lack_ge (h : ρ ∈ rows) {hi : ℤ} (far : ρ.start + 3 * 2 ^ 37 + 6 * 10 ^ 11 ≤ hi) (lo : ℤ) : .ofReal 0.9 ≤ ∑' v, lack ρ 1 hi lo v := by
  refine le_trans ?_ (ENNReal.tsum_le_tsum (f := fun v => terms (Set.Iio 0) (uncut ρ 1) v * ind (ρ.start - hi ≤ v)) fun v => ?_)
  · rw [tsum_terms]
    refine le_trans ?_ (ENNReal.le_tsum ⟨-1, by simp⟩)
    refine (above h).trans (le_trans (le_of_eq ?_) (sum_le_sum (f := fun _ => 1 / 128 * ∑' n, uncut ρ 1 n * ind (-(6 * 10 ^ 11) ≤ n)) fun J _ => ?_))
    · rw [sum_share, one_mul]
    · refine mul_le_mul' (by simp) (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (ind_mono fun a => ?_) _)
      have := (comb_mem J).1
      dsimp only
      omega
  · unfold lack
    by_cases a : ρ.start - hi ≤ v
    · simp only [ind, a, if_true, mul_one]; exact le_self_add.trans le_self_add
    · simp [ind, a]

theorem stillLacks : StillLacks := fun ρ h Z _ _ _ ch => by
  obtain ⟨c, f⟩ := Prem.exists_fit
  obtain ⟨t1, t2, -⟩ := rows_far ρ h
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simp; omega)
  have b := ch.lack C 1 (fun _ => some aligned) c le_rfl (Nat.le_add_left ..) (by omega) f
  have : ENNReal.ofReal 0.9 ≤ ∑' x, weight (R := same) C (fun _ => some aligned) c 1 x := by
    rw [ENNReal.tsum_prod', ← one_mul (ENNReal.ofReal _), ← (tossed ρ same).tsum_coe, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    have p : Provable C (fun _ => some aligned) ω c := fun l _ => ⟨aligned, rfl, inRange _ c h⟩
    simp only [weight, if_pos p, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (lack_ge h (most_ge c h hC ω) _) _
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith [ch.ranges.1])).1 (this.trans b)
  linarith

end Glaze.Game.Witness.Still
