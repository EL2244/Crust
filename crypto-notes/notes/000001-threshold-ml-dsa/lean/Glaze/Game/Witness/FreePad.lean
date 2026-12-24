import Glaze.Game.Statement.FreePad
import Glaze.Game.Witness.Still
import Glaze.Game.Proof.Figures.SphereTails
import JointTest.Proof.CosetMoment
/-! # With free pads the lack is large -/
noncomputable section
namespace Glaze.Game.Witness.FreePad
open Common hiding Vec
open MeasureTheory Real Classical JointTest Qty Qty.Honest Still
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat
variable {ρ : Row} {R : Rotation}

/-! ## The last entry of the matrix -/
theorem dens_ge : 6.3 ≤ Qty.dens := by
  have : 63 * (2 ^ 128 * 127 !) ≤ 10 * 255‼ := by decide +kernel
  have : (63 : ℝ) * (2 ^ 128 * (127 ! : ℕ)) ≤ 10 * (255‼ : ℕ) := by exact_mod_cast this
  rw [Qty.dens, le_div_iff₀ (by positivity)]
  generalize (2 : ℝ) ^ 128 * (127 ! : ℕ) = y, ((255‼ : ℕ) : ℝ) = x at *
  linarith
theorem cap_low : projLaw 256 1 (Set.Ici (-0.1603)) ≤ .ofReal (1 - 0.00186) := by
  have := projLaw_prob 256 1
  have e := setIntegral_projLaw (fun _ => 1) (measurableSet_Ico (a := -0.18) (b := -0.1603))
  rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_eq_left.2 (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)] at e
  have low : 0.00186 ≤ (projLaw 256 1).real (Set.Ico (-0.18) (-0.1603)) := by
    rw [e]
    refine le_trans ?_ (intervalIntegral.integral_mono_on (f := fun _ => 6.3 * 0.015) (by norm_num) (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_)
    · norm_num
    · rw [mul_one]
      refine mul_le_mul dens_ge (le_trans (by norm_num) (pow_le_pow_left₀ (a := 0.9676) (by norm_num) ?_ 127)) (by norm_num) dens_pos.le
      nlinarith [ht.1, ht.2]
  have sum := measureReal_union (μ := projLaw 256 1) (s₁ := Set.Ico (-0.18) (-0.1603)) (s₂ := Set.Ici (-0.1603))
    (Set.disjoint_left.2 fun t a b => a.2.not_ge b) measurableSet_Ici
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith [measureReal_le_one (μ := projLaw 256 1) (s := Set.Ico (-0.18) (-0.1603) ∪ Set.Ici (-0.1603))])
theorem cap_high : projLaw 256 1 (Set.Ici 0.39) ≤ .ofReal 0.000001 :=
  (projLaw_Ici_le (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dens_le (by norm_num)) (by norm_num)).trans (by norm_num)))
/-- The last entry is of use. -/
def Good (w : Twist R) : Prop := w.rounded (Fin.last 256) (Fin.last 256) ∈ Set.Icc 2623 6560
theorem good_often (hR : R.NearHaar) : .ofReal 0.0018 ≤ mean R.twist fun w => ind (Good w) := by
  let u : Vec 257 := EuclideanSpace.single (Fin.last 256) 1
  have unit : ‖u‖ = 1 := by simp [u]
  have entry (ω) : ⟪u, R.mean ω u⟫ = (R.computed ω (Fin.last 256) (Fin.last 256) : ℝ) / 2 ^ 40 := by
    simp [u, EuclideanSpace.inner_single_left, Rotation.mean, Pi.single_apply]
  have small {x : ℝ} (h : x ≤ -21) : (2 : ℝ≥0∞) ^ x ≤ .ofReal 0.000001 := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ((rpow_le_rpow_of_exponent_le one_le_two h).trans ?_)
    rw [rpow_neg zero_le_two, show (21 : ℝ) = (21 : ℕ) by norm_num, rpow_natCast]
    norm_num
  have tail (k : Vec 257) (hk : ‖k‖ = 1) (x : ℝ) {y p : ℝ} (hy : y ≤ x - 2.1 / 10 ^ 5) (p0 : 0 ≤ p) (hp : projLaw 256 1 (Set.Ici y) ≤ .ofReal p) :
      mean R.law (fun ω => ind (x ≤ ⟪k, R.mean ω u⟫)) ≤ .ofReal ((1 + 0.000001) * p + 0.000001) := by
    rw [mean_ind, ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one]
    exact (hR.tails k u hk unit x).trans (add_le_add (mul_le_mul' (add_le_add le_rfl (small (by norm_num))) ((measure_mono (Set.Ici_subset_Ici.2 hy)).trans hp))
      (small (by norm_num)))
  have bad : mean R.twist (fun w => ind ¬ Good w) ≤ .ofReal (1 - 0.0018) := by
    refine le_trans ?_ ((mean_ind_or_le ..).trans ((add_le_add (tail (-u) (by rw [norm_neg, unit]) (-0.1601) (by norm_num) (by norm_num) cap_low)
      (tail u unit 0.4 (by norm_num) (by norm_num) cap_high)).trans ?_))
    · rw [Rotation.twist, mean_bind']
      refine mean_mono _ fun ω _ => ?_
      simp only [mean_bind', mean_pure']
      refine mean_le _ fun coins _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_mono fun n => ?_
      rw [inner_neg_left, entry, neg_le_neg_iff, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      by_contra! far
      have a : (2623 * 2 ^ 26 : ℤ) ≤ R.computed ω (Fin.last 256) (Fin.last 256) := by
        have : ((2623 * 2 ^ 26 : ℤ) : ℝ) ≤ R.computed ω (Fin.last 256) (Fin.last 256) := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]; linarith [far.1]
        exact_mod_cast this
      have b : R.computed ω (Fin.last 256) (Fin.last 256) ≤ (6559 * 2 ^ 26 : ℤ) := by
        have : (R.computed ω (Fin.last 256) (Fin.last 256) : ℝ) ≤ ((6559 * 2 ^ 26 : ℤ) : ℝ) := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]; linarith [far.2]
        exact_mod_cast this
      have := (coins (Fin.last 256) (Fin.last 256)).isLt
      exact n ⟨by unfold Twist.rounded; dsimp only; omega, by unfold Twist.rounded; dsimp only; omega⟩
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (ENNReal.add_le_add_iff_right (a := .ofReal (1 - 0.0018)) ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one, ← mean_ind_add_not R.twist Good]
  exact add_le_add le_rfl bad

/-! ## The cheaters -/
/-- The largest pad if the last entry is of use, and else none. -/
def pad (_ : Entry) (w : Twist R) : ℤ := if (Good w) then 531440 else 0
theorem top_range (w : Twist R) (c : Chal) : -21523360 ≤ aligned.topFor w c (pad aligned w) ∧
    aligned.topFor w c (pad aligned w) ≤ if (Good w) then -8603000 else 0 := by
  have e : aligned.topFor w c (pad aligned w) = (pad aligned w * (w.rounded (Fin.last 256) (Fin.last 256) * -3280) + 265720) / 9 ^ 6 := by
    simp only [Entry.topFor, product_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp [aligned]
  rw [e, pad]
  split_ifs with g
  · obtain ⟨a, b⟩ := g
    constructor <;> omega
  · norm_num
theorem rows_near : ∀ ρ ∈ rows, 5 ≤ ρ.T ∧ ρ.T ≤ ρ.N ∧ unitsAt (ρ.level / 100) lnHi + 3 * 2 ^ 37 + 6 * 10 ^ 11 ≤
    4 * (ρ.m₀ * 15066 * 8603000) - (ρ.T - 1 : ℕ) * halfAt ρ lnLo := by decide +kernel

theorem freePadLacks : FreePadLacks := ⟨fun _ _ _ _ _ _ => funext fun _ => by
  unfold weightFor weight
  dsimp only
  congr, fun R hR ρ h Z bound => by
  obtain ⟨c, f⟩ := Prem.exists_fit
  obtain ⟨t1, t2, far⟩ := rows_near ρ h
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simp; omega)
  obtain ⟨D, sub, hD⟩ := Finset.exists_subset_card_eq (s := C) (n := 4) (by omega)
  rw [← half_eq h, ← start_eq h, ← hC] at far
  have b := bound pad C 1 (fun _ => some aligned) c (fun _ w => by unfold pad; split_ifs <;> norm_num) le_rfl (Nat.le_add_left ..) (by omega) f
  have low : mean (tossed ρ R) (fun ω => ∏ l, ind (l ∈ D → Good (ω l))) * .ofReal 0.9 ≤ ∑' x, weightFor (R := R) pad C (fun _ => some aligned) c 1 x := by
    rw [ENNReal.tsum_prod', mean, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    simp only [weightFor, ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul_right ?_ _
    by_cases good : ∀ l ∈ D, Good (ω l)
    swap
    · obtain ⟨l, hl⟩ := not_forall.1 good
      rw [prod_eq_zero (mem_univ l) (ind_neg hl), zero_mul]
      exact zero_le
    rw [prod_eq_one fun l _ => ind_pos (good l), one_mul]
    have range := (inRange (⟨(), fun _ _ => 0, 0, 0⟩ : Twist same) c h)
    have able : ∀ l ∈ C, ∃ y ∈ (some aligned : Option Entry), y.Fits ∧ Short y.κ ∧ ∑ t, y.a t ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ y.room ρ c ∧
        |y.topFor (ω l) c (pad y (ω l))| ≤ 21523360 := fun l _ => ⟨aligned, rfl, range.1, range.2.1, range.2.2.1, range.2.2.2.1, by
      have := top_range (ω l) c
      rw [abs_le]; split_ifs at this <;> omega⟩
    simp only [if_pos able]
    refine lack_ge h (far.trans ?_) _
    have m : (0 : ℤ) ≤ ρ.m₀ := Nat.cast_nonneg _
    calc _ = ∑ l ∈ C, ((if l ∈ D then (ρ.m₀ * 15066 * 8603000 : ℤ) else 0) - ρ.half) := by
          rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.2 sub, sum_const, sum_const, hD, nsmul_eq_mul, nsmul_eq_mul]; rfl
      _ ≤ _ := sum_le_sum fun l _ => le_trans ?_ (add_le_add (le_max_right ..) (by norm_num [slack] : (0 : ℤ) ≤ slack))
    have r := high_ge (aligned.j + (ω l).shift) (aligned.j' + (ω l).shift')
    have t := (top_range (ω l) c).2
    simp only [Option.elim, Entry.shell, add_zero]
    generalize aligned.topFor (ω l) c (pad aligned (ω l)) = t' at t
    split_ifs with hl
    · rw [if_pos (good l hl)] at t
      nlinarith [mul_nonneg m (mul_nonneg (sub_nonneg.2 r) (show 0 ≤ -t' by omega)), mul_nonneg m (show 0 ≤ -8603000 - t' by omega)]
    · have t0 : 0 ≤ -t' := by split_ifs at t <;> omega
      nlinarith [mul_nonneg m (mul_nonneg (show 0 ≤ highEnd (shell (aligned.j + (ω l).shift) (aligned.j' + (ω l).shift')) by omega) t0)]
  have four : ENNReal.ofReal 0.0018 ^ 4 ≤ mean (tossed ρ R) fun ω => ∏ l, ind (l ∈ D → Good (ω l)) := by
    rw [tossed, JointTest.Proof.mean_indep_prod (fun _ => R.twist) fun l w => ind (l ∈ D → Good w), ← hD, ← prod_const, ← prod_subset (subset_univ D) fun l _ hl => by simp [hl, ind]]
    exact prod_le_prod' fun l hl => by simpa only [hl, true_imp_iff] using good_often hR
  have all := (mul_le_mul_left four _).trans (low.trans b)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff'] at all
  rcases all with all | all
  · linarith [show (2⁻¹ : ℝ) ^ 37 ≤ 0.0018 ^ 4 * 0.9 by norm_num]
  · norm_num at all⟩

end Glaze.Game.Witness.FreePad
namespace Glaze.Game.Witness

theorem freePadLacks : FreePadLacks := FreePad.freePadLacks

end Glaze.Game.Witness
