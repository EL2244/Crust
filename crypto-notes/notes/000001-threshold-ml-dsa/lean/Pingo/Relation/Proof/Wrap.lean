import Pingo.Relation.Statement.Sound
import Pingo.Relation.Proof.Affine

/-! # The constants of a row, and why no equation wraps modulo the prime -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

theorem delta_gt : 0.0027076 < delta := by have := Real.log_two_gt_d9; rw [delta]; linarith
theorem delta_lt : delta < 0.0027077 := by have := Real.log_two_lt_d9; rw [delta]; linarith
theorem delta_pos : 0 < delta := by linarith [delta_gt]
theorem varpi_pos : 0 < varpi := div_pos (by norm_num) delta_pos
theorem dev_eq (r : Row) : dev r = r.Bt * delta / 2 ^ 14 := by rw [dev, varpi]; field_simp
theorem dev_nonneg (r : Row) : 0 ≤ dev r := div_nonneg (Nat.cast_nonneg _) varpi_pos.le

theorem rowsTuned_holds : RowsTuned := fun r v s => by
  refine ⟨s.corrupt.2.2.2.trans (by norm_num), ?_, v.half, v.theta, v.extra⟩
  have h1 : (r.Bt : ℝ) ≤ varpi * r.B := by
    have := Int.floor_le (varpi * r.B)
    rwa [← v.Bt, Int.cast_natCast] at this
  have h2 : r.B ≤ 0.17 := by
    have : (r.B4 : ℝ) ≤ 1700 := by exact_mod_cast s.deviation.2
    rw [Row.B]; linarith
  rw [dev, div_le_iff₀ varpi_pos]
  nlinarith [varpi_pos]

namespace Tuned
variable {r : Row} (h : Tuned r)
include h

theorem bt_le : (r.Bt : ℝ) ≤ 2 ^ 20 := by
  have := h.deviation
  rw [dev_eq] at this
  nlinarith [delta_gt, Nat.cast_nonneg (α := ℝ) r.Bt]

theorem half_near : |(r.half : ℝ) - 2 ^ 63 / delta * (dev r ^ 2 / 2)| ≤ 1 / 2 := by
  have e : 2 ^ 63 / delta * (dev r ^ 2 / 2) = 2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta) := by
    have := delta_pos; have := varpi_pos
    rw [dev]; field_simp
  have := abs_sub_round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  rwa [← h.half, Int.cast_natCast, abs_sub_comm, ← e] at this

theorem theta_le : (r.theta : ℝ) ≤ 2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5) := by
  have := Int.floor_le (2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5))
  rwa [← h.theta, Int.cast_natCast] at this

theorem le_theta : (2 : ℤ) ^ 63 ≤ r.theta := by
  rw [h.theta, Int.le_floor, div_mul_eq_mul_div, le_div_iff₀ delta_pos]
  push_cast
  nlinarith [dev_nonneg r]

theorem sizes : (r.Bt : ℤ) ≤ 2 ^ 20 ∧ (r.half : ℤ) ≤ 2 ^ 67 ∧ (r.theta : ℤ) ≤ 2 ^ 68 := by
  have d := h.deviation
  have d0 := dev_nonneg r
  have q : 2 ^ 63 / delta ≤ 2 ^ 72 := by rw [div_le_iff₀ delta_pos]; linarith [delta_gt]
  have q0 : 0 ≤ 2 ^ 63 / delta := (div_pos (by norm_num) delta_pos).le
  refine ⟨by exact_mod_cast h.bt_le, ?_, ?_⟩
  · have := (abs_le.1 h.half_near).2
    have : 2 ^ 63 / delta * (dev r ^ 2 / 2) ≤ 2 ^ 72 * (1 / 64) :=
      mul_le_mul q (by nlinarith) (by positivity) (by norm_num)
    have : (r.half : ℝ) ≤ 2 ^ 67 := by linarith
    exact_mod_cast this
  · have := h.theta_le
    have : 2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5) ≤ 2 ^ 72 * (1 / 16) :=
      mul_le_mul q (by linarith [delta_lt]) (by linarith [delta_pos]) (by norm_num)
    have : (r.theta : ℝ) ≤ 2 ^ 68 := by linarith
    exact_mod_cast this

theorem span_le {n e : ℕ} (hn : r.sets ≤ n) (he : 2574 ^ 2 * n < 10 ^ 4 * 4 ^ e) :
    span r ≤ 2 ^ (43 + e) + 17 * n * 2 ^ 43 := by
  have : r.extra - 44 ≤ e := h.extra.2.2 ((Nat.mul_le_mul_left _ hn).trans_lt he)
  have := h.extra.1
  rw [span]
  gcongr
  · norm_num
  · omega
end Tuned

theorem sets_le (r : Row) {n : ℕ} (h : r.T ≤ n + 1) : r.sets ≤ n.choose (n / 2) :=
  (Nat.choose_le_choose _ (by omega)).trans (Nat.choose_le_middle _ _)

theorem figures_holds : Figures := by
  refine ⟨fun r h => ?_, ?_, fun M O h i t => ?_⟩
  · have s : r.sets ≤ 48620 := (sets_le r (n := 18) h.signers).trans (by decide +kernel)
    refine ⟨(h.span_le (e := 13) s (by norm_num)).trans (by norm_num), s.trans (by norm_num), fun h17 => ?_⟩
    have s : r.sets ≤ 12870 := (sets_le r (n := 16) h17).trans (by decide +kernel)
    have : (span r : ℝ) ≤ 222886 * 2 ^ 43 := by
      exact_mod_cast (h.span_le (e := 12) s (by norm_num)).trans (by norm_num)
    have : (222887 * 2 ^ 43 : ℝ) < 2 ^ (60.8 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (60.8 : ℝ)), ← Real.rpow_mul (by norm_num),
        show (60.8 : ℝ) * (5 : ℕ) = (304 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (by decide +kernel : (222887 * 2 ^ 43) ^ 5 < 2 ^ 304)
    linarith
  · have a : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 14 / 10 ^ 6 := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-16.2 : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-16.2 : ℝ) * (5 : ℕ) = -(81 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    have b : (2 : ℝ) ^ (-17.1 : ℝ) ≤ 1 / 2 ^ 17 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (-17.1 : ℝ) ≤ -(17 : ℕ) by norm_num)).trans_eq ?_
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    rw [near]; linarith
  · have h1 := h (EuclideanSpace.single t 1)
    set w : Glaze.Vec 257 := WithLp.toLp 2 fun i => ∑ t', (M i t' : ℝ) / 2 ^ 24 * (EuclideanSpace.single t (1 : ℝ)) t'
    have h2 : ‖w‖ ≤ 2 := by
      have := norm_le_norm_sub_add w (O (EuclideanSpace.single t 1))
      rw [O.norm_map] at this
      rw [EuclideanSpace.norm_single, norm_one] at this h1
      linarith
    have h3 : ‖w i‖ ≤ 2 := (PiLp.norm_apply_le w i).trans h2
    have e : w i = (M i t : ℝ) / 2 ^ 24 := by simp [w, Pi.single_apply]
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24), div_le_iff₀ (by positivity)] at h3
    have : |(M i t : ℝ)| ≤ 2 ^ 25 := by linarith
    exact_mod_cast this

section Sizes
variable {a b x y : ℤ}
theorem b_add (ha : |a| ≤ x) (hb : |b| ≤ y) : |a + b| ≤ x + y := (abs_add_le _ _).trans (add_le_add ha hb)
theorem b_sub (ha : |a| ≤ x) (hb : |b| ≤ y) : |a - b| ≤ x + y := (abs_sub _ _).trans (add_le_add ha hb)
theorem b_mul (ha : |a| ≤ x) (hb : |b| ≤ y) : |a * b| ≤ x * y := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
theorem b_sq (ha : |a| ≤ x) : |a ^ 2| ≤ x * x := by rw [sq]; exact b_mul ha ha
theorem b_sum {n : ℕ} {g : Fin n → ℤ} (h : ∀ i, |g i| ≤ x) : |∑ i, g i| ≤ n * x := by
  simpa using (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ x fun i _ => h i)
theorem b_num (x : ℤ) (h : 0 ≤ x := by norm_num) : |x| ≤ x := (abs_of_nonneg h).le
theorem b_nat {n : ℕ} (h : (n : ℤ) ≤ x) : |(n : ℤ)| ≤ x := (abs_of_nonneg (Int.natCast_nonneg n)).trans_le h
theorem b_centre {c : ℤ} (h : |a - c| ≤ x) (hc : 0 ≤ c ∧ c ≤ x := by norm_num) : |a| ≤ 2 * x := by
  rw [abs_le] at h ⊢; omega
end Sizes

theorem sides_small {r : Row} {P : Public} {s : Shared ℤ} (h : Tuned r) (hP : P.Ranged) (w : s.Within (2 ^ 63) (2 ^ 16))
    (ρ : Rule) : |left r P s ρ| + |right r P s ρ| ≤ 2 ^ 254 := by
  obtain ⟨bt, half, theta⟩ := h.sizes
  replace bt := b_nat bt
  replace half := b_nat half
  replace theta := b_nat theta
  have t (e : Later) (he : e.centre = 0) : |s.later e| ≤ 2 ^ 63 * 2 ^ e.size := by simpa only [he, sub_zero] using w.later e
  have a (i) : |s.a i| ≤ 2 ^ 63 * 2 ^ 9 := (sub_zero (s.a i)) ▸ w.leaf (.dir i)
  have u : |s.leaf .u| ≤ 2 * (2 ^ 63 * 2 ^ 31) := b_centre (c := 2 ^ 31) (w.leaf .u)
  have radius : |s.later .radius| ≤ 2 * (2 ^ 63 * 2 ^ 15) := b_centre (c := 2 ^ 16) (w.later .radius)
  have pad : |s.later .pad| ≤ 2 * (2 ^ 63 * 2 ^ 19) := b_centre (c := 2 ^ 19) (w.later .pad)
  have carry : |s.later .carry| ≤ 2 * (2 ^ 63 * 2 ^ 0) := b_centre (c := 1) (w.later .carry)
  have product : |s.later .product| ≤ 2 ^ 63 * 2 ^ 57 := t _ rfl
  have gap : |s.later .gap| ≤ 2 ^ 63 * 2 ^ 63 := t _ rfl
  have e (l) : |s.e l| ≤ 2 ^ 67 := by
    have sh (l) : |s.later (.shell l)| ≤ 2 ^ 63 * 2 ^ 0 := t _ rfl
    refine Fin.cases ?_ (fun l => (sh l).trans (by norm_num)) l
    exact (b_sub (b_num 1) (b_sum sh)).trans (by norm_num)
  have rank : |s.rank P| ≤ 2 ^ 97 := by
    have σ : |P.shift| ≤ 2 ^ 32 := abs_le.2 ⟨by have := hP.shift; omega, hP.shift.2.le⟩
    exact (b_sub (b_add u σ) (b_mul (b_num (2 ^ 32)) (t .wrap rfl))).trans (by norm_num [Later.size])
  have key (i) : |s.key P i| ≤ 2 ^ 85 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Shared.key, Fin.snoc_last] using pad.trans (by norm_num)
    · simp only [Shared.key, Fin.snoc_castSucc]
      refine (b_sum (x := 1 * (2 ^ 63 * 2 ^ 14)) fun m => b_mul ?_ ?_).trans (by norm_num)
      · simp only [Int.cast_id]
        split_ifs
        exacts [hP.c _, (abs_neg _).trans_le (hP.c _)]
      · unfold whole
        split_ifs
        exacts [w.kappa _, (abs_neg _).trans_le (w.kappa _), by norm_num]
  have beta (l) : |s.beta l| ≤ 2 ^ 65 := by
    have σ : |s.sums l| ≤ 2 ^ 16 := abs_le.2 ⟨by have := w.sums l; omega, (w.sums l).2⟩
    exact (b_sub σ (b_mul (b_num 2) (t (.half l) rfl))).trans (by norm_num [Later.size])
  have score : |s.score P| ≤ 2 ^ 83 := by
    have o : |(P.sent.val : ℤ)| ≤ 2 ^ 13 := b_nat (by exact_mod_cast (ZMod.val_lt P.sent).le)
    have p (l : Fin 13) : |(2 : ℤ) ^ l.val| ≤ 2 ^ 13 :=
      (abs_of_nonneg (by positivity)).trans_le (pow_le_pow_right₀ (by norm_num) l.2.le)
    exact (b_sub (b_add o (b_sum fun l => b_mul (p l) (beta l))) (b_mul (b_num (2 ^ 13)) carry)).trans (by norm_num)
  have lastRank : |s.lastRank| ≤ 2 ^ 104 := by
    have st : ∀ l : Fin 16, |(start l : ℤ) - 1| ≤ 2 ^ 32 := by decide +kernel
    exact (b_sum fun l => b_mul (e l) (st l)).trans (by norm_num)
  have lastRadius : |s.lastRadius| ≤ 2 ^ 88 := by
    have en : ∀ l : Fin 16, |(ends l : ℤ)| ≤ 2 ^ 17 := by decide +kernel
    exact (b_sum fun l => b_mul (e l) (en l)).trans (by norm_num)
  have keys := b_sum fun i => b_sq (key i)
  cases ρ with
  | r1 =>
    exact (add_le_add (b_add (b_mul (b_num 4) (b_sub (b_num (8200 ^ 2)) (b_sum fun i => b_sq (a i)))) (b_num 1))
      (b_sum fun j => b_sq (x := 2 ^ 63 * 2 ^ 9) (t (.root1 j) rfl))).trans (by norm_num)
  | r3 =>
    have root (j) : |s.later (.root3 j)| ≤ 2 ^ 63 * 2 ^ 31 := (t _ rfl).trans (by
      simp only [Later.size]; split_ifs <;> norm_num)
    exact (add_le_add (b_add (b_mul (b_num 4) (b_mul rank (b_sub lastRank rank))) (b_num 1))
      (b_sum fun j => b_sq (root j))).trans (by norm_num)
  | r4 =>
    exact (add_le_add (b_add (b_mul (b_num 4) (b_mul radius (b_sub lastRadius radius))) (b_num 1))
      (b_sum fun j => b_sq (x := 2 ^ 63 * 2 ^ 15) (t (.root4 j) rfl))).trans (by norm_num)
  | r5 =>
    exact (add_le_add (b_add (b_mul (b_num 4) (b_sub (b_sq bt) keys)) (b_num 1))
      (b_sum fun j => b_sq (x := 2 ^ 63 * 2 ^ 11) (t (.root5 j) rfl))).trans (by norm_num)
  | r6 =>
    exact (add_le_add (b_add (b_mul (b_num 4) (b_add (b_sub (b_mul (b_num 2) pad) (b_sq bt)) keys)) (b_num 1))
      (b_sum fun j => b_sq (x := 2 ^ 63 * 2 ^ 11) (t (.root6 j) rfl))).trans (by norm_num)
  | r7 =>
    exact le_trans (add_le_add product (b_sum fun i => b_mul (key i) (b_sum fun j => b_mul (hP.matrix i j) (a j))))
      (by norm_num)
  | r8 =>
    exact le_trans (add_le_add gap (b_add (b_add (b_mul (b_num (2 ^ 63)) score) half) (b_mul radius product)))
      (by norm_num)
  | r9 =>
    exact (add_le_add (b_sub (b_sq theta) (b_sq gap)) (b_add (b_add (b_sq (x := 2 ^ 63 * 2 ^ 63) (t .y1 rfl))
      (b_sq (x := 2 ^ 63 * 2 ^ 32) (t .y2 rfl))) (t .z rfl))).trans (by norm_num [Later.size])
  | r2 l =>
    exact (add_le_add (b_sq (e l)) (e l)).trans (by norm_num)
  | r10 l =>
    exact (add_le_add (b_sq (beta l)) (beta l)).trans (by norm_num)

/-- An equation holds modulo the prime exactly if the prime divides its residue. -/
theorem holdsMod_iff (r : Row) (P : Public) (s : Shared ℤ) :
    HoldsMod r P s ↔ ∀ ρ, ((prime : ℕ) : ℤ) ∣ left r P s ρ - right r P s ρ := by
  refine forall_congr' fun ρ => ?_
  have := (maps_holds ℤ (ZMod prime) (Int.castRingHom _) r P s (fun _ => 0) 0).1 ρ
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact (this.1.congr_left.trans this.2.congr_right)

theorem noWrap_holds : NoWrap := fun r P s h hP w => by
  have small (ρ) : |left r P s ρ| + |right r P s ρ| < prime :=
    (sides_small h hP w ρ).trans_lt (by decide +kernel)
  refine ⟨small, (holdsMod_iff r P s).trans (forall_congr' fun ρ => ⟨fun d => ?_, fun e => by rw [e, sub_self]; exact dvd_zero _⟩)⟩
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d ((abs_sub _ _).trans_lt (small ρ)))

end Pingo.Relation
