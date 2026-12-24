import Ogive.Proof.Rows.CheckLists
/-! # The figures of each line, from its table -/
set_option exponentiation.threshold 1000
noncomputable section
namespace Ogive.Ints
open Common Real
open Common.Smoothing (force_eq)
open scoped ENNReal
open Three (Line)

theorem weight_eq (ρ : Row) (h : ℕ) (n : ℤ) : ρ.weight h n = 1 + ∑' m, (ρ.normalCount h m).toReal * surplus ρ.ϱ (n + m) := rfl
theorem one_le_weight (ρ : Row) (h : ℕ) (n : ℤ) : 1 ≤ ρ.weight h n :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
theorem surplus_le {r : ℝ} (h : 0 < r) (n : ℤ) : surplus r (0 + n) ≤ 1 * (1 + r ^ n) := by
  have := zpow_pos h n
  rw [zero_add]; exact max_le (by linarith) (by linarith)
theorem pass_ge (ρ : Row) (h : ℕ) {R T : ℕ} (hR : ρ.ϱ⁻¹ ≤ R / 2 ^ 64) :
    (2 ^ 64) ^ T * ((768000 - h * ρ.level : ℕ) : ℝ) ^ 256 ≤ ρ.pass h T * (R ^ T * 768000 ^ 256) := by
  have h0 := ratio_pos ρ
  have a : (2 : ℝ) ^ 64 ≤ ρ.ϱ * R := by rwa [inv_eq_one_div, div_le_div_iff₀ h0 (by positivity), one_mul, mul_comm] at hR
  have b := le_exp_neg (h * ρ.level)
  rw [div_pow, div_le_iff₀ (by positivity), show (((h * ρ.level : ℕ) : ℝ) / 3000) = h * ρ.Λ / 3 by rw [Row.Λ]; push_cast; ring] at b
  rw [Row.pass, zpow_natCast, mul_mul_mul_comm, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) a T) b (by positivity) (by positivity)
theorem rate_ge (ρ : Row) (h : ℕ) {R T W u : ℕ} (hR : ρ.ϱ⁻¹ ≤ R / 2 ^ 64) (hW : ρ.weight h T ≤ W / 2 ^ u)
    (c : 8 * W * (R ^ T * 768000 ^ 256) ≤ 1000 * 2 ^ u * ((2 ^ 64) ^ T * (768000 - h * ρ.level) ^ 256)) : 0.008 ≤ ρ.rate h T := by
  have c' : (8 : ℝ) * W * (R ^ T * 768000 ^ 256) ≤ 1000 * 2 ^ u * ((2 ^ 64) ^ T * ((768000 - h * ρ.level : ℕ) : ℝ) ^ 256) := by exact_mod_cast c
  have R0 : (0 : ℝ) < R := by
    have := (inv_pos.2 (ratio_pos ρ)).trans_le hR
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  have p : (0 : ℝ) < R ^ T * 768000 ^ 256 := by positivity
  have d := c'.trans (mul_le_mul_of_nonneg_left (pass_ge ρ h hR) (by positivity))
  rw [← mul_assoc (1000 * 2 ^ u : ℝ), mul_le_mul_iff_left₀ p] at d
  rw [le_div_iff₀ (by positivity)] at hW
  rw [Row.rate, le_div_iff₀ (one_pos.trans_le (one_le_weight ρ h T))]
  have q : (0 : ℝ) < 2 ^ u := by positivity
  exact le_of_mul_le_mul_right (by nlinarith) q

section
variable {ρ : Row} {R A : ℕ} {one two three under : List ℕ} (L : Lists ρ (-A) one two three under) (hR : ρ.ϱ⁻¹ ≤ R / 2 ^ 64)
include L hR
theorem weight_one_le {i : ℕ} {n : ℤ} (h : i - (2 * A : ℕ) ≤ n) : ρ.weight 1 n ≤ wtOne R A one i / 2 ^ 344 := by
  have h0 := ratio_pos ρ; have h1 := ratio_le ρ
  have a := (le_max_left _ _).trans ((surplus_anti h0 h1 h).trans (surplus_le_lack h0 h1 hR (2 * A) i))
  have b := L.one.tsum_le (F := fun m => surplus ρ.ϱ (n + m)) (g := lack R (3 * A)) (i := i) (c := 1 / 2 ^ 64)
    (C := 1 + lack R (2 * A) i / 2 ^ 64) (by positivity) (by positivity) (by positivity) (by positivity) (fun _ => le_max_right _ _)
    (fun m => by
      have := zpow_pos h0 n; have := zpow_pos h0 m
      exact max_le (by rw [zpow_add₀ h0.ne']; nlinarith) (by positivity))
    fun j => (surplus_anti h0 h1 (by push_cast at h ⊢; omega)).trans ((surplus_le_lack h0 h1 hR (3 * A) (i + j)).trans_eq (by ring))
  rw [weight_eq, wtOne]; push_cast; linarith
theorem three_le : mean (ρ.normalCount 3) (fun m => .ofReal (surplus ρ.ϱ (0 + m))) ≤
    .ofReal (1 / 2 ^ 840 * (1 / 2 ^ 64 * dotN (lack R (3 * A)) three 0 0) + 1 / 2 ^ 220 * 1) :=
  L.three.mean_le (F := fun m => surplus ρ.ϱ (0 + m)) (by positivity) (by positivity) (by positivity) zero_le_one (surplus_le (ratio_pos ρ))
    fun j => (surplus_anti (ratio_pos ρ) (ratio_le ρ) (by push_cast; omega)).trans
      ((surplus_le_lack (ratio_pos ρ) (ratio_le ρ) hR (3 * A) (0 + j)).trans_eq (by ring))
theorem weight_three_le : ρ.weight 3 0 ≤ wtThree R A three / 2 ^ 904 := by
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) (three_le L hR)
  rw [weight_eq, tsum_eq (F := fun m => surplus ρ.ϱ (0 + m)) _ fun _ => le_max_right _ _, wtThree]; push_cast; linarith
theorem le_omega {α : ℕ} (cut : ℤ) (c : 1000 * 2 ^ ρ.g * 2 ^ 770 < α * 693 * dotN (fun i => 3 * A - i) under 0 0) :
    1 / 2 ^ 70 < ρ.omega α cut := by
  have c' : (1000 : ℝ) * 2 ^ ρ.g * 2 ^ 770 < α * 693 * dotN (fun i => 3 * A - i) under 0 0 := by exact_mod_cast c
  have u : 0.693 / 2 ^ ρ.g ≤ ρ.u₁ := div_le_div_of_nonneg_right (by linarith [log_two_gt_d9]) (by positivity)
  have b := L.under.le_tsum (F := fun m => surplus ρ.ϱ (0 + m)) (g := fun i => 3 * A - i) (i := 0) (c := 0.693 / 2 ^ ρ.g) (by positivity)
    (by positivity) (fun _ => le_max_right _ _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (three_le L hR))
    fun j => (le_surplus u (3 * A) (0 + j)).trans_eq (by rw [Row.ϱ]; congr 1; push_cast; ring)
  refine lt_max_of_lt_right ?_
  rw [rpow_natCast, weight_eq]
  generalize (∑' m, (ρ.normalCount 3 m).toReal * surplus ρ.ϱ (0 + m)) = S at b ⊢
  generalize (dotN (fun i => 3 * A - i) under 0 0 : ℝ) = N at b c'
  have g0 : (0 : ℝ) < 2 ^ ρ.g := by positivity
  have d : 1 / 2 ^ 70 < α * (1 / 2 ^ 840 * (0.693 / 2 ^ ρ.g * N)) := by
    rw [show α * (1 / 2 ^ 840 * (0.693 / 2 ^ ρ.g * N)) = α * 693 * N / (1000 * 2 ^ ρ.g * 2 ^ 840) by field_simp; ring,
      lt_div_iff₀ (by positivity)]
    linarith
  have N0 : 0 < N := pos_of_mul_pos_right (lt_trans (by positivity) c') (by positivity)
  have := one_add_mul_le_pow (a := S) (by linarith [show 0 ≤ 1 / 2 ^ 840 * (0.693 / 2 ^ ρ.g * N) by positivity]) α
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) α)]
theorem power_le {i α : ℕ} {n : ℤ} (h : i - (2 * A : ℕ) ≤ n) : ρ.weight 1 n ^ α - 1 ≤ powUp 344 (wtOne R A one i) α / 2 ^ 344 :=
  le_powUp (zero_le_one.trans (one_le_weight ρ 1 n)) (weight_one_le L hR h)
theorem power_lt {i α : ℕ} {n : ℤ} (h : i - (2 * A : ℕ) ≤ n) (c : powUp 344 (wtOne R A one i) α < 2 ^ 474) : ρ.weight 1 n ^ α - 1 < 2 ^ 130 := by
  have c' : (powUp 344 (wtOne R A one i) α : ℝ) < 2 ^ 474 := by exact_mod_cast c
  have := power_le L hR (α := α) h
  linarith
theorem omega_le {i α Ω : ℕ} {cut : ℤ} (h : i - (2 * A : ℕ) = cut) (c : powUp 344 (wtOne R A one i) α < 2 ^ 474)
    (c2 : dotN (fun j => if i ≤ j then powUp 344 (wtOne R A one j) α else 0) two 0 0 + 2 ^ 814 ≤ Ω * 2 ^ 828)
    (c3 : powUp 904 (wtThree R A three) α ≤ Ω * 2 ^ 828) : ρ.omega α cut ≤ Ω / 2 ^ 76 := by
  have c2' : (dotN (fun j => if i ≤ j then powUp 344 (wtOne R A one j) α else 0) two 0 0 : ℝ) + 2 ^ 814 ≤ Ω * 2 ^ 828 := by exact_mod_cast c2
  have c3' : (powUp 904 (wtThree R A three) α : ℝ) ≤ Ω * 2 ^ 828 := by exact_mod_cast c3
  simp only [Row.omega, rpow_natCast]
  refine max_le ?_ ?_
  · have := L.two.tsum_le (F := fun n => if cut ≤ n then ρ.weight 1 n ^ α - 1 else 0)
      (g := fun j => if i ≤ j then powUp 344 (wtOne R A one j) α else 0) (i := 0) (c := 1 / 2 ^ 344) (C := 2 ^ 130)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun n => by split_ifs; exacts [sub_nonneg.2 (one_le_pow₀ (one_le_weight ρ 1 n)), le_rfl])
      (fun n => by
        have := zpow_pos (ratio_pos ρ) n
        split_ifs with k
        · have := power_lt L hR (h.trans_le k) c
          exact this.le.trans (le_mul_of_one_le_right (by positivity) (by linarith))
        · positivity)
      fun j => by
        rw [zero_add]
        split_ifs with k k'
        · exact (power_le L hR (i := j) (by push_cast; omega)).trans_eq (by ring)
        · push_cast at h; omega
        · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
        · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    linarith
  · have := le_powUp (k := α) (zero_le_one.trans (one_le_weight ρ 3 0)) (weight_three_le L hR)
    linarith
end
theorem figures {r : Line} {t : Table} (T : Tabled r.ρ t) (c : check r t = true) : Figures r t.omega := by
  simp only [check, force_eq, forceL_eq, shapeOk, tailsOk, omegaOk, ratesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c
  generalize t.first.natAbs = A, root r.ρ.g = R at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨first, wide⟩, e⟩, hR⟩, cut⟩, top⟩, size⟩, ⟨⟨t1, t2⟩, t3⟩, t4⟩, ⟨⟨o1, o2⟩, o3⟩, o4⟩, r1, r3⟩ := c
  have hR := inv_ratio_le r.ρ hR
  have L := lists T first wide e hR size
  have h0 := ratio_pos r.ρ
  have L' := first ▸ L
  obtain ⟨top, htop⟩ := Int.eq_ofNat_of_zero_le top
  refine ⟨⟨L.three.tail h0 (by norm_num) _ t1, L.three.tail h0 (by norm_num) _ t2⟩, ⟨L.two.tail h0 (by norm_num) _ t3, L.two.tail h0 (by norm_num) _ t4⟩,
    ⟨?_, le_omega L' hR _ o4⟩, ⟨?_, rate_ge r.ρ 3 (T := 0) hR (weight_three_le L' hR) (by simpa only [pow_zero, one_mul] using r3)⟩,
    omega_le L' hR (by push_cast; omega) o1 o2 o3⟩
  · rw [rpow_natCast]; exact power_lt L' hR (by push_cast; omega) o1
  · rw [htop] at r1 ⊢
    exact rate_ge r.ρ 1 hR (weight_one_le L' hR (by push_cast; omega)) r1
theorem toFigures : ToFigures := fun T x m => figures (T x m) (List.all_eq_true.1 checked x m)
end Ogive.Ints
