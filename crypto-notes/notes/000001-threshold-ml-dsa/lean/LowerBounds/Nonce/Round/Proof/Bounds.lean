import LowerBounds.Nonce.Round.Proof.Count
import Common.Tools.GaussVec
import Common.Tools.GaussMass
import Common.Tools.RoundingCount
/-! # The three masses, and the bound on a pass -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
noncomputable section
namespace LowerBounds.Nonce.Round
open Common Common.Gauss LowerBounds.Reductions Classical Finset Real
open scoped ENNReal Nat

theorem A_pos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t := le_trans (by simp) (window ht ∅ (by simp) 0)
theorem A_vals : A 0 ≤ 524288 * 2.00001 ∧ A 0.708 ≤ 524288 * 1.61344 ∧ A 1.08 ≤ 524288 * 1.46397 ∧
    A 1.31 ≤ 524288 * 1.38519 ∧ A 1.479 ≤ 524288 * 1.33291 ∧ A 1.5 ≤ 524288 * 1.32671361 := by
  simp only [A, sum_range_succ, range_zero, sum_empty, Nat.factorial]; norm_num
theorem exp_le {x c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∑ m ∈ range 9, x ^ m / m.factorial + x ^ 9 * (9 + 1) / ((9 : ℕ).factorial * 9) ≤ c) : exp x ≤ c :=
  (exp_bound' h0 h1 (n := 9) (by norm_num)).trans (by exact_mod_cast h)

theorem stock_le (r : ℕ) (o : Vec 5 ℤ) {x c : ℝ} (hx : 1.5 * (1251 / 1250 * r ^ 2 + 1251 * 196 ^ 2) / 524288 ^ 2 ≤ x)
    (hc : exp x ≤ c) : stockMass r o ≤ .ofReal ((c * (1.32671361 / 2)) ^ 1280) := by
  have c0 : 0 ≤ c := (exp_pos _).le.trans hc
  refine (box_sum _ _ o (t := 1.5) (K := (c / 1048576) ^ 1280) (K' := 0) (by norm_num) (by positivity) le_rfl ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rintro y ⟨z, hz, hy⟩ ne
    rw [boxInt_apply] at ne ⊢
    split_ifs at ne ⊢ with b
    · refine ⟨fun i => by have := b i; omega, ?_⟩
      have d := dist_near o hy
      have hz' : (sqDist o z : ℝ) ≤ 1280 * r ^ 2 := by exact_mod_cast hz
      have e : exp (1.5 * sqDist o y / 524288 ^ 2) ≤ c ^ 1280 := by
        refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hc _)
        rw [← exp_nat_mul]; refine exp_le_exp.2 ?_
        rw [div_le_iff₀ (by positivity)] at hx ⊢; push_cast; nlinarith
      rw [add_zero, exp_neg, div_pow, div_mul_eq_mul_div, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num), ← ENNReal.inv_pow, inv_eq_one_div]
      refine (le_of_eq (by norm_num)).trans (ENNReal.div_le_div_right (ENNReal.one_le_ofReal.2
        ((one_le_div (exp_pos _)).2 e)) _)
    · exact absurd rfl ne
  · rw [zero_mul, add_zero, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (A_pos (by norm_num))) ?_ _
    have := mul_le_mul_of_nonneg_left A_vals.2.2.2.2.2 c0
    linarith

theorem stockMass_le : StockMass := fun o => ⟨
  (stock_le _ o (x := 0.32807882) (c := 1.3882984) (by norm_num) (exp_le (by norm_num) (by norm_num) (by
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]; norm_num))).trans
    (pow_small 9214 10000 _ _ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)),
  (stock_le _ o (x := 0.33026343) (c := 1.3913347) (by norm_num) (exp_le (by norm_num) (by norm_num) (by
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]; norm_num))).trans
    (pow_small 922982 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))⟩

theorem miss {r : ℕ} {o y : Vec 5 ℤ} (h : ∃ z, Fits y z ∧ ¬ Inside r o z) :
    (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧ 1280 * ((r ^ 2 - 1251 * 196 ^ 2) * (1250 / 1251)) ≤ (sqDist o y : ℝ) := by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i => ?_, ?_⟩
  · have := size_le_iff.1 h1 i
    have := (natAbs_le_size z i).trans_lt h2
    simp only [Pi.sub_apply] at *; omega
  · have d := dist_near o h1
    have : (1280 * r ^ 2 : ℝ) ≤ sqDist o z := by exact_mod_cast (not_le.1 h3).le
    linarith

/-- The bound for one width, under the tilt `t`. Here `u = γ/s`. -/
theorem gauss_tilt {s : ℝ} (hs : 0 < s) (o : Vec 5 ℤ) {t a : ℝ} (t0 : 0 ≤ t) (ht : t ≤ (524288 / s) ^ 2 / 2)
    (ha : A t ≤ 524288 * a) (h : exp (-(((524288 / s) ^ 2 / 2 - t) * 0.21802)) * (524288 / s) * a ≤ 0.9539 * 2.5066) :
    missMass 245000 o (gaussian s o) ≤ 1 / 2 ^ 87 := by
  have r : 2.5066 ≤ √(2 * π) := le_sqrt_of_sq_le (by have := pi_gt_d6; norm_num at *; linarith)
  set k := exp (-(((524288 / s) ^ 2 / 2 - t) * 0.21802)) / (s * 2.5066) with hk
  refine (box_sum _ _ o (K := k ^ 1280) (K' := 0) t0 (by positivity) le_rfl fun y hy _ => ⟨(miss hy).1, ?_⟩).trans ?_
  · have d := (miss hy).2
    rw [gaussian, each_gauss_apply fun _ => hs.ne', add_zero, hk, div_pow, div_mul_eq_mul_div, ← exp_nat_mul, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (div_le_div₀ (exp_pos _).le (exp_le_exp.2 ?_) (by positivity) ?_)
    · have e : ∑ i, ((y i : ℝ) - o i) ^ 2 / (2 * s ^ 2) = (524288 / s) ^ 2 / 2 * (sqDist o y / 524288 ^ 2) := by
        rw [← sum_div, sqDist]; push_cast; field_simp
      have d' : 1280 * 0.21802 ≤ (sqDist o y : ℝ) / 524288 ^ 2 := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
      rw [e, mul_div_assoc]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left d' (sub_nonneg.2 ht)]
    · rw [show (s * 2.5066) ^ 1280 = ∏ _i : Fin (5 * 256), s * 2.5066 by simp]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [← zero_add (o i : ℝ), theta_add_int]
      exact (mul_le_mul_of_nonneg_left r hs.le).trans (le_theta_zero hs)
  · rw [zero_mul, add_zero, ← mul_pow]
    refine pow_small 9539 10000 _ _ (mul_nonneg (by positivity) (A_pos t0)) (by norm_num) ?_ (by decide +kernel)
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    rw [hk, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h hs.le
    refine le_trans (le_of_eq ?_) (this.trans_eq (by norm_num; ring))
    field_simp

theorem gaussianMass : GaussianMass := fun s o hs => by
  have u0 : 0 < 524288 / s := by positivity
  obtain ⟨a0, a1, a2, a3, a4, -⟩ := A_vals
  have easy : ∀ {t a b : ℝ}, 0 ≤ t → t ≤ (524288 / s) ^ 2 / 2 → A t ≤ 524288 * a → 524288 / s ≤ b → 0 ≤ a →
      b * a ≤ 0.9539 * 2.5066 → missMass 245000 o (gaussian s o) ≤ 1 / 2 ^ 87 := fun t0 ht ha hb a0 h =>
    gauss_tilt hs o t0 ht ha (le_trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left u0.le
      (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sub_nonneg.2 ht) (by norm_num))))).trans hb) a0) h)
  rcases le_total (524288 / s) 1.19 with h1 | h1
  · exact easy le_rfl (by positivity) a0 h1 (by norm_num) (by norm_num)
  rcases le_total (524288 / s) 1.47 with h2 | h2
  · exact easy (by norm_num) (by nlinarith) a1 h2 (by norm_num) (by norm_num)
  rcases le_total (524288 / s) 1.62 with h3 | h3
  · exact easy (by norm_num) (by nlinarith) a2 h3 (by norm_num) (by norm_num)
  rcases le_total (524288 / s) 1.72 with h4 | h4
  · exact easy (by norm_num) (by nlinarith) a3 h4 (by norm_num) (by norm_num)
  refine gauss_tilt hs o (by norm_num) (by nlinarith) a4 ?_
  generalize 524288 / s = u at *
  have e1 : u ≤ 2.1417 * exp (u ^ 2 / 2 * 0.21802 - 1 / 2) := by
    have := add_one_le_exp (u ^ 2 / 2 * 0.21802 - 1 / 2)
    nlinarith [sq_nonneg (u - 2.1417), sq_nonneg u]
  have e2 : exp (-0.1775) ≤ 0.83737 := (exp_neg_le 2 (by norm_num)).trans (by
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]; norm_num)
  have e3 : exp (-((u ^ 2 / 2 - 1.479) * 0.21802)) * exp (u ^ 2 / 2 * 0.21802 - 1 / 2) ≤ 0.83737 := by
    rw [← exp_add]; exact (exp_le_exp.2 (by norm_num; linarith)).trans e2
  nlinarith [mul_le_mul_of_nonneg_left e1 (exp_pos (-((u ^ 2 / 2 - 1.479) * 0.21802))).le]

theorem radialMass : RadialMass := fun o μ h => by
  have π0 := pi_gt_d6
  let T₀ : ℝ := 77220726000000
  let K : ℝ := 640 ! / (π * (199999 / 200000 * T₀)) ^ 640 * exp (1.5 * T₀ / 524288 ^ 2)
  let K' : ℝ := 640 ! / (π * (199999 / 200000 * 10 ^ 14)) ^ 640
  refine (box_sum _ _ o (t := 1.5) (K := K) (K' := K') (by norm_num) (by positivity) (by positivity)
    fun y hy _ => ⟨(miss hy).1, ?_⟩).trans ?_
  · have d : T₀ ≤ sqDist o y := le_trans (by norm_num [T₀]) (miss hy).2
    refine (radial_le h y (le_trans (by norm_num [T₀]) d)).trans (ENNReal.ofReal_le_ofReal ?_)
    generalize (sqDist o y : ℝ) = T at d
    have T0 : 0 < T₀ := by norm_num [T₀]
    rcases le_total T (10 ^ 14) with c | c
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have T1 := T0.trans_le d
      have step : T₀ * exp (1.5 * (T - T₀) / 524288 ^ 2 / 640) ≤ T := by
        have := one_sub_le_exp_neg (1.5 * (T - T₀) / 524288 ^ 2 / 640)
        rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)] at this
        have b : T₀ ≤ T * (1 - 1.5 * (T - T₀) / 524288 ^ 2 / 640) := by nlinarith [mul_le_mul_of_nonneg_left c (sub_nonneg.2 d)]
        nlinarith [mul_le_mul_of_nonneg_right b (exp_pos (1.5 * (T - T₀) / 524288 ^ 2 / 640)).le]
      have pw := pow_le_pow_left₀ (by positivity) step 640
      rw [mul_pow, ← exp_nat_mul] at pw
      simp only [K, mul_pow]
      rw [mul_assoc, ← exp_add, show 1.5 * T₀ / 524288 ^ 2 + -(1.5 * T / 524288 ^ 2) =
        -((640 : ℕ) * (1.5 * (T - T₀) / 524288 ^ 2 / 640)) by push_cast; ring, exp_neg, ← div_eq_mul_inv, div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [mul_assoc, mul_assoc]
      gcongr
    · exact le_add_of_nonneg_of_le (by positivity) (by simp only [K']; gcongr)
  · have e : exp (1.5 * T₀ / 524288 ^ 2) ≤ 1.38987215 ^ 1280 := by
      refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (exp_le (x := 0.32921176) (by norm_num) (by norm_num) (by
        simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]; norm_num)) _)
      rw [← exp_nat_mul]; exact exp_le_exp.2 (by norm_num [T₀])
    have n1 : 640 ! * 966768 ^ 1280 * (2 ^ 84 * 100) ≤ 99 * 242594802055716 ^ 640 := by decide +kernel
    have n2 : 640 ! * 1048576 ^ 1280 * (2 ^ 84 * 100) ≤ 1 * 314100000000000 ^ 640 := by decide +kernel
    have conv : ∀ {U P : ℕ} {x p : ℝ} {w : ℕ}, 0 < P → 640 ! * U ^ 1280 * (2 ^ 84 * 100) ≤ w * P ^ 640 → x ≤ U ^ 1280 → P ≤ p →
        640 ! / p ^ 640 * x ≤ w / (2 ^ 84 * 100) := fun {U P x p w} P0 hn hx hp => by
      have P1 : (0 : ℝ) < P := by exact_mod_cast P0
      have : (640 ! : ℝ) / p ^ 640 * x ≤ 640 ! / P ^ 640 * U ^ 1280 :=
        (mul_le_mul_of_nonneg_left hx (by have := P1.trans_le hp; positivity)).trans (by gcongr)
      refine this.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hn
    have b1 := conv (x := exp (1.5 * T₀ / 524288 ^ 2) * A 1.5 ^ 1280) (p := π * (199999 / 200000 * T₀)) (by norm_num) n1 (by
      refine (mul_le_mul e (pow_le_pow_left₀ (A_pos (by norm_num)) A_vals.2.2.2.2.2 _)
        (pow_nonneg (A_pos (by norm_num)) _) (by positivity)).trans ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num [T₀] at *; linarith)
    have b2 := conv (x := 1048576 ^ 1280) (p := π * (199999 / 200000 * 10 ^ 14)) (by norm_num) n2 (by simp)
      (by norm_num at *; linarith)
    have := pow_small (x := 1 / 2) 1 2 84 84 (by norm_num) two_pos (by norm_num) (by norm_num)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) this
    simp only [K, K', mul_assoc]
    refine (add_le_add b1 b2).trans_eq (by norm_num)

theorem shows_le {View : Type} (X : Attempt View) (r : ℕ) {η : ℝ≥0∞} (h : ∀ v, missMass r (X.offset v) (X.nonce v) ≤ η) :
    X.shows (fun _ _ => True) ≤ X.shows (fun v => Inside r (X.offset v)) + η := by
  simp only [Attempt.shows, chance_eq, mean_bind, mean_map]
  rw [← mean_add_const]
  refine mean_mono _ fun v _ => le_trans ?_ (add_le_add_right ((chance_eq _ _).ge.trans (h v)) _)
  rw [← mean_add]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun x hx => ?_
  by_cases e : ∃ z, x = some z ∧ True
  · obtain ⟨z, rfl, -⟩ := e
    by_cases i : Inside r (X.offset v) z
    · exact (ind_le_one _).trans (le_add_right (ind_pos ⟨z, rfl, i⟩).ge)
    · exact (ind_le_one _).trans (le_add_left (ind_pos ⟨z, X.fits v y z hx, i⟩).ge)
  · exact (ind_neg e).trans_le zero_le

theorem halves (k : ℕ) {B : ℝ≥0∞} (hB : B ≤ 2 ^ 64) (ε : ℝ≥0∞) :
    B * (1 / 2 ^ (k + 1 + 64)) + ε + 1 / 2 ^ (k + 1) ≤ 1 / 2 ^ k + ε := by
  have e : (2 : ℝ≥0∞) ^ 64 * (1 / 2 ^ (k + 1 + 64)) = 1 / 2 ^ (k + 1) := by
    have := ENNReal.mul_div_mul_right (c := 2 ^ 64) 1 (2 ^ (k + 1)) (by simp) (by simp)
    rwa [one_mul, ← pow_add, ← mul_one_div] at this
  rw [add_right_comm]
  refine add_le_add_left ((add_le_add_left ((mul_le_mul_left hB _).trans_eq e) _).trans_eq ?_) _
  have := ENNReal.mul_div_mul_right (c := 2) 1 (2 ^ k) (by simp) (by simp)
  rw [← ENNReal.add_div, one_add_one_eq_two, pow_succ, ← this, one_mul]

theorem roundNonce : RoundNonce := fun _ X _ ε hB => ⟨fun h d =>
  (shows_le X 245000 fun v => by obtain ⟨s, hs, e⟩ := h v; rw [e]; exact gaussianMass s _ hs).trans
    ((add_le_add_left (d _ fun o => (stockMass_le o).1) _).trans (halves 86 hB ε)), fun h d =>
  (shows_le X 245815 fun v => radialMass _ _ (h v)).trans
    ((add_le_add_left (d _ fun o => (stockMass_le o).2) _).trans (halves 83 hB ε))⟩

end LowerBounds.Nonce.Round
