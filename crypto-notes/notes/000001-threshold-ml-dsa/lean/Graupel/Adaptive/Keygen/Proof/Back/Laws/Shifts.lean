import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Keygen.Whole.Proof.Laws.Shifts
import Graupel.Keygen.Whole.Proof.Laws.Moves
import Graupel.Keygen.Whole.Proof.Laws.TieCut
/-! # The way back: the centres move to those of a true run on dummy values -/
noncomputable section
namespace Graupel.Keygen.Whole.Turn
open Classical Finset Function Common Common.Gauss Matrix Shift
open Graupel.Adaptive.Keygen.Back (digitsOn)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable {P : Public} {x δ : Place → ℤ} {Γ : Gamma}

/-! ## Sizes of the moves -/
variable (x) in
/-- Γ is near w a, with a little more room than on the draws of the sampler. -/
def Nearly (Γ : Gamma) : Prop := ∀ k, |2 ^ 24 * Γ k - weight k * x (.auto k)| ≤ 63 * 2 ^ 24
theorem Nearly.split (h : Nearly x Γ) : ∃ Γ₀ e : Gamma, Rounds x Γ₀ ∧ (∀ k, |e k| ≤ 2) ∧ Γ = Γ₀ + e := by
  have one (k) : ∃ e : ℤ, |2 ^ 24 * (Γ k - e) - weight k * x (.auto k)| ≤ 61 * 2 ^ 24 ∧ |e| ≤ 2 := by
    have := abs_le.1 (h k)
    generalize weight k * x (.auto k) = a at *
    simp only [abs_le]
    by_cases c : 0 ≤ 2 ^ 24 * Γ k - a
    exacts [⟨2, by omega⟩, ⟨-2, by omega⟩]
  choose e he using one
  exact ⟨Γ - e, e, fun k => (he k).1, fun k => (he k).2, (sub_add_cancel ..).symm⟩
theorem sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 1.001 * a ^ 2 + 1001 * b ^ 2 := by nlinarith [sq_nonneg (a - 1000 * b)]
theorem sums_move (h : Bounded x) (hΓ : Nearly x Γ) :
    ∑ d, ((sumAt P d : ℝ) - (sumOn P x Γ d + digitsOn P δ d : ℤ)) ^ 2 ≤ 2143 * 10 ^ 15 := by
  obtain ⟨Γ₀, e, near, small, rfl⟩ := hΓ.split
  have main : ∑ d, ((sumOn P x Γ₀ d : ℝ) - sumAt P d) ^ 2 ≤ 2140 * 10 ^ 15 := by exact_mod_cast moves P x _ h near
  have one (d : Digit) : ((sumAt P d : ℝ) - (sumOn P x (Γ₀ + e) d + digitsOn P δ d : ℤ)) ^ 2 ≤
      1.001 * ((sumOn P x Γ₀ d : ℝ) - sumAt P d) ^ 2 + 1001 * 257 ^ 2 := by
    have a : |∑ k, P.digits d (.bare (.gamma k)) * e k| ≤ 256 := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 2 fun k _ => ?_).trans_eq (by simp))
      rw [abs_mul]; exact (mul_le_mul (Checks.digit_abs _ _) (small k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have b : |digitsOn P δ d| ≤ 1 := Checks.digit_abs _ _
    have e' : sumOn P x (Γ₀ + e) d = sumOn P x Γ₀ d + ∑ k, P.digits d (.bare (.gamma k)) * e k := by
      simp only [sumOn, Pi.add_apply, mul_add, sum_add_distrib, add_assoc]
    rw [e']
    generalize ∑ k, P.digits d (.bare (.gamma k)) * e k = u, digitsOn P δ d = v, sumOn P x Γ₀ d = s, sumAt P d = t at a b ⊢
    have c : ((u : ℝ) + v) ^ 2 ≤ 257 ^ 2 := by
      have : (u + v) ^ 2 ≤ 257 ^ 2 := sq_le_sq' (by linarith [abs_le.1 a, abs_le.1 b]) (by linarith [abs_le.1 a, abs_le.1 b])
      exact_mod_cast this
    have := sq_add ((s : ℝ) - t) (u + v)
    rw [show ((t : ℝ) - (s + u + v : ℤ)) ^ 2 = (s - t + (u + v)) ^ 2 by push_cast; ring]
    linarith
  refine (sum_le_sum fun d _ => one d).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Widths.card_digit, nsmul_eq_mul]
  push_cast; linarith
theorem third_far (hP : Narrow P.bits) (h : Bounded x) (hΓ : Nearly x Γ) :
    ∑ r, (thirdOn P x Γ r : ℝ) ^ 2 ≤ 38 ^ 2 * (9561 * 10 ^ 6) := by
  obtain ⟨Γ₀, e, near, small, rfl⟩ := hΓ.split
  have main := third_move hP h near
  have side := hP.2 fun k => e k
  have few : ∑ k, (e k : ℝ) ^ 2 ≤ 512 := by
    refine (sum_le_card_nsmul _ _ 4 fun k _ => ?_).trans_eq (by norm_num)
    have : |(e k : ℝ)| ≤ 2 := by exact_mod_cast small k
    nlinarith [abs_le.1 this]
  have one (r) : (thirdOn P x (Γ₀ + e) r : ℝ) = thirdOn P x Γ₀ r + ∑ k : Fin 128, entry P.bits r k * (e k : ℝ) := by
    simp only [thirdOn, Pi.add_apply, add_sub_right_comm (Γ₀ _), mul_add, sum_add_distrib]
    push_cast; ring
  simp only [one]
  refine (sum_le_sum fun r _ => sq_add ..).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith
theorem opened_far (h : Bounded x) (off : ∀ p, (∀ i, p ≠ .s2 i) → δ p = 0) (size : ∀ p, 2 * |δ p| ≤ q) :
    ∑ p, (((x + δ) p : ℤ) : ℝ) ^ 2 ≤ 552 * 10 ^ 14 := by
  have e : ∑ i, (δ (.s2 i) : ℝ) ^ 2 = ∑ p, (δ p : ℝ) ^ 2 :=
    Fintype.sum_of_injective Place.s2 (fun _ _ => Place.s2.inj) _ _
      (fun p hp => by rw [off p fun i c => hp ⟨i, c.symm⟩]; norm_num) fun _ => rfl
  have few : ∑ i, (δ (.s2 i) : ℝ) ^ 2 ≤ 1536 * 4190209 ^ 2 := by
    refine (sum_le_card_nsmul _ _ (4190209 ^ 2) fun i _ => ?_).trans_eq (by norm_num)
    have : 2 * |(δ (.s2 i) : ℝ)| ≤ 8380417 := by exact_mod_cast size (.s2 i)
    exact sq_le_sq' (by linarith [neg_abs_le (δ (.s2 i) : ℝ)]) (by linarith [le_abs_self (δ (.s2 i) : ℝ)])
  have one (p) : (((x + δ) p : ℤ) : ℝ) ^ 2 ≤ 2 * (x p : ℝ) ^ 2 + 2 * (δ p : ℝ) ^ 2 := by
    rw [Pi.add_apply, Int.cast_add]; nlinarith [sq_nonneg ((x p : ℝ) - δ p)]
  refine (sum_le_sum fun p _ => one p).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← e]
  linarith [opened_sq h]

/-! ## The tail of the rounding -/
theorem far {a u : ℝ} (near : |u - a| ≤ 1.02) :
    mean (gauss gammaWidth u) (fun z => ind (¬ |z - a| ≤ 63)) ≤ .ofReal (2 * Real.exp (-106)) := by
  have g := Widths.gammaWidth_mem
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss gammaWidth u) (fun z => ind (61.98 ≤ e * (z - u))) ≤ .ofReal (Real.exp (-106)) := by
    refine (chernoff _ (fun z : ℤ => e * (z - u)) (l := 3.43) (K := 106.4) (by norm_num) ?_).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by norm_num)))
    simp only [← mul_assoc]
    refine (mgf_le_centre one_le_two (by linarith) u _).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_right (Tie.ratio_le Tie.delta_two (by norm_num)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, mul_pow, he]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun z _ h => ?_) ((mean_ind_or_le ..).trans
    (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  have := abs_le.1 near
  rcases lt_abs.1 (not_le.1 h) with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)
theorem centre_near (h : Bounded x) (o : Place → ℤ) {coin : Fin 128 → ℤ}
    (hc : coin ∈ (indep fun _ : Fin 128 => roundCoin 54).support) (k) : |bar x k + offset o coin k - aim x k| ≤ 1.02 := by
  have a : (2 ^ 24 * (bar x k - aim x k)) ^ 2 ≤ 58 * 10 ^ 9 :=
    (single_le_sum (f := fun k => (2 ^ 24 * (bar x k - aim x k)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans (gap_sq h)
  have a' := abs_le.1 (abs_le_of_sq_le_sq (b := 250000) (a.trans (by norm_num)) (by norm_num))
  have b : -2 ^ 53 ≤ coin k ∧ coin k ≤ 2 ^ 53 := by
    rw [PMF.mem_support_iff, indep_apply, prod_ne_zero_iff] at hc
    obtain ⟨i, -, e⟩ := (PMF.mem_support_map_iff ..).1 (hc k (mem_univ k))
    have := i.2
    omega
  have c : -2 ^ 23 ≤ 2 ^ 24 * nearGamma (autoOf o) k - weight k * o (.auto k) ∧
      2 ^ 24 * nearGamma (autoOf o) k - weight k * o (.auto k) ≤ 2 ^ 23 := by
    simp only [nearGamma, autoOf]
    generalize weight k * o (.auto k) = v
    omega
  have b' : (-2 ^ 53 : ℝ) ≤ coin k ∧ (coin k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast b
  have c' : (-2 ^ 23 : ℝ) ≤ 2 ^ 24 * nearGamma (autoOf o) k - (weight k * o (.auto k) : ℤ) ∧
      2 ^ 24 * (nearGamma (autoOf o) k : ℝ) - (weight k * o (.auto k) : ℤ) ≤ 2 ^ 23 := by exact_mod_cast c
  rw [offset, abs_le]
  constructor <;> linarith
theorem tail (h : Bounded x) :
    mean (roundedAt 0 (bar x)) (fun y => ind (¬ Nearly x y.2)) ≤ .ofReal (2 ^ (-140 : ℝ)) := by
  simp only [roundedAt, mean_bind', mean_pure']
  refine (mean_mono _ fun o _ => (mean_mono _ fun coin hc => ?_).trans_eq (mean_const ..)).trans_eq (mean_const ..)
  rw [Tie.indep_each]
  refine le_trans (mean_ind_mono _ (E' := fun Γ => ∃ k ∈ univ, ¬ |Γ k - aim x k| ≤ 63) fun Γ _ n => ?_)
    ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun k _ => (mean_each_coord
      (fun k => gauss gammaWidth (bar x k + offset o coin k)) k fun z => ind (¬ |z - aim x k| ≤ 63)).trans_le
        (far (centre_near h o hc k))).trans ?_))
  · obtain ⟨k, n⟩ := not_forall.1 n
    refine ⟨k, mem_univ k, fun c => n ?_⟩
    have : |2 ^ 24 * (Γ k : ℝ) - (weight k * x (.auto k) : ℤ)| ≤ 63 * 2 ^ 24 := by
      rw [aim, abs_le] at c; rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  · rw [card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have l := Real.log_two_lt_d9
    rw [show (-140 : ℝ) = (8 : ℕ) + -148 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    have : Real.exp (-106) ≤ Real.exp (Real.log 2 * -148) := Real.exp_le_exp.2 (by linarith)
    push_cast; linarith

/-! ## The chain -/
variable (P x δ) in
/-- The draws that follow Γ in a true run on the values x, with the digits on δ added to the digit sums. -/
def dummy (y : (Place → ℤ) × Gamma) : PMF Tuple := do
  let m ← maskedThird P (((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => y.2 k - aim x k) fun d => (sumOn P x y.2 d + digitsOn P δ d : ℤ)
  let z ← indep fun r => gauss thirdWidth (thirdOn P x y.2 r)
  pure { opened := y.1, gamma := y.2, e := m.e, second := m.second, third := z, shown := m.shown, sums := m.sums }
theorem upTo (h : Bounded x) (off : ∀ p, (∀ i, p ≠ .s2 i) → δ p = 0) (size : ∀ p, 2 * |δ p| ≤ q) :
    renyi 640 (roundedAt 0 (bar x)) (roundedAt (fun p => (x + δ) p) (aim x)) ≤ Shift.cost (59 / 10 ^ 7 + (58 / 10 ^ 7 + 1 / 10 ^ 9)) := by
  have w := Widths.wide_sq
  have g := Widths.gammaWidth_sq
  have h1 := at_int (s := wide) (c := 59 / 10 ^ 7) (by rintro e; norm_num [e] at w) 0 (x + δ) (by
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, neg_sq]; linarith [opened_far h off size])
  simp only [Pi.zero_apply, Int.cast_zero] at h1
  refine Shift.step h1 fun o => same fun coin => last (at_real (by linarith [Widths.gammaWidth_mem.1]) (by simp) _ _ ?_)
  have e (k) : (bar x k + offset o coin k - (aim x k + offset o coin k)) ^ 2 = (2 ^ 24 * (bar x k - aim x k)) ^ 2 / 2 ^ 48 := by
    ring
  simp only [e, ← sum_div]
  exact (div_le_div_of_nonneg_right (gap_sq h) (by positivity)).trans (by linarith)
theorem fromThere (hP : Narrow P.bits) (h : Bounded x) (y : (Place → ℤ) × Gamma) (hΓ : Nearly x y.2) :
    renyi 640 (Shift.after P x true y) (dummy P x δ y) ≤ Shift.cost (12 / 10 ^ 7 + 1 / 10 ^ 9 + 2421 / 10 ^ 7 + 120 / 10 ^ 7) := by
  have w := Widths.wide_sq
  have t := Widths.tieWidth_sq
  have z := Widths.thirdWidth_sq
  have s := Widths.restWide_sq
  have h1 := at_real (s := tieWidth) (c := 12 / 10 ^ 7) (by linarith [Widths.tieWidth_mem.1]) (by simp) _ _
    (((sum_congr rfl fun r _ => sub_sq_comm ..).trans_le (tie_move (Γ := y.2) hP h)).trans (by linarith))
  have h2 := at_int (s := √(wide ^ 2 - 2 ^ 68)) (c := 2421 / 10 ^ 7) (by rintro e; rw [e] at s; linarith)
    (sumAt P) (fun d => sumOn P x y.2 d + digitsOn P δ d) (by
      have := sums_move (P := P) (δ := δ) h hΓ
      rw [s]; linarith)
  have h3 := at_int (s := thirdWidth) (c := 120 / 10 ^ 7) (by rintro e; norm_num [e] at z) 0 (thirdOn P x y.2) (by
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, neg_sq]; linarith [third_far hP h hΓ])
  simp only [Pi.zero_apply, Int.cast_zero] at h3
  exact Shift.step (same fun _ => same fun _ => same fun _ => same fun _ => Shift.step h1 fun _ => last h2) fun _ => last h3
/-- The centres move at a Rényi cost of order 640. The law in the middle draws as Game 7 up to Γ, and after it as Game 7 if Γ
is near w a and as the true run if not. -/
theorem shifts (φ : Tuple → ℝ≥0∞) (hP : Narrow P.bits) (h : Bounded x) (off : ∀ p, (∀ i, p ≠ .s2 i) → δ p = 0)
    (size : ∀ p, 2 * |δ p| ≤ q) (h1 : ∀ X, φ X ≤ 1) : mean (staged P x true) φ ≤ .ofReal (2 ^ (-140 : ℝ)) +
      (.ofReal (Real.exp (640 * (2671 / 10 ^ 7))) * mean (roundedAt (fun p => (x + δ) p) (aim x) >>= dummy P x δ) φ) ^ (639 / 640 : ℝ) := by
  let middle := roundedAt 0 (bar x) >>= fun y => if Nearly x y.2 then Shift.after P x true y else dummy P x δ y
  have near : mean (staged P x true) φ ≤ mean middle φ + .ofReal (2 ^ (-140 : ℝ)) := by
    have one := mean_le_add_bad (roundedAt 0 (bar x)) (B := fun y => ¬ Nearly x y.2) (g := fun y => mean (Shift.after P x true y) φ)
      (g' := fun y => mean (if Nearly x y.2 then Shift.after P x true y else dummy P x δ y) φ) (fun y => mean_le_one _ h1)
      fun y _ c => by rw [if_pos (not_not.1 c)]
    exact ((congrArg (mean · φ) staged_new).trans (mean_bind' ..)).trans_le (one.trans (add_le_add (mean_bind' ..).ge (tail h)))
  have apart : renyi 640 middle (roundedAt (fun p => (x + δ) p) (aim x) >>= dummy P x δ) ≤ Shift.cost (2671 / 10 ^ 7) := by
    refine (Shift.step (c' := 12 / 10 ^ 7 + 1 / 10 ^ 9 + 2421 / 10 ^ 7 + 120 / 10 ^ 7) (upTo h off size) fun y => ?_).trans
      (cost_mono (by norm_num))
    split_ifs with hy
    · exact fromThere hP h y hy
    · rw [renyi_self order]; exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by norm_num))
  refine near.trans ((add_comm ..).trans_le (add_le_add_right ((mean_le_renyi order
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top apart) h1).trans ?_) _))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (1 - 640⁻¹ : ℝ) = 639 / 640 by norm_num]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow apart (by norm_num)).trans_eq ?_) _
  rw [Shift.cost, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    ← Real.exp_mul]
  congr 2; ring
end Graupel.Keygen.Whole.Turn
