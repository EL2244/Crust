import Pingo.Statement.Numbers
import Pingo.Witness.Proper

/-! # Pingo: with no corrupt party, the lack and the tail are small

With no cheater the extreme totals are zero, and a Chernoff bound on the honest total gives `Z ≤ 1 + 2⁻⁴⁸` and `t ≤ 2⁻²⁰⁰` on each row,
for all strings under twist. So the premises on `Z` and `t` can be met at small sizes. The factor `R` is another matter: with a
constant `κ` only deals near zero pass, so `R` is huge for this dealer, and the bound says nothing there. How often a key passes under
the rule of the specification is measured in section 6 of `proofs/pingo-keys.md` and is not shown here. -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Real MeasureTheory ProbabilityTheory
open Common Pingo.Coin Scores Scores.Proof JointTest.Proof
open Relation hiding delta_pos dev_nonneg
open scoped ENNReal

theorem mgf_pi1 (B s : ℝ) : mean (pi1 B) (fun n => .ofReal (exp (s * (delta * n)))) ≤
    .ofReal (exp (|s| * (1.001 * delta) + s * (s - 1) * B ^ 2 / 2)) := by
  have i := integrable_exp_mul_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal) s
  have v := congrFun (mgf_id_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal)) s
  simp only [mgf, id, Real.coe_toNNReal _ (sq_nonneg B)] at v
  rw [pi1, mean_mix _ measurable_scoreLaw, exp_add, ENNReal.ofReal_mul (exp_nonneg _),
    show s * (s - 1) * B ^ 2 / 2 = -B ^ 2 / 2 * s + B ^ 2 * s ^ 2 / 2 by ring, ← v,
    ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => mean_le _ fun n hn => ?_
  rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have := (le_abs_self _).trans ((abs_mul s (delta * n - θ)).trans_le
    (mul_le_mul_of_nonneg_left ((rounding θ).2.1 n hn).le (abs_nonneg s)))
  linarith
/-- A Chernoff bound on the honest total. -/
theorem chernoff (H : Type) [Fintype H] (B s x : ℝ) {φ : ℤ → ℝ≥0∞} (h : ∀ n, φ n ≤ .ofReal (exp (s * (delta * n) - x))) {y : ℝ}
    (le : Fintype.card H * (|s| * (1.001 * delta) + s * (s - 1) * B ^ 2 / 2) - x ≤ y) : mean (honestTotal H B) φ ≤ .ofReal (exp y) := by
  refine (mean_mono _ fun n _ => h n).trans ?_
  simp only [sub_eq_neg_add, exp_add, ENNReal.ofReal_mul (exp_nonneg _), mean_mul]
  rw [honestTotal, mean_map]
  simp only [Int.cast_sum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [mean_indep_prod (fun _ => pi1 B) fun _ n => .ofReal (exp (s * (delta * n)))]
  refine (mul_le_mul_right (prod_le_prod' fun _ _ => mgf_pi1 B s) _).trans ?_
  rw [prod_const, card_univ, ← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))

/-- The order of the moment for the lack, near `Λ/(T' B²)`. -/
def order (ρ : Row) : ℕ := ρ.v0 * 2 ^ 28 * 369 / (ρ.active * ρ.Bt ^ 2)
/-- The exponent of the moment of order `s` or `-s`, at the upper bound on `δ`. -/
def spent (ρ : Row) (s : ℚ) : ℚ := ρ.active * (s * (1.001 * 0.0027077) + s * (s + 1) * (ρ.Bt * 0.0027077 / 2 ^ 14) ^ 2 / 2)
theorem sizes : ∀ ρ ∈ rows, 1 ≤ order ρ ∧ ρ.v1 ≤ 256 * ρ.nE ∧ spent ρ (order ρ) + 36 ≤ order ρ * (ρ.v0 * 0.0027076) ∧
    spent ρ (order ρ) + 36 ≤ order ρ * ((256 * ρ.nE - ρ.v1) * 0.0027076) ∧ spent ρ 40 + 141 ≤ 292 := by decide +kernel
theorem spent_ge (ρ : Row) (m : ℕ) {s : ℝ} (hs : |s| = m) :
    ρ.active * (|s| * (1.001 * delta) + s * (s - 1) * dev ρ ^ 2 / 2) ≤ spent ρ m := by
  have a := delta_pos; have b := delta_mem.2
  have d : dev ρ ≤ ρ.Bt * 0.0027077 / 2 ^ 14 := by
    rw [dev, varpi, div_div_eq_mul_div]; gcongr
  have e : s * (s - 1) ≤ m * (m + 1) := by rw [← hs]; nlinarith [abs_mul_abs_self s, neg_abs_le s]
  have := dev_nonneg ρ
  rw [spent, hs]; push_cast
  gcongr
theorem exp_le_half {x : ℝ} {n : ℕ} (h : 0.7 * n ≤ x) : exp (-x) ≤ 1 / 2 ^ n := by
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity), ← exp_log two_pos, ← exp_nat_mul, exp_le_exp]
  nlinarith [log_two_lt_d9, n.cast_nonneg (α := ℝ)]

/-- On each row and for all strings, the lack has a mean mass of at most `2⁻⁴⁸` and the tail a chance of at most `2⁻²⁰⁰`, if no party
is corrupt. -/
theorem small_met {Γ : Family} (row : Γ.row ∈ rows) : Lacks Γ ∅ (1 + 1 / 2 ^ 48) ∧ Tails Γ ∅ (1 / 2 ^ 200) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := sizes _ row
  have a := delta_pos; have b := delta_mem.1
  have size (A : Team Γ) : (Fintype.card ↥(A.1 \ ∅) : ℝ) = Γ.row.active := by rw [Fintype.card_coe, sdiff_empty, A.2]
  replace s1 : (1 : ℝ) ≤ order Γ.row := by exact_mod_cast s1
  replace s2 : (Γ.row.v1 : ℝ) ≤ 256 * Γ.row.nE := by exact_mod_cast s2
  replace s3 := (Rat.cast_le (K := ℝ)).2 s3; replace s4 := (Rat.cast_le (K := ℝ)).2 s4; replace s5 := (Rat.cast_le (K := ℝ)).2 s5
  push_cast at s3 s4 s5
  refine ⟨fun A e c _ => mean_le _ fun ω _ => ?_, fun A e c _ => mean_le _ fun ω _ => ?_⟩
  · have o : Open ∅ A e ω c := by simp [Open]
    simp only [lackAt, if_pos o, top, bottom, inter_empty, sum_empty, add_sub_cancel_left]
    have up : Γ.row.deltaPlus (honest ∅ A) 0 ≤ .ofReal (exp (-36)) := by
      refine chernoff _ _ (order Γ.row) (order Γ.row * (delta * Γ.row.v0)) (fun n => ?_) ?_
      · rw [Coin.Proof.rho_eq_exp, ← rpow_intCast, ← exp_mul, ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)]
        push_cast
        rcases le_total (delta * n) (delta * Γ.row.v0) with h | h
        · exact (sub_nonpos.2 (exp_le_one_iff.2 (by linarith))).trans (exp_nonneg _)
        · exact (sub_le_self _ zero_le_one).trans (exp_le_exp.2 (by nlinarith))
      · have := spent_ge Γ.row (order Γ.row) (s := order Γ.row) (Nat.abs_cast _)
        rw [size]
        nlinarith [mul_le_mul_of_nonneg_left b.le (by positivity : (0 : ℝ) ≤ order Γ.row * Γ.row.v0)]
    have down : Γ.row.deltaMinus (honest ∅ A) 0 ≤ .ofReal (exp (-36)) := by
      refine chernoff _ _ (-order Γ.row) (order Γ.row * (delta * (256 * Γ.row.nE - Γ.row.v1))) (fun n => ?_) ?_
      · have : (2⁻¹ : ℝ) ^ Γ.row.nE = exp (-delta * (256 * Γ.row.nE)) := by
          rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← exp_nat_mul, log_inv, delta]; congr 1; ring
        rw [Coin.Proof.rho_eq_exp, ← rpow_intCast, ← exp_mul, ENNReal.ofReal_le_ofReal_iff (exp_nonneg _), this]
        push_cast
        rcases le_total (delta * (Γ.row.v1 - n)) (delta * (256 * Γ.row.nE)) with h | h
        · exact (sub_nonpos.2 (exp_le_exp.2 (by linarith))).trans (exp_nonneg _)
        · have : 0 ≤ delta * (256 * Γ.row.nE) := by positivity
          exact (sub_le_self _ (exp_nonneg _)).trans (exp_le_exp.2 (by nlinarith))
      · have := spent_ge Γ.row (order Γ.row) (s := -order Γ.row) (by rw [abs_neg, Nat.abs_cast])
        rw [size]
        nlinarith [mul_le_mul_of_nonneg_left b.le (mul_nonneg (zero_le_one.trans s1) (sub_nonneg.2 s2))]
    have e1 : eps ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
    have e0 : 0 ≤ eps := rpow_nonneg zero_le_two _
    refine (lack_le _ _ le_rfl le_rfl).trans ((mul_le_mul_right (add_le_add up down) _).trans ?_)
    rw [← ENNReal.ofReal_add (exp_nonneg _) (exp_nonneg _), ← ENNReal.ofReal_mul (by linarith)]
    have := exp_le_half (x := 36) (n := 50) (by norm_num)
    exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_nonneg (-36)])
  · have one (s : ℝ) (hs : |s| = (40 : ℕ)) : mean (honest ∅ A) (fun n => .ofReal (exp (s * (delta * n) - 292))) ≤ .ofReal (exp (-141)) :=
      chernoff _ _ s 292 (fun _ => le_rfl) (by have := spent_ge Γ.row 40 hs; rw [size]; push_cast at this; linarith)
    refine (mean_mono _ fun n _ => ?_).trans (((mean_add _ _ _).trans_le
      (add_le_add (one 40 (by norm_num)) (one (-40) (by norm_num)))).trans ?_)
    · rw [ind]; split_ifs with h
      swap; · exact zero_le
      simp only [top, bottom, inter_empty, sum_empty, add_zero, and_self, not_le, Int.cast_abs] at h
      rcases abs_cases (n : ℝ) with k | k <;> rw [k.1] at h
      · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith [h.2])))
      · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith [h.2])))
    · rw [← ENNReal.ofReal_add (exp_nonneg _) (exp_nonneg _)]
      have := exp_le_half (x := 141) (n := 201) (by norm_num)
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On each row, with no corrupt party and `2⁴⁵` attempts, the premises of `ForgeryInNumbers` hold together for the dealer of stock
pieces. -/
theorem numbers_met {ρ : Row} {x} (line : (ρ, x) ∈ Bound.lines) (m : Bytes) :
    let K := allSets ρ.N ρ.f flat
    let Γ := design ρ (few_signers (List.of_mem_zip line).1) still Unit ((given K.deal (AllPass ρ)).map Prod.swap)
    let N : Budget := ⟨2 ^ 128, 2 ^ 80, 2 ^ 62, 2 ^ 77, 2 ^ 45, 2 ^ 64, 2 ^ 64⟩
    Γ.Proper ∅ (ownParts Γ ∅ ()) (given K.deal (AllPass ρ)) ∧ (∃ R, (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1) ∧
    N.Holds (after (Γ := Γ) univ [] m) ∧ Lacks Γ ∅ (1 + 1 / 2 ^ 48) ∧ Tails Γ ∅ (1 / 2 ^ 200) ∧
    N.OnLine (ρ, x) (1 + 1 / 2 ^ 48) (1 / 2 ^ 200) := by
  intro K Γ N
  have row := (List.of_mem_zip line).1
  obtain ⟨_, R, _, _, -, -, -, -, -, -, rate, -, -, -, -, proper⟩ := premises_met row (C := ∅) (Nat.zero_le _)
  have size := Coin.Proof.rowSizes.2 ρ row
  have s1 := size.corrupt; have s2 := size.active
  have lack : (127 : ℝ) ≤ x.lack3 := by exact_mod_cast (show ∀ x ∈ Bound.lines, 127 ≤ x.2.lack3 by decide) _ line
  refine ⟨proper, ⟨R, rate⟩, fun v => ?_, (small_met (Γ := Γ) row).1, (small_met (Γ := Γ) row).2, le_rfl, le_rfl, le_rfl, by decide,
    Nat.le_mul_of_pos_left _ (by dsimp only; omega), Nat.le_mul_of_pos_left _ (by dsimp only; omega),
    Nat.le_mul_of_pos_left _ (by dsimp only; omega), ⟨by norm_num, by simp only [N]; push_cast; linarith⟩, by positivity, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by simp [Threshold.Move.isOracle, naming, N], fun _ =>
      ⟨by simp [Threshold.Move.isOracle, naming, N], fun _ => ⟨by simp [Threshold.Move.isOracle, naming, N], fun _ => trivial⟩⟩⟩
  · have f : (1 : ℝ) ≤ ρ.f := by exact_mod_cast s1.1
    have : (2 : ℝ) ^ (-200 : ℝ) ≤ 2 ^ (-169.9 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [rpow_neg zero_le_two 200, ← one_div, show (200 : ℝ) = (200 : ℕ) by norm_num, rpow_natCast] at this
    exact le_add_of_nonneg_of_le (by positivity) (this.trans (le_mul_of_one_le_left (by positivity) f))
end Pingo.Witness
