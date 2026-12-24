import Glaze.Proof.CombTableRun
import Glaze.Proof.Comb

/-! # The comb's figures: from the computation to the ripple -/
noncomputable section
namespace Glaze.Proof.Table
open Finset Real

lemma log_two_near : |log 2 - lnTwo / sc| ≤ 1 / 10 ^ 20 := by
  have z : |Real.log 2 - ∑ i ∈ range 70, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)| ≤ 2⁻¹ ^ (70 + 1) / 2⁻¹ := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 70
    have e : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_half, one_div, abs_le] at h
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have s : |∑ i ∈ range 70, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1) - lnTwo / sc| ≤ 5 / 10 ^ 21 := by
    simp only [sum_range_succ, lnTwo, sc]
    norm_num [abs_le]
  rw [abs_le] at z s ⊢
  constructor <;> linarith [z.1, z.2, s.1, s.2]

lemma pi_near : |π - piInt / sc| ≤ 11 / 10 ^ 21 := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  simp only [piInt, sc, abs_le]
  constructor <;> norm_num at a b ⊢ <;> linarith

lemma den_pos : (0 : ℝ) < den := by unfold den; positivity

/-- A product by `n / den`, rounded over the scale. -/
lemma floor_near {n c a : ℕ} (hn : n < den) {x η : ℝ} (h : |x - a / sc| ≤ η) :
    |(near (c * n * a) : ℝ) / sc - c * x * (n / den)| ≤ c * η + 3 / 2 ^ 80 := by
  have d0 := den_pos
  have s0 := sc_pos
  have f := abs_ediv_sub ((c * n * a : ℕ) : ℤ) (D := 2 * den) (by unfold den; norm_num)
  rw [← Int.natCast_div, Int.cast_natCast, Int.cast_natCast] at f
  have q0 : (0 : ℝ) ≤ n / den := by positivity
  have q1 : (n : ℝ) / den ≤ 1 := (div_le_one d0).2 (by exact_mod_cast hn.le)
  unfold near
  generalize c * n * a / (2 * den) = y at f ⊢
  have e : ((2 * y + 1 : ℕ) : ℝ) / sc - c * x * (n / den) =
      (2 * ((y : ℝ) - ((c * n * a : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ)) + 1) / sc - c * (n / den) * (x - a / sc) := by
    push_cast; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos s0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * (n / den))]
  have h0 : |2 * ((y : ℝ) - ((c * n * a : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ)) + 1| ≤ 3 := by
    rw [abs_le] at f ⊢; constructor <;> linarith [f.1, f.2]
  have h1 : |2 * ((y : ℝ) - ((c * n * a : ℕ) : ℝ) / ((2 * den : ℕ) : ℝ)) + 1| / sc ≤ 3 / 2 ^ 80 :=
    div_le_div₀ (by norm_num) h0 (by positivity) (by unfold sc; norm_num)
  have h2 : c * (n / den) * |x - a / sc| ≤ c * 1 * η := by gcongr
  linarith

lemma unit_eq (n : ℕ) : n * unit = log 2 * (n / den) := by unfold unit den; push_cast; ring

lemma entry_range {n : ℕ} (hn : n < den) : 0 ≤ n * unit ∧ n * unit < log 2 := by
  have l := log_two_pos'
  have d0 := den_pos
  rw [unit_eq]
  exact ⟨by positivity, mul_lt_of_lt_one_right l ((div_lt_one d0).2 (by exact_mod_cast hn))⟩

lemma exp_entry_le {n : ℕ} (hn : n < den) : exp (n * unit) ≤ 2 :=
  (exp_le_exp.2 (entry_range hn).2.le).trans_eq (exp_log two_pos)

lemma growth_near {n : ℕ} (hn : n < den) : ‖(growth n : ℂ) / sc - (exp (n * unit) : ℝ)‖ ≤ 1 / 10 ^ 19 := by
  have r := entry_range hn
  have f := floor_near (c := 1) hn log_two_near
  rw [one_mul, Nat.cast_one, one_mul, one_mul, ← unit_eq] at f
  rw [Complex.ofReal_exp]
  refine (ex_near (η := 1 / 10 ^ 20 + 3 / 2 ^ 80) (c := 2) ?_ ?_ (by norm_num) ?_).trans (by norm_num)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.1]; linarith [r.2, log_two_lt_d9]
  · rw [GaussianInt.toComplex_def']
    refine le_trans (le_of_eq ?_) f
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    generalize near (n * lnTwo) = y
    push_cast; ring
  · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_entry_le hn

/-- `e^{-2πix}` at `x = n / den`. -/
def phase (n : ℕ) : ℂ := Complex.exp (-((2 * π * (n / den) : ℝ) : ℂ) * Complex.I)

lemma norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  rw [phase, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma turn_near {n : ℕ} (hn : n < den) : ‖(turn n : ℂ) / sc - phase n‖ ≤ 1 / 10 ^ 19 := by
  have d0 := den_pos
  have f := floor_near (c := 2) hn pi_near
  have q1 : (n : ℝ) / den ≤ 1 := (div_le_one d0).2 (by exact_mod_cast hn.le)
  refine (ex_near (η := 2 * (11 / 10 ^ 21) + 3 / 2 ^ 80) (c := 1) ?_ ?_ (by norm_num) (norm_phase n).le).trans (by norm_num)
  · rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 2 * π * (n / den) ≤ 2 * π * 1 := by gcongr
    linarith [pi_lt_d2]
  · rw [GaussianInt.toComplex_def']
    refine le_trans (le_of_eq ?_) (by exact_mod_cast f)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_neg, ← mul_one ‖_‖, ← Complex.norm_I, ← norm_mul, eq_comm,
      ← norm_neg]
    congr 1
    generalize near (2 * n * piInt) = y
    push_cast
    linear_combination (2 * π * (n / den) - (y : ℂ) / sc) * Complex.I_mul_I

lemma pow_near {e E w W : ℂ} {δ : ℝ} (hδ : δ ≤ 1 / 200) (he : ‖e - E‖ ≤ δ) (hE : ‖E‖ ≤ 2) (hw : ‖w - W‖ ≤ δ) (hW : ‖W‖ = 1) :
    ∀ k : ℕ, k ≤ 64 → ‖e * w ^ k - E * W ^ k‖ ≤ (1 + 3 * k) * δ := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans he
  intro k
  induction k with
  | zero => intro _; simpa using he
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have k64 : (k : ℝ) ≤ 63 := by exact_mod_cast (by omega : k ≤ 63)
    have e1 : e * w ^ (k + 1) - E * W ^ (k + 1) =
        (e * w ^ k - E * W ^ k) * W + (e * w ^ k - E * W ^ k) * (w - W) + E * W ^ k * (w - W) := by ring
    rw [e1]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, hW, one_pow, mul_one]
    have a : ‖e * w ^ k - E * W ^ k‖ ≤ 1 := h.trans (by nlinarith)
    have b : ‖e * w ^ k - E * W ^ k‖ * ‖w - W‖ ≤ 1 * δ := by gcongr
    have c : ‖E‖ * ‖w - W‖ ≤ 2 * δ := by gcongr
    push_cast; linarith

lemma sum_table {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ J : Fin 128, f (combIntegers.getD J 0) = (combIntegers.map f).sum := by
  have h := range_ok.1
  generalize combIntegers = l at h ⊢
  rw [← Fin.sum_univ_fun_getElem l f]
  revert h
  generalize 128 = N
  rintro rfl
  exact sum_congr rfl fun J _ => by simp

lemma entry_lt (J : Fin 128) : combIntegers.getD J 0 < den := by
  have : (J : ℕ) < combIntegers.length := by rw [range_ok.1]; exact J.2
  rw [List.getD_eq_getElem _ _ this]
  exact range_ok.2.2 _ (List.getElem_mem _)

lemma term_eq (n k : ℕ) : Complex.exp (((n * unit : ℝ) : ℂ) * (1 - Complex.I * freq k)) = (exp (n * unit) : ℝ) * phase n ^ k := by
  have l : ((log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast log_two_pos'.ne'
  rw [phase, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, unit_eq, freq]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Int.cast_natCast]
  field_simp
  ring

/-- The sum of `e^{ε_J}`. -/
lemma total_near : |∑ J, exp (combTable J) - 177.445095| ≤ 6 / 10 ^ 6 := by
  have s0 := sc_pos
  have h : |∑ J, exp (combTable J) - ∑ J : Fin 128, ((growth (combIntegers.getD J 0)).re : ℝ) / sc| ≤ 128 * (1 / 10 ^ 19) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 / 10 ^ 19) fun J _ => ?_).trans (by simp))
    have := (Complex.abs_re_le_norm _).trans (growth_near (entry_lt J))
    rw [abs_sub_comm]
    simpa only [Complex.sub_re, Complex.div_natCast_re, Complex.ofReal_re, ← GaussianInt.intCast_re, combTable] using this
  rw [← sum_div, ← Int.cast_sum, sum_table fun n => (growth n).re] at h
  obtain ⟨a, b⟩ := growth_ok
  generalize (combIntegers.map fun n => (growth n).re).sum = y at h a b
  have a' : 177.44509 ≤ (y : ℝ) / sc := by
    rw [le_div_iff₀ s0]
    have : (17744509 : ℝ) * sc ≤ y * 100000 := by exact_mod_cast a
    linarith
  have b' : (y : ℝ) / sc ≤ 177.4451 := by
    rw [div_le_iff₀ s0]
    have : (y : ℝ) * 100000 ≤ 17744510 * sc := by exact_mod_cast b
    linarith
  rw [abs_le] at h ⊢
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]

lemma coeff_le {i : ℕ} (hi : i < 64) : ‖coeff combTable (i + 1)‖ ≤ (bounds.getD i 0 + 47300 : ℝ) / 2 ^ 64 / 177.445 := by
  have s0 := sc_pos
  have sc' : (sc : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have r := run_spec bounds sc _ ((start_eq combIntegers (run bounds sc)).symm.trans run_ok) i (by rw [range_ok.2.1]; exact hi)
  rw [List.map_map, ← sum_table, map_sum] at r
  set n : Fin 128 → ℕ := fun J => combIntegers.getD J 0
  have r' : ‖∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1)‖ ≤ (bounds.getD i 0 : ℝ) / 2 ^ 64 := by
    have : ∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1) =
        (∑ J, (growth (n J) : ℂ) * (turn (n J) : ℂ) ^ (i + 1)) / (sc * sc ^ (i + 1)) := by
      rw [sum_div]; exact sum_congr rfl fun J _ => by rw [div_pow]; field_simp
    rw [this, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa only [Function.comp_def, map_mul, map_pow] using r
  have d : ‖∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1) -
      ∑ J, (exp (n J * unit) : ℝ) * phase (n J) ^ (i + 1)‖ ≤ 128 * (193 / 10 ^ 19) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (193 / 10 ^ 19) fun J _ => ?_).trans (by simp))
    refine (pow_near (by norm_num) (growth_near (entry_lt J)) ?_ (turn_near (entry_lt J)) (norm_phase _) (i + 1)
      (by omega)).trans ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_entry_le (entry_lt J)
    · have : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
      push_cast; linarith
  have num : ‖∑ J, (exp (n J * unit) : ℝ) * phase (n J) ^ (i + 1)‖ ≤ (bounds.getD i 0 + 47300 : ℝ) / 2 ^ 64 := by
    have := norm_sub_norm_le (∑ J, (exp (n J * unit) : ℝ) * phase (n J) ^ (i + 1))
      (∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1))
    rw [norm_sub_rev] at this
    rw [add_div]
    have : (128 : ℝ) * (193 / 10 ^ 19) ≤ 47300 / 2 ^ 64 := by norm_num
    linarith
  have t := (abs_le.1 total_near).1
  have e : coeff combTable (i + 1) = (∑ J, (exp (n J * unit) : ℝ) * phase (n J) ^ (i + 1)) /
      ((∑ J, exp (combTable J) : ℝ) : ℂ) := by
    rw [coeff, Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun J _ => by rw [← term_eq]; simp only [combTable, n, Nat.cast_add, Nat.cast_one]
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  gcongr
  linarith

lemma coeff_le_one (k : ℤ) : ‖coeff combTable k‖ ≤ 1 := by
  have p := tableSum_zero_pos combTable (by norm_num)
  rw [coeff_eq, tableSum_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p, div_le_one p]
  exact norm_tableSum_le _ _

/-- `r`, a bound on `e^{-φ₁² D₀² / 2}`. -/
def rate : ℝ := 1088007951510 / 2 ^ 40

lemma damping_le (i : ℕ) : exp (-freq (i + 1) ^ 2 * 0.016 ^ 2 / 2) ≤ rate ^ ((i + 1) * (i + 1)) := by
  have l := log_two_pos'
  set a : ℝ := (2 * π / log 2) ^ 2 * 0.016 ^ 2 / 2 with ha
  have a0 : 0.0105176512 ≤ a := by
    have : 9.0647201 ≤ 2 * π / log 2 := by
      rw [le_div_iff₀ l]
      have := log_two_near
      simp only [lnTwo, sc, abs_le] at this
      have p := pi_gt_d20
      norm_num at this p ⊢
      linarith [this.2]
    calc (0.0105176512 : ℝ) ≤ 9.0647201 ^ 2 * 0.016 ^ 2 / 2 := by norm_num
      _ ≤ a := by rw [ha]; gcongr
  have r : exp (-a) ≤ rate := by
    have s := Real.sum_le_exp_of_nonneg (x := 0.0105176512) (by norm_num) 5
    have m := exp_le_exp.2 a0
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by unfold rate; positivity)]
    refine le_trans ?_ (s.trans m)
    simp only [sum_range_succ, rate, Nat.factorial]
    norm_num
  calc exp (-freq (i + 1) ^ 2 * 0.016 ^ 2 / 2) = exp (-a) ^ ((i + 1) * (i + 1)) := by
        rw [← exp_nat_mul, ha, freq]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le r _

lemma rate_pow_le (k : ℕ) : rate ^ (k * k) ≤ weight k / 2 ^ 100 := by
  rw [le_div_iff₀ (by positivity), weight, rate, div_pow, ← pow_mul, div_mul_eq_mul_div]
  have := Nat.lt_floor_add_one (((1088007951510 ^ (k * k) * 2 ^ 100 : ℕ) : ℝ) / ((2 ^ (40 * (k * k)) : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at this
  generalize 1088007951510 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) = y at this ⊢
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this ⊢
  exact this.le

lemma ripple_le : ripple combTable 0.016 ≤ 1.4142 / 2 ^ 41 := by
  have r0 : 0 ≤ rate := by unfold rate; positivity
  have r1 : rate ≤ 1 := by unfold rate; norm_num
  have q : rate ^ 65 ≤ 0.51 := by unfold rate; norm_num
  set f : ℕ → ℝ := fun k => ‖coeff combTable (k + 1)‖ * exp (-freq (k + 1) ^ 2 * 0.016 ^ 2 / 2)
  have f0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have tail : ∀ k, f (k + 64) ≤ 0.51 ^ 65 * 0.51 ^ k := fun k => by
    refine (mul_le_mul (coeff_le_one _) (damping_le (k + 64)) (exp_pos _).le zero_le_one).trans ?_
    rw [one_mul, ← pow_add]
    calc rate ^ ((k + 64 + 1) * (k + 64 + 1)) ≤ rate ^ (65 * (65 + k)) := pow_le_pow_of_le_one r0 r1 (by nlinarith)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) q _
  have g : Summable fun k : ℕ => (0.51 : ℝ) ^ 65 * 0.51 ^ k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have st : Summable fun k => f (k + 64) := .of_nonneg_of_le (fun _ => f0 _) tail g
  have t1 : ∑' k, f (k + 64) ≤ 1 / 2 ^ 61 := by
    refine (st.tsum_le_tsum tail g).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have t2 : ∑ k ∈ range 64, f k ≤ 13063 * 10 ^ 35 / (2 ^ 64 * 177.445 * 2 ^ 100) := by
    have h : ((∑ i ∈ range 64, (bounds.getD i 0 + 47300) * weight (i + 1) : ℕ) : ℝ) ≤ 13063 * 10 ^ 35 := by
      have := total_ok
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at this
      exact_mod_cast this
    refine le_trans (sum_le_sum fun k hk => ?_) ((le_of_eq (sum_div ..).symm).trans (div_le_div_of_nonneg_right
      (by push_cast at h; exact h) (by positivity)))
    refine (mul_le_mul (coeff_le (mem_range.1 hk)) ((damping_le k).trans (rate_pow_le (k + 1))) (exp_pos _).le
      (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [ripple]
  change 2 * ∑' k, f k ≤ _
  rw [← ((summable_nat_add_iff 64).1 st).sum_add_tsum_nat_add 64]
  norm_num at t1 t2 ⊢
  linarith

end Glaze.Proof.Table

namespace Glaze.Proof
open Real Table

theorem combFigures : CombFigures := by
  refine ⟨range_ok.1, fun J => entry_range (entry_lt J), ?_, ripple_le.trans ?_⟩
  · have t := abs_le.1 total_near
    have a := log_two_gt_d9
    have b := log_two_lt_d9
    rw [level, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> norm_num at t a b ⊢ <;> linarith [t.1, t.2]
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [← rpow_natCast ((2 : ℝ) ^ (-40.5 : ℝ)), ← rpow_mul two_pos.le,
      show (-40.5 : ℝ) * (2 : ℕ) = -(81 : ℕ) by norm_num, rpow_neg two_pos.le, rpow_natCast]
    norm_num

end Glaze.Proof
