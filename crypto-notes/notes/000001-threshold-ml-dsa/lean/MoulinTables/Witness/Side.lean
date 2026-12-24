import MoulinTables.Proof.Coin.Tail
import MoulinCores.Proof.Table.Moments
import MoulinCores.Proof.Table.Tails
import MoulinTables.Proof.Table.Join

/-! # Under a long shift, a share of the nonces has a log-ratio well under zero -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.Gauss Finset Classical Real
open MoulinCores (byMass restAtZero bits mean_exp_symm)
open MoulinCores.CoinCheck (byMass_eq)
open scoped ENNReal

theorem mean_signed {n : ℕ} (w : Fin (n + 1) → ℕ) (g : ℤ → ℝ≥0∞) :
    mean (Row.signed w) g = mean (byMass w) fun m => (g (-(m.val : ℤ)) + g m.val) / 2 := by
  simp only [Row.signed, mean_bind', mean_pure', mean_unif, Fintype.sum_bool, Fintype.card_bool]; simp
theorem signed_neg {n : ℕ} (w : Fin (n + 1) → ℕ) (x : ℤ) : Row.signed w (-x) = Row.signed w x := by
  rw [← mean_ind_eq, ← mean_ind_eq, mean_signed, mean_signed]
  exact mean_congr _ fun m _ => by rw [add_comm, ind_congr (p' := -(m.val : ℤ) = x) (by omega), ind_congr (p := -(m.val : ℤ) = -x) (p' := m.val = x) (by omega)]
theorem signed_mgf {n b : ℕ} {v : ℝ} (hv : 0 < v) {w : Fin (n + 1) → ℕ} (tot : ∑ j, w j = 2 ^ b)
    (h : ∀ m, m ≠ 0 → w m ≤ ⌊2 ^ b * (2 * (gauss √v 0 (m.val : ℤ)).toReal)⌋₊) (l : ℝ) :
    mean (Row.signed w) (fun x => .ofReal (exp (l * x))) ≤ .ofReal (exp (l ^ 2 * v / 2)) := by
  have s0 : √v ≠ 0 := (sqrt_pos.2 hv).ne'
  have sym (x : ℤ) : gauss √v 0 (-x) = gauss √v 0 x := by simpa using gauss_neg s0 0 x
  have g := mgf_le s0 l
  rw [sq_sqrt hv.le, mean_exp_symm _ sym] at g
  rw [mean_exp_symm _ (signed_neg w)]
  refine le_trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun x => ?_)) g
  by_cases hx : x = 0
  · simp [hx]
  refine mul_le_mul' ?_ le_rfl
  rw [← mean_ind_eq, mean_signed, mean, tsum_fintype]
  by_cases e : x.natAbs < n + 1
  · rw [sum_eq_single ⟨x.natAbs, e⟩ (fun m _ hm => ?_) (by simp)]
    · have one : ind (-((x.natAbs : ℕ) : ℤ) = x) + ind (((x.natAbs : ℕ) : ℤ) = x) = 1 := by
        rcases lt_or_gt_of_ne hx with h | h
        · rw [ind_pos (by omega), ind_neg (by omega), add_zero]
        · rw [ind_neg (by omega), ind_pos (by omega), zero_add]
      have a : gauss √v 0 ((x.natAbs : ℕ) : ℤ) = gauss √v 0 x := by rcases Int.natAbs_eq x with h | h <;> [rw [← h]; rw [← sym, ← h]]
      have := (Nat.cast_le (α := ℝ).2 (h ⟨x.natAbs, e⟩ fun z => hx (by simpa using congrArg Fin.val z))).trans (Nat.floor_le (by positivity))
      rw [one, byMass_eq w tot (by positivity), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss √v 0) x), ← a, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    · have : m.val ≠ x.natAbs := fun z => hm (Fin.ext z)
      rw [ind_neg (by omega), ind_neg (by omega)]; simp
  · refine (sum_eq_zero fun m _ => ?_).trans_le bot_le
    have := m.2
    rw [ind_neg (by omega), ind_neg (by omega)]; simp

variable (r : Row) (ν : Pair)
theorem table_neg (g : Pair → ℝ≥0∞) : mean r.table (fun x => g (-x)) = mean r.table g := by
  unfold mean
  rw [← (Equiv.neg Pair).tsum_eq]
  simp only [Equiv.neg_apply, neg_neg, Row.table, indep₂_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, signed_neg]
theorem steps_pos : 0 < r.step₁ ∧ 0 < r.step₂ ∧ 0 < r.v₁ ∧ 0 < r.v₂ := by
  cases r <;> norm_num [Row.step₁, Row.step₂, Row.v₁, Row.v₂, Row.k₁, Row.k₂, Row.n]
theorem ratio_neg (x : Pair) : logRatio r ν (-x) = 2 * logRatio r ν 0 - logRatio r ν x := by
  simp only [logRatio, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, sum_neg_distrib, Int.cast_neg, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    zero_mul, sum_const_zero, Int.cast_zero]
  ring
theorem ratio_part {n : ℕ} {v Δ : ℝ} (hv : 0 < v) (hΔ : 0 < Δ) (ν x : Fin n → ℤ) (s : ℝ) :
    s * (-(2 * Δ * (∑ i, x i * ν i : ℤ) + (∑ i, ν i ^ 2 : ℤ)) / (2 * v * Δ ^ 2)) = ∑ i, (-(s * ν i / (v * Δ)) * x i - s * (ν i ^ 2 / (2 * v * Δ ^ 2))) := by
  push_cast
  rw [mul_sum, ← sum_add_distrib, neg_div, sum_div, ← sum_neg_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by field_simp; ring
theorem part_mgf {n : ℕ} {v Δ : ℝ} (hv : 0 < v) (hΔ : 0 < Δ) (μ : PMF ℤ)
    (h : ∀ l : ℝ, mean μ (fun x => .ofReal (exp (l * x))) ≤ .ofReal (exp (l ^ 2 * v / 2))) (ν : Fin n → ℤ) (s : ℝ) :
    mean (each n fun _ => μ) (fun x => .ofReal (exp (s * (-(2 * Δ * (∑ i, x i * ν i : ℤ) + (∑ i, ν i ^ 2 : ℤ)) / (2 * v * Δ ^ 2))))) ≤
      .ofReal (exp (s * (s - 1) * ((∑ i, ν i ^ 2 : ℤ) / (2 * v * Δ ^ 2)))) := by
  simp only [ratio_part hv hΔ, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [mean_each_prod _ fun i (x : ℤ) => .ofReal (exp (-(s * ν i / (v * Δ)) * x - s * (ν i ^ 2 / (2 * v * Δ ^ 2)))), Int.cast_sum, sum_div, mul_sum, exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  refine prod_le_prod' fun i _ => ?_
  simp only [sub_eq_add_neg _ (s * _), exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul_const]
  refine (mul_le_mul_left (h _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; push_cast; field_simp; ring
/-- The exponential moments of the log-ratio lie under those of a normal value. -/
theorem table_mgf (s : ℝ) : mean r.table (fun x => .ofReal (exp (s * logRatio r ν x))) ≤ .ofReal (exp (s * (s - 1) * -logRatio r ν 0)) := by
  obtain ⟨d1, d2, v1, v2⟩ := steps_pos r
  have a := part_mgf v1 d1 _ (signed_mgf v1 (totals r).1 fun m hm => (if_neg hm).le) ν.1 s
  have b := part_mgf v2 d2 _ (signed_mgf v2 (totals r).2.1 fun m hm => (if_neg hm).le.trans (by
    cases r <;> first | exact Nat.sub_le _ _ | exact le_rfl)) ν.2 s
  simp only [Row.table, mean_indep₂, logRatio, sub_eq_add_neg (_ / _), ← neg_div, mul_add s, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul,
    mean_mul_const]
  refine (mul_le_mul' a b).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; simp; ring

theorem tilt_near {ν : Pair} (h : ShortShift ν) : |tiltTotal r ν - 1| ≤ 1 / 2 ^ 52 := by
  have u₁ := Moment.under_wide r; have u₂ := Moment.under_narrow r
  have sm := Moment.half_small (r := r) h
  obtain ⟨-, -, a2, a3, a4, a5⟩ := Moment.part_le (ψ := 0) (fun i => by linarith [sm.1 i]) (fun i => u₁.low _ (ν.1 i) (Moment.step₁_pos r) (sm.1 i))
    (fun i => u₁.total_le (Moment.step₁_pos r) _) fun i => le_rfl
  obtain ⟨-, -, b2, b3, b4, b5⟩ := Moment.part_le (ψ := 0) (fun i => by linarith [sm.2 i]) (fun i => u₂.low _ (ν.2 i) (Moment.step₂_pos r) (sm.2 i))
    (fun i => u₂.total_le (Moment.step₂_pos r) _) fun i => le_rfl
  have s := (Moment.sum_half_le (r := r) h).trans (Moment.spread_le r)
  rw [← sum_div] at a5 b5
  rw [Moment.tiltTotal_eq, abs_le]
  constructor <;> nlinarith

theorem side_point {t y : ℝ} (t0 : 3.87e-4 ≤ t) : (1 / (3 * t) + 1 / (18 * t ^ 2)) * cosh y ≤
    (if 0.019 ≤ |y| then 1 else 0) + (1 + t / 2) / (3 * t) + (cosh (2 * y) + 3) / (72 * t ^ 2) := by
  have p : 0 < t := by linarith
  have e : (1 + t / 2) / (3 * t) + (cosh (2 * y) + 3) / (72 * t ^ 2) - (1 / (3 * t) + 1 / (18 * t ^ 2)) * cosh y =
      ((cosh y - 1) / (6 * t)) ^ 2 - 2 * ((cosh y - 1) / (6 * t)) + 1 / 6 := by
    rw [cosh_two_mul, sinh_sq]; field_simp; ring
  split_ifs with h
  · nlinarith [sq_nonneg ((cosh y - 1) / (6 * t) - 1)]
  · have c : cosh y ≤ 1 + 1.9e-4 := by
      refine (cosh_le_exp_half_sq y).trans ?_
      have : y ^ 2 / 2 ≤ 1.81e-4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      have := abs_le.1 (abs_exp_sub_one_sub_id_le (x := y ^ 2 / 2) (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]))
      nlinarith [sq_nonneg y]
    have : (cosh y - 1) / (6 * t) ≤ 1 / 12 := by rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg ((cosh y - 1) / (6 * t))]

theorem side_numbers {t : ℝ} (t0 : 3.87e-4 ≤ t) (t1 : t ≤ 1.7e-3) : ¬ (1 / (3 * t) + 1 / (18 * t ^ 2)) * (exp (1 * t) * (1 - 1 / 2 ^ 52)) ≤
    2 * 0.04 + ((1 + t / 2) / (3 * t) + 3 / (72 * t ^ 2) + 1 / (72 * t ^ 2) * exp (2 * t + 2 * (2 - 1) * t)) := by
  intro all
  have p : 0 < t := by linarith
  have e1 : 1 + t + t ^ 2 / 2 ≤ exp (1 * t) := by rw [one_mul]; exact quadratic_le_exp_of_nonneg p.le
  have e4 : exp (2 * t + 2 * (2 - 1) * t) ≤ 1 + 4 * t + 8.03 * t ^ 2 := by
    have := abs_le.1 (exp_bound (x := 4 * t) (by rw [abs_le]; constructor <;> linarith) (n := 3) (by norm_num))
    rw [show 2 * t + 2 * (2 - 1) * t = 4 * t by ring]
    rw [abs_of_pos (by linarith)] at this
    norm_num [sum_range_succ, Nat.factorial] at this ⊢
    nlinarith [this.2, sq_pos_of_pos p]
  have lhs : (1 / (3 * t) + 1 / (18 * t ^ 2)) * ((1 + t + t ^ 2 / 2) * (1 - 1 / 2 ^ 52)) ≤
      2 * 0.04 + ((1 + t / 2) / (3 * t) + 3 / (72 * t ^ 2) + 1 / (72 * t ^ 2) * (1 + 4 * t + 8.03 * t ^ 2)) :=
    le_trans (by gcongr) (all.trans (by gcongr))
  have := mul_le_mul_of_nonneg_left lhs (show 0 ≤ 72 * t ^ 2 by positivity)
  field_simp at this
  nlinarith [sq_pos_of_pos p]

/-- Under a short shift of weighted length 1,500 or more, at least 0.04 of the nonces have a log-ratio of at most `-0.019`. -/
theorem long_side {ν : Pair} (hν : ShortShift ν) (long : 1500 ^ 2 ≤ ∑ i, ν.1 i ^ 2 + 12 * ∑ i, ν.2 i ^ 2) :
    .ofReal 0.04 ≤ mean Row.three.table fun x => ind (logRatio .three ν x ≤ -0.019) := by
  set θ := logRatio .three ν with hθ
  obtain ⟨t, ht, t0, t1⟩ : ∃ t, θ 0 = -t ∧ 3.87e-4 ≤ t ∧ t ≤ 1.7e-3 := by
    have a : (1500 ^ 2 : ℝ) ≤ (∑ i, ν.1 i ^ 2 : ℤ) + 12 * (∑ i, ν.2 i ^ 2 : ℤ) := by exact_mod_cast long
    have b : ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) + 12 * (∑ i, ν.2 i ^ 2 : ℤ) ≤ 3140 ^ 2 := by exact_mod_cast hν.1
    refine ⟨-θ 0, (neg_neg _).symm, ?_⟩
    simp only [hθ, logRatio, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero]
    generalize ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) = S at a b ⊢
    generalize ((∑ i, ν.2 i ^ 2 : ℤ) : ℝ) = T at a b ⊢
    norm_num [Row.step₁, Row.step₂, Row.v₁, Row.v₂, Row.k₁, Row.k₂, Row.n]
    constructor <;> linarith
  have neg (x) : θ (-x) = -2 * t - θ x := by rw [hθ, ratio_neg, ← hθ, ht]; ring
  have p : 0 < t := by linarith
  have ch (s : ℝ) : mean Row.three.table (fun x => .ofReal (cosh (s * (θ x + t)))) =
      .ofReal (exp (s * t)) * mean Row.three.table fun x => .ofReal (exp (s * θ x)) := by
    refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    rw [← mean_mul, ← mean_mul, two_mul (mean _ _)]
    nth_rw 2 [← table_neg]
    rw [← mean_add]
    refine mean_congr _ fun x _ => ?_
    rw [neg, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← exp_add,
      ← exp_add, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, cosh_eq]
    congr 1; ring_nf
  have N := abs_le.1 (tilt_near .three hν)
  have one : .ofReal (1 - 1 / 2 ^ 52) ≤ mean Row.three.table fun x => .ofReal (exp (1 * θ x)) := by
    simp only [one_mul]
    rw [tiltTotal] at N
    exact (ENNReal.ofReal_le_ofReal (by linarith [N.1])).trans (ENNReal.ofReal_toReal_le (a := mean _ _))
  have two := table_mgf .three ν 2
  rw [← hθ, ht, neg_neg] at two
  have half : (mean Row.three.table fun x => ind (0.019 ≤ |θ x + t|)) ≤ 2 * mean Row.three.table fun x => ind (θ x ≤ -0.019) := by
    rw [two_mul]
    nth_rw 2 [← table_neg]
    rw [← mean_add]
    refine mean_mono _ fun x _ => le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
    rw [neg]; rcases le_abs.1 h with h | h <;> [left; right] <;> linarith
  have all := mean_mono Row.three.table (g := fun x => .ofReal (1 / (3 * t) + 1 / (18 * t ^ 2)) * .ofReal (cosh (1 * (θ x + t))))
    (g' := fun x => ind (0.019 ≤ |θ x + t|) + (.ofReal ((1 + t / 2) / (3 * t) + 3 / (72 * t ^ 2)) +
      .ofReal (1 / (72 * t ^ 2)) * .ofReal (cosh (2 * (θ x + t))))) fun x _ => by
    have c := cosh_pos (2 * (θ x + t))
    have i : ind (0.019 ≤ |θ x + t|) = .ofReal (if 0.019 ≤ |θ x + t| then 1 else 0) := by unfold ind; split_ifs <;> simp
    rw [i, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((side_point t0).trans_eq (by ring))
  rw [mean_mul, mean_add, mean_add, mean_const, mean_mul, ch, ch] at all
  have all := le_trans (mul_le_mul_right (mul_le_mul_right one _) _) (all.trans (add_le_add half (add_le_add le_rfl
    (mul_le_mul_right (mul_le_mul_right two _) _))))
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at all
  by_contra n
  have all := all.trans (add_le_add (mul_le_mul_right (not_le.1 n).le 2) le_rfl)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  exact side_numbers t0 t1 all

end MoulinTables.Witness
