import Ml87.Pingo.Proof.Rows
import Ml87.Pingo.Rate.Proof.Base.Squares.Shape
import Ml87.Pingo.Rate.Proof.Base.Squares.Meets
import Ml87.Glaze.JointTest.Proof.SteerFit
/-! # Lemma I of proofs/pingo-fixed.md on ML-DSA-87 -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset hiding val
open _root_.Pingo Coin Real Common.Negacyclic
open Pingo.Relation hiding varpi_pos
open Squares hiding value_kappa first_iff
open Glaze (Elt avg sd)
open Glaze.Proof

/-- The variances make the reserve less than 1. -/
def Wide (r : Row × ℕ) : Prop := 960 ^ 2 < variance r true ∧ 32 * 941 ^ 2 < variance r false
theorem value_kappa (r : Row × ℕ) (p : Part) (j : Fin 256) :
    (Glaze.value (checked r.1 r.2 p).kappa j).re = val (fun t => p.kappa t) j / varpi := Squares.value_kappa r.1 r.2 p j
theorem first_iff (r : Row × ℕ) (p : Part) : 60 * avg (checked r.1 r.2 p).kappaSq + 54.9 * sd (checked r.1 r.2 p).kappaSq ≤ (checked r.1 r.2 p).len ^ 2 ↔
    60 * avg (squares p.kappa) + 54.9 * sd (squares p.kappa) ≤ r.1.Bt ^ 2 := Squares.first_iff r.1 r.2 p
variable {r : Row × ℕ} {x : Fin 15 → Fin 256 → ℤ} {D : ℤ}

/-- The variance of polynomial `j`, times `D²`. -/
def scale (r : Row × ℕ) (D : ℤ) (j : Fin 15) : ℝ := D ^ 2 * variance r (decide (7 ≤ j.val))
/-- `Γ`, by its coefficients. -/
def gamma (r : Row × ℕ) (x : Fin 15 → Fin 256 → ℤ) (D : ℤ) : Elt := fun t => ∑ j, mul (lift (x j)) (conj (lift (x j))) t / scale r D j

theorem variance_pos (h : Wide r) (p : Bool) : 0 < variance r p := by
  obtain ⟨h1, h2⟩ := h
  cases p <;> omega

theorem scale_pos (h : Wide r) (hD : 0 < D) (j : Fin 15) : 0 < scale r D j := by
  have h1 : (0 : ℝ) < variance r (decide (7 ≤ j.val)) := by exact_mod_cast variance_pos h _
  have h2 : (0 : ℝ) < D := by exact_mod_cast hD
  unfold scale; positivity

theorem gamma_le (h : Wide r) (hD : 0 < D) (t : Fin 256) : |gamma r x D t| ≤ gamma r x D 0 :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_div, abs_of_pos (scale_pos h hD j)]
    exact div_le_div_of_nonneg_right (gram_le _ t) (scale_pos h hD j).le)

theorem conj_gamma : conj (gamma r x D) = gamma r x D := funext fun t => by
  unfold conj
  split_ifs with ht
  · rw [ht]
  · rw [gamma, gamma, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← congrFun (conj_mul_conj (lift (x j))) t, conj, if_neg ht, neg_div]

theorem load_near (h : Wide r) (hD : 0 < D) (t : Fin 128) :
    |load r x D t - 2 ^ 120 * gamma r x D (t.castLE (by omega))| ≤ 2 := by
  have e : 2 ^ 120 * gamma r x D (t.castLE (by omega)) =
      ∑ p, ((2 ^ 120 * energy x p (t.castLE (by omega)) : ℤ) : ℝ) / (D ^ 2 * variance r p : ℤ) := by
    rw [gamma, ← sum_fiberwise univ fun j : Fin 15 => decide (7 ≤ j.val), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [energy]; push_cast
    rw [mul_div_assoc, sum_div, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [scale, (mem_filter.1 hj).2, ← lift_gram]
    norm_num [lift]
  rw [e, load, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans_eq (by simp))
  have hp : 0 < D ^ 2 * variance r p := mul_pos (by positivity) (variance_pos h p)
  generalize 2 ^ 120 * energy x p _ = a, D ^ 2 * variance r p = b at *
  have hb : (0 : ℝ) < b := by exact_mod_cast hp
  have h1 : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a hp.ne'
  have h2 : (a : ℝ) < (a / b : ℤ) * b + b := by
    exact_mod_cast (by have := Int.lt_ediv_add_one_mul_self a hp; linarith : a < a / b * b + b)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hb]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hb]; linarith

/-- `G` is low by little. -/
theorem load_roots (h : Wide r) (hD : 0 < D) (k : Fin 128) :
    2 ^ 120 * val (fun t => gamma r x D (t.castLE (by omega))) k + 1 / 2 - 128 * gamma r x D 0 ≤
      (atRoots (load r x D) k / 2 ^ 120 + 512 : ℤ) := by
  have g0 : 0 ≤ gamma r x D 0 := (abs_nonneg _).trans (gamma_le h hD 0)
  have h1 := atRoots_near (load r x D) k (M := 2 ^ 120 * gamma r x D 0 + 2) (by positivity) fun t _ => by
    have a1 := abs_le.1 (load_near (x := x) h hD t)
    have a2 := abs_le.1 (gamma_le (x := x) h hD (t.castLE (by omega)))
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : |val (fun t => load r x D t) k - 2 ^ 120 * val (fun t => gamma r x D (t.castLE (by omega))) k| ≤ 510 := by
    rw [val, val, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t => 2 * if t = 0 then 1 else 2) fun t _ => ?_).trans_eq ?_)
    · rw [← mul_assoc (2 ^ 120 : ℝ), ← sub_mul, abs_mul, abs_mul]
      refine mul_le_mul (load_near h hD t) ?_ (by positivity) zero_le_two
      have : |wave k t| ≤ 1 := abs_cos_le_one _
      split_ifs <;> simp <;> linarith
    · rw [← add_sum_erase _ _ (mem_univ 0), sum_congr rfl fun t ht => by rw [if_neg (ne_of_mem_erase ht)]]
      simp; norm_num
  have h3 : (atRoots (load r x D) k : ℝ) ≤ 2 ^ 120 * (atRoots (load r x D) k / 2 ^ 120 : ℤ) + 2 ^ 120 := by
    exact_mod_cast (by omega : atRoots (load r x D) k ≤ 2 ^ 120 * (atRoots (load r x D) k / 2 ^ 120) + 2 ^ 120)
  rw [Int.cast_add]
  generalize ((atRoots (load r x D) k / 2 ^ 120 : ℤ) : ℝ) = G at *
  rw [abs_le] at h1 h2
  norm_num at h1 h2 h3 ⊢
  linarith [h1.1, h2.1]

/-- The raised `κ` meets its goal at each root. -/
theorem goal_le (hr : dev r.1 ≤ 0.17) (hs : Spread r.1 (shaped r x D)) (k : Fin 128) :
    goal r x D k ≤ 2 ^ 32 * val (fun t => shaped r x D t) k := by
  have hb := bt_le hr
  have h1 := atRoots_near (draft r x D) k (M := 2 ^ 18) (by positivity) fun t ht => by
    have := (seventh (first_of_spread hs)).2 t
    rw [shaped, if_neg ht, add_zero] at this
    exact_mod_cast (by omega : |draft r x D t| ≤ 2 ^ 18)
  have h2 := le_sup' (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) (mem_univ k)
  set Δ := (univ.sup' univ_nonempty (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) + 2 ^ 32) / 2 ^ 32 with hΔ
  have h3 : val (fun t => shaped r x D t) k = val (fun t => draft r x D t) k + Δ := by
    simp only [val, shaped, ← hΔ]
    push_cast
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    simp [wave]
  have h4 : 2 ^ 88 * (goal r x D k + 1) ≤ 2 ^ 120 * Δ + atRoots (draft r x D) k := by beta_reduce at h2; omega
  have h5 : (2 : ℝ) ^ 88 * (goal r x D k + 1) ≤ 2 ^ 120 * Δ + atRoots (draft r x D) k := by exact_mod_cast h4
  rw [h3]
  have := (abs_le.1 h1).2
  norm_num at this h5 ⊢
  linarith

theorem reserve_mem (h : Wide r) : 0 ≤ reserve r ∧ reserve r < 1 := by
  have h1 : (0 : ℝ) < variance r true := by exact_mod_cast variance_pos h _
  have h2 : (0 : ℝ) < variance r false := by exact_mod_cast variance_pos h _
  exact ⟨le_max_of_le_right (by norm_num), max_lt (max_lt ((div_lt_one h1).2 (by exact_mod_cast h.1))
    ((div_lt_one h2).2 (by exact_mod_cast h.2))) (by norm_num)⟩

/-- The goal covers `G + 512`. -/
theorem le_goal (h : Wide r) (k : Fin 128) : 0 ≤ goal r x D k ∧
    (atRoots (load r x D) k / 2 ^ 120 + 512 : ℤ) * varpi ^ 2 ≤ 2 ^ 56 * (1 - reserve r) * goal r x D k ^ 2 := by
  have h0 : 0 < 1 - reserve r := sub_pos.2 (reserve_mem h).2
  have hϖ := varpi_pos
  have b1 := Int.le_ceil (varpi ^ 2 / (1 - reserve r))
  have b0 : 0 ≤ ⌈varpi ^ 2 / (1 - reserve r)⌉ := Int.ceil_nonneg (by positivity)
  have g1 : _ ≤ goal r x D k := le_max_left _ _
  have A1 := le_max_left (atRoots (load r x D) k / 2 ^ 120 + 512) 0
  have A0 := le_max_right (atRoots (load r x D) k / 2 ^ 120 + 512) 0
  generalize goal r x D k = g at *
  generalize max (atRoots (load r x D) k / 2 ^ 120 + 512) 0 = A at *
  generalize ⌈varpi ^ 2 / (1 - reserve r)⌉ = b, atRoots (load r x D) k / 2 ^ 120 + 512 = G at *
  have X0 : 0 ≤ A * b / 2 ^ 56 := Int.ediv_nonneg (mul_nonneg A0 b0) (by norm_num)
  have s0 := isqrt_nonneg (A * b / 2 ^ 56)
  have s1 := (lt_isqrt_succ_sq X0).trans_le (pow_le_pow_left₀ (by omega) g1 2)
  have s2 : ((A : ℝ) * b) ≤ 2 ^ 56 * g ^ 2 := by exact_mod_cast (by omega : A * b ≤ 2 ^ 56 * g ^ 2)
  refine ⟨by omega, ?_⟩
  rw [div_le_iff₀ h0] at b1
  have A2 : (G : ℝ) ≤ A := by exact_mod_cast A1
  have A3 : (0 : ℝ) ≤ A := by exact_mod_cast A0
  calc G * varpi ^ 2 ≤ A * (b * (1 - reserve r)) := mul_le_mul A2 b1 (by positivity) A3
    _ = A * b * (1 - reserve r) := by ring
    _ ≤ 2 ^ 56 * g ^ 2 * (1 - reserve r) := mul_le_mul_of_nonneg_right s2 h0.le
    _ = _ := by ring

theorem passes_of_spread (share : Common.Vec 7 Common.Fq) (hr : dev r.1 ≤ 0.17) (hw : Wide r) (hD : 0 < D)
    (hs : Spread r.1 (shaped r x D)) :
    gamma r x D 0 ≤ 0.0006 ∧ JointTest.Passes (checked r.1 r.2 ⟨share, fun j t => x j t / D, shaped r x D⟩) 60 54.9 := by
  set p : Part := ⟨share, fun j t => x j t / D, shaped r x D⟩
  have hϖ := varpi_pos
  obtain ⟨ω0, ω1⟩ := reserve_mem hw
  have first := (first_iff r p).2 (first_of_spread hs)
  have V : ∀ b, (variance r b : ℝ) = if b then ((variances r.1 r.2).2 : ℝ) else (variances r.1 r.2).1 := fun b => by
    cases b <;> exact Int.cast_natCast _
  have eω : (checked r.1 r.2 p).reserve = reserve r := by simp only [reserve, V]; rfl
  have eΓ : ∀ j, (checked r.1 r.2 p).load j = val (fun t => gamma r x D (t.castLE (by omega))) j := fun j => by
    rw [← value_whole, whole_of_conj conj_gamma, value_re, Glaze.Checked.load]
    simp only [gamma, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e1 : (checked r.1 r.2 p).dev i ^ 2 = variance r (decide (7 ≤ i.val)) := by
      have := variance_pos hw (decide (7 ≤ i.val))
      have e : ((if i.val < 7 then (variances r.1 r.2).1 else (variances r.1 r.2).2 : ℕ) : ℝ) = (variance r (decide (7 ≤ i.val)) : ℝ) := by
        rw [V]; by_cases h : i.val < 7 <;> simp [h, not_le.2, not_lt.1]
      show √((if i.val < 7 then (variances r.1 r.2).1 else (variances r.1 r.2).2 : ℕ) : ℝ) ^ 2 = _
      rw [e, Real.sq_sqrt (by exact_mod_cast this.le)]
    have e2 : Glaze.value ((checked r.1 r.2 p).poly i) j = Glaze.value (lift (x i)) j / D := by
      unfold Glaze.value
      rw [sum_div]
      exact sum_congr rfl fun k _ => by show (((x i k : ℝ) / D : ℝ) : ℂ) * _ = _; push_cast; ring
    simp only [div_mul_eq_mul_div]
    rw [← sum_div, ← value_re, value_gram, Complex.ofReal_re, e1, e2, norm_div, div_pow, div_div, scale, Complex.norm_intCast,
      sq_abs]
  have key : ∀ j, 2 ^ 120 * (checked r.1 r.2 p).load j + 1 / 2 - 128 * gamma r x D 0 ≤
      2 ^ 120 * (1 - reserve r) * (checked r.1 r.2 p).kappaSq j := fun j => by
    obtain ⟨k, hk⟩ := fold_root j
    obtain ⟨g0, g1⟩ := le_goal (x := x) (D := D) hw k
    have g2 := pow_le_pow_left₀ (by exact_mod_cast g0) (goal_le hr hs k) 2
    rw [eΓ, Glaze.Checked.kappaSq, value_kappa, hk, hk, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (load_roots hw hD k) (by positivity)).trans (g1.trans ?_)
    refine (mul_le_mul_of_nonneg_left g2 (by have := sub_pos.2 ω1; positivity)).trans_eq ?_
    show _ = _ * val (fun t => shaped r x D t) k ^ 2
    ring
  have small : gamma r x D 0 ≤ 0.0006 := by
    have m1 : avg (checked r.1 r.2 p).load = gamma r x D 0 := by
      have : ∀ j, (checked r.1 r.2 p).load j = ∑ i, (scale r D i)⁻¹ * ‖Glaze.value (lift (x i)) j‖ ^ 2 := fun j => by
        rw [eΓ, ← value_whole, whole_of_conj conj_gamma, value_re]
        simp only [gamma, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp only [div_mul_eq_mul_div]
        rw [← sum_div, ← value_re, value_gram, Complex.ofReal_re, inv_mul_eq_div]
      simp only [avg, this, gamma]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc, gram_zero, ← avg_value_sq (lift (x i)), inv_mul_eq_div]; rfl
    have m2 := avg_mono (f := fun j => (2 ^ 120 - 128 : ℝ) * 0 + 2 ^ 120 * (checked r.1 r.2 p).load j - 128 * gamma r x D 0)
      (g := fun j => 2 ^ 120 * (checked r.1 r.2 p).kappaSq j) fun j => by
        have := key j
        have : 0 ≤ reserve r * (checked r.1 r.2 p).kappaSq j := mul_nonneg ω0 (sq_nonneg _)
        linarith
    rw [avg_mul] at m2
    simp only [avg, mul_zero, zero_add, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at m1 m2
    have m3 : 0 ≤ sd (checked r.1 r.2 p).kappaSq := Real.sqrt_nonneg _
    have m4 : (checked r.1 r.2 p).len ^ 2 ≤ 0.17 ^ 2 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hϖ.le) hr 2
    unfold avg at first
    push_cast at m2
    linarith
  refine ⟨small, fun m hm => ?_, fun j => ?_, fun j => ?_, first⟩
  · have := congrFun (conj_whole p.kappa) m
    rw [conj, if_neg hm] at this
    show ((Relation.whole p.kappa (-m) : ℤ) : ℝ) / varpi = -(((Relation.whole p.kappa m : ℤ) : ℝ) / varpi)
    rw [← this]; push_cast; ring
  · obtain ⟨k, hk⟩ := fold_root j
    have a1 := goal_le hr hs k
    have a2 : 2 ^ 22 * varpi ≤ goal r x D k := (Int.le_ceil _).trans (Int.cast_le.2 (le_max_right _ _))
    rw [value_kappa, hk, le_div_iff₀ hϖ]
    show _ ≤ val (fun t => shaped r x D t) k
    norm_num at a1 a2 ⊢; linarith
  · rw [eω, div_le_iff₀ (sub_pos.2 ω1)]
    have := key j
    linarith

theorem rows_wide : ∀ r ∈ rows, Wide r ∧ 1262 ≤ r.1.Bt ∧ r.1.Bt ≤ 1028000 := by unfold Wide; decide +kernel
theorem dev_le (row : r ∈ rows) : dev r.1 ≤ 0.17 := by
  have hδ := Scores.Proof.delta_mem
  have : (r.1.Bt : ℝ) ≤ 1028000 := by exact_mod_cast (rows_wide _ row).2.2
  have ϖ : 6050800 ≤ varpi := by rw [varpi, le_div_iff₀ Scores.Proof.delta_pos]; linarith [hδ.1, hδ.2]
  rw [Relation.dev, div_le_iff₀ varpi_pos]; linarith
theorem quiet (row : r ∈ rows) (hD : 0 < D) (hD' : D ≤ 2 ^ 32)
    (hs : Spread r.1 (Rate.shaped r x D)) : (∀ j t, |x j t| < 2 ^ 62) ∧ Rate.load r x D 0 ≤ 2 ^ 110 := by
  have hw := (rows_wide _ row).1
  have hV : ∀ p, Rate.variance r p ≤ 2 ^ 64 := (show ∀ y ∈ rows, ∀ p, Rate.variance y p ≤ 2 ^ 64 by decide +kernel) _ row
  have h := (Rate.passes_of_spread (x := x) 0 (dev_le row) hw hD hs).1
  refine ⟨fun j t => ?_, ?_⟩
  · have a1 := single_le_sum (f := fun j => mul (lift (x j)) (conj (lift (x j))) 0 / Rate.scale r D j)
      (fun j _ => div_nonneg ((abs_nonneg _).trans (gram_le _ 0)) (Rate.scale_pos hw hD j).le) (mem_univ j)
    have a2 := a1.trans h
    have a3 := single_le_sum (f := fun k => lift (x j) k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
    have a4 : Rate.scale r D j ≤ (2 ^ 32) ^ 2 * 2 ^ 64 := by
      unfold Rate.scale
      exact_mod_cast mul_le_mul (pow_le_pow_left₀ hD.le hD' 2) (hV _) (Rate.variance_pos hw _).le (by positivity)
    rw [div_le_iff₀ (Rate.scale_pos hw hD j), gram_zero] at a2
    have : (x j t : ℝ) ^ 2 < (2 ^ 62) ^ 2 := a3.trans_lt (a2.trans_lt (by linarith))
    exact abs_lt_of_sq_lt_sq (by exact_mod_cast this) (by positivity)
  · have a1 : (Rate.load r x D 0 : ℝ) - 2 ^ 120 * Rate.gamma r x D 0 ≤ 2 := (abs_le.1 (Rate.load_near hw hD 0)).2
    have : (Rate.load r x D 0 : ℝ) ≤ 2 ^ 110 := by linarith
    exact_mod_cast this
theorem energy_mul (m : ℤ) (x : Fin 15 → Fin 256 → ℤ) (p : Bool) (t : Fin 256) : energy (fun j t => m * x j t) p t = m ^ 2 * energy x p t := by
  simp only [energy, spin, adjoint, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> push_cast <;> ring
theorem scale_free (m : ℤ) (hm : 0 < m) : shaped r (fun j t => m * x j t) (m * D) = shaped r x D := by
  have l : load r (fun j t => m * x j t) (m * D) = load r x D := funext fun t => by
    simp only [load, energy_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [show 2 ^ 120 * (m ^ 2 * energy x p (t.castLE (by omega))) = m ^ 2 * (2 ^ 120 * energy x p (t.castLE (by omega))) by ring,
      show (m * D) ^ 2 * variance r p = m ^ 2 * (D ^ 2 * variance r p) by ring, Int.mul_ediv_mul_of_pos _ _ (by positivity)]
  have g : goal r (fun j t => m * x j t) (m * D) = goal r x D := funext fun k => by simp only [goal, l]
  have d : draft r (fun j t => m * x j t) (m * D) = draft r x D := funext fun k => by simp only [draft, g]
  funext t
  simp only [shaped, g, d]
theorem shaped_holds : Shaped := by
  intro r row x D share hD
  exact ⟨⟨fun h => (passes_of_spread (x := x) share (dev_le row) (rows_wide _ row).1 hD h).2,
    fun h => spread_iff.2 ((first_iff r ⟨share, fun j t => x j t / D, shaped r x D⟩).1 h.2.2.2)⟩, quiet row hD, scale_free⟩
theorem room_holds : Room := by
  intro r b p hp
  have h := (Squares.first_iff r b p).1 hp.2.2.2
  have hb : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  refine ⟨fun j => ?_, fun c hc => ?_, (seventh h).2⟩
  · rw [Squares.value_kappa, dev, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (abs_le_of_sq_le_sq' ?_ (by positivity)).2 varpi_pos.le
    have a1 := largest (g := squares p.kappa) (fun j => by rw [squares, squares, val_rev]) j
    have a2 : 0 ≤ avg (squares p.kappa) := avg_nonneg fun _ => sq_nonneg _
    have a3 : 0 ≤ sd (squares p.kappa) := Real.sqrt_nonneg _
    rw [squares] at a1
    rw [mul_pow]; linarith
  · have a1 := avg_admissible (JointTest.Proof.fit_admissible' hc) (squares p.kappa)
    have a2 : ∑ k, lift (spin c (whole p.kappa)) k ^ 2 = avg fun j => squares p.kappa j * ‖Glaze.value (lift c) j‖ ^ 2 := by
      rw [← avg_value_sq, lift_spin]
      simp only [value_mul, norm_mul, mul_pow, squares_eq, mul_comm]
    have : ∑ k, lift (spin c (whole p.kappa)) k ^ 2 ≤ r.Bt ^ 2 := by linarith
    exact_mod_cast this
theorem admits_holds : Admits := by
  intro c hc hs
  have e : spin c (adjoint c) = mul c (conj c) := funext fun k => by simp only [spin, Int.cast_id]; rfl
  have h1 := dot_whole (fun t : Fin 128 => mul c (conj c) (t.castLE (by omega))) (conj_mul_conj c)
  rw [whole_of_conj (conj_mul_conj c), ← add_sum_erase _ _ (mem_univ (0 : Fin 128)), ← filter_ne'] at h1
  have h2 : ∑ t : Fin 128 with t ≠ 0, mul c (conj c) (t.castLE (by omega)) * ((if t = 0 then 1 else 2) *
      mul c (conj c) (t.castLE (by omega))) = 2 * ∑ t : Fin 128 with t ≠ 0, mul c (conj c) (t.castLE (by omega)) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun t ht => by rw [if_neg (mem_filter.1 ht).2]; ring
  rw [h2, if_pos rfl, show Fin.castLE (show 128 ≤ 256 by omega) 0 = 0 from rfl, gram_zero, hc] at h1
  simp only [← sq] at h1
  rw [JointTest.Fit, spin_adjoint, e, h1, and_iff_left hs]
  omega
end Ml87.Pingo.Rate
