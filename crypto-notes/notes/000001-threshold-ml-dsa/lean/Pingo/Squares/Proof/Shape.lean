import Pingo.Squares.Proof.Roots
import Pingo.Squares.Proof.Meets

/-! # Lemma I -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation Real Common.Negacyclic
open Glaze (Elt avg sd)
open Glaze.Proof

theorem room_proof : Room := by
  intro r p hp
  have h := (first_iff r p).1 hp.2.2.2
  obtain ⟨h1, h2⟩ := seventh h
  have hb : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  refine ⟨fun j => ?_, fun c hc => ?_, h2, fun hr t => ?_, h1⟩
  · rw [value_kappa, dev, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (abs_le_of_sq_le_sq' ?_ (by positivity)).2 varpi_pos.le
    have a1 := largest (g := squares p.kappa) (fun j => by rw [squares, squares, val_rev]) j
    have a2 : 0 ≤ avg (squares p.kappa) := avg_nonneg fun _ => sq_nonneg _
    have a3 : 0 ≤ sd (squares p.kappa) := Real.sqrt_nonneg _
    rw [squares] at a1
    rw [mul_pow]; linarith
  · have a1 := avg_admissible (admissible_of_fit hc) (squares p.kappa)
    have a2 : ∑ k, lift (spin c (whole p.kappa)) k ^ 2 = avg fun j => squares p.kappa j * ‖Glaze.value (lift c) j‖ ^ 2 := by
      rw [← avg_value_sq, lift_spin]
      simp only [value_mul, norm_mul, mul_pow, squares_eq, mul_comm]
    have : ∑ k, lift (spin c (whole p.kappa)) k ^ 2 ≤ r.Bt ^ 2 := by linarith
    exact_mod_cast this
  · have := h2 t
    have := bt_le hr
    show _ < (2 : ℤ) ^ 18
    omega

theorem rowsWide_proof : RowsWide := by unfold RowsWide Wide; decide +kernel

/-- The table of cosines errs by at most one unit for each coefficient but the constant one. -/
theorem atRoots_near (a : Fin 128 → ℤ) (k : Fin 128) {M : ℝ} (hM : 0 ≤ M) (h : ∀ t, t ≠ 0 → |(a t : ℝ)| ≤ M) :
    |atRoots a k - 2 ^ 120 * val (fun t => a t) k| ≤ 128 * M := by
  have c0 : cosine 0 = 2 ^ 120 := by
    rw [cosine, Nat.cast_zero, mul_zero, zero_div, cos_zero, mul_one, show (2 : ℝ) ^ 120 = ((2 ^ 120 : ℤ) : ℝ) by norm_num,
      round_intCast]
  have e : (atRoots a k : ℝ) - 2 ^ 120 * val (fun t => a t) k =
      ∑ t, if t = 0 then 0 else 2 * (a t * (cosine ((2 * k + 1) * t) - 2 ^ 120 * wave k t)) := by
    have : (2 : ℝ) ^ 120 * a 0 = ∑ t, if t = 0 then (2 : ℝ) ^ 120 * a t else 0 := by rw [sum_ite_eq', if_pos (mem_univ _)]
    rw [atRoots, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, this, val, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul]
    split_ifs with ht
    · subst ht
      rw [Fin.val_zero, mul_zero, c0, wave, mul_zero, Nat.cast_zero, mul_zero, zero_div, cos_zero, Int.cast_pow, Int.cast_ofNat]
      ring
    · ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M fun t _ => ?_).trans_eq (by simp))
  split_ifs with ht
  · rwa [abs_zero]
  · have h1 : |(cosine ((2 * k + 1) * t) : ℝ) - 2 ^ 120 * wave k t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have := mul_le_mul (h t ht) h1 (abs_nonneg _) hM
    rw [abs_mul, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq (by ring)

theorem spread_iff {r : Row} {κ : Fin 128 → ℤ} :
    Spread r κ ↔ 49 * avg (squares κ) + 44.76 * sd (squares κ) ≤ r.Bt ^ 2 := by
  have self : conj (lift (whole κ)) = lift (whole κ) := by rw [lift_whole, conj_whole]
  have e : lift (spin (whole κ) (whole κ)) = mul (lift (whole κ)) (conj (lift (whole κ))) := by rw [self, lift_spin]
  have h0 : avg (squares κ) = lift (spin (whole κ) (whole κ)) 0 := by rw [e, gram_zero, avg_squares]
  have h1 : avg (fun j => (squares κ j - avg (squares κ)) ^ 2) =
      ∑ t, lift (spin (whole κ) (whole κ)) t ^ 2 - lift (spin (whole κ) (whole κ)) 0 ^ 2 := by
    have := avg_gram (lift (whole κ)) (avg (squares κ))
    simp only [squares_eq] at this
    rw [this, ← avg_squares, ← e, ← h0]; ring
  have h2 : 0 ≤ sd (squares κ) := Real.sqrt_nonneg _
  have h3 : sd (squares κ) ^ 2 = ∑ t, lift (spin (whole κ) (whole κ)) t ^ 2 - lift (spin (whole κ) (whole κ)) 0 ^ 2 := by
    rw [← h1]; exact Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
  have h4 : Spread r κ ↔ (0 : ℝ) ≤ r.Bt ^ 2 - 49 * avg (squares κ) ∧
      (4476 * sd (squares κ)) ^ 2 ≤ (100 * (r.Bt ^ 2 - 49 * avg (squares κ))) ^ 2 := by
    rw [mul_pow, h3, h0]; simp only [Spread, lift]; norm_cast
  rw [h4]
  refine ⟨fun h => ?_, fun h => ⟨by linarith, pow_le_pow_left₀ (by positivity) (by linarith) 2⟩⟩
  have := (abs_le_of_sq_le_sq' h.2 (by linarith [h.1])).2
  linarith

theorem first_of_spread {r : Row} {κ : Fin 128 → ℤ} (h : Spread r κ) :
    49 * avg (squares κ) + 44.76 * sd (squares κ) ≤ r.Bt ^ 2 := spread_iff.1 h

variable {r : Row} {x : Fin 11 → Fin 256 → ℤ} {D : ℤ}

/-- The variance of polynomial `j`, times `D²`. -/
def scale (r : Row) (D : ℤ) (j : Fin 11) : ℝ := D ^ 2 * variance r (decide (5 ≤ j.val))
/-- `Γ`, by its coefficients. -/
def gamma (r : Row) (x : Fin 11 → Fin 256 → ℤ) (D : ℤ) : Elt := fun t => ∑ j, mul (lift (x j)) (conj (lift (x j))) t / scale r D j

theorem variance_pos (h : Wide r) (p : Bool) : 0 < variance r p := by
  obtain ⟨h1, h2⟩ := h
  cases p <;> omega

theorem scale_pos (h : Wide r) (hD : 0 < D) (j : Fin 11) : 0 < scale r D j := by
  have h1 : (0 : ℝ) < variance r (decide (5 ≤ j.val)) := by exact_mod_cast variance_pos h _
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
    rw [gamma, ← sum_fiberwise univ fun j : Fin 11 => decide (5 ≤ j.val), mul_sum]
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
theorem goal_le (hr : dev r ≤ 0.17) (hs : Spread r (shaped r x D)) (k : Fin 128) :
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
  exact ⟨le_max_of_le_left (by positivity), max_lt ((div_lt_one h1).2 (by exact_mod_cast h.1))
    ((div_lt_one h2).2 (by exact_mod_cast h.2))⟩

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

theorem passes_of_spread (share : Common.Vec 5 Common.Fq) (hr : dev r ≤ 0.17) (hw : Wide r) (hD : 0 < D)
    (hs : Spread r (shaped r x D)) :
    gamma r x D 0 ≤ 0.0006 ∧ Part.Passes r ⟨share, fun j t => x j t / D, shaped r x D⟩ := by
  set p : Part := ⟨share, fun j t => x j t / D, shaped r x D⟩
  have hϖ := varpi_pos
  obtain ⟨ω0, ω1⟩ := reserve_mem hw
  have first := (first_iff r p).2 (first_of_spread hs)
  have V : ∀ b, (variance r b : ℝ) = if b then (variances r).2 else (variances r).1 := fun b => by
    cases b
    · exact Int.cast_natCast _
    · show (((r.dev2 ^ 2 / r.active : ℕ) - 5592406 : ℤ) : ℝ) = _
      rw [Int.cast_sub, Int.cast_natCast]; rfl
  have eω : (p.checked r).reserve = reserve r := by simp only [reserve, V]; rfl
  have eΓ : ∀ j, (p.checked r).load j = val (fun t => gamma r x D (t.castLE (by omega))) j := fun j => by
    rw [← value_whole, whole_of_conj conj_gamma, value_re, Glaze.Checked.load]
    simp only [gamma, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e1 : (p.checked r).dev i ^ 2 = variance r (decide (5 ≤ i.val)) := by
      have := variance_pos hw (decide (5 ≤ i.val))
      have e : (if i.val < 5 then (variances r).1 else (variances r).2) = (variance r (decide (5 ≤ i.val)) : ℝ) := by
        rw [V]; by_cases h : i.val < 5 <;> simp [h, not_le.2, not_lt.1]
      show √(if i.val < 5 then (variances r).1 else (variances r).2) ^ 2 = _
      rw [e, Real.sq_sqrt (by exact_mod_cast this.le)]
    have e2 : Glaze.value ((p.checked r).poly i) j = Glaze.value (lift (x i)) j / D := by
      unfold Glaze.value
      rw [sum_div]
      exact sum_congr rfl fun k _ => by show (((x i k : ℝ) / D : ℝ) : ℂ) * _ = _; push_cast; ring
    simp only [div_mul_eq_mul_div]
    rw [← sum_div, ← value_re, value_gram, Complex.ofReal_re, e1, e2, norm_div, div_pow, div_div, scale, Complex.norm_intCast,
      sq_abs]
  have key : ∀ j, 2 ^ 120 * (p.checked r).load j + 1 / 2 - 128 * gamma r x D 0 ≤
      2 ^ 120 * (1 - reserve r) * (p.checked r).kappaSq j := fun j => by
    obtain ⟨k, hk⟩ := fold_root j
    obtain ⟨g0, g1⟩ := le_goal (x := x) (D := D) hw k
    have g2 := pow_le_pow_left₀ (by exact_mod_cast g0) (goal_le hr hs k) 2
    rw [eΓ, Glaze.Checked.kappaSq, value_kappa, hk, hk, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (load_roots hw hD k) (by positivity)).trans (g1.trans ?_)
    refine (mul_le_mul_of_nonneg_left g2 (by have := sub_pos.2 ω1; positivity)).trans_eq ?_
    show _ = _ * val (fun t => shaped r x D t) k ^ 2
    ring
  have small : gamma r x D 0 ≤ 0.0006 := by
    have m1 : avg (p.checked r).load = gamma r x D 0 := by
      have : ∀ j, (p.checked r).load j = ∑ i, (scale r D i)⁻¹ * ‖Glaze.value (lift (x i)) j‖ ^ 2 := fun j => by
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
    have m2 := avg_mono (f := fun j => (2 ^ 120 - 128 : ℝ) * 0 + 2 ^ 120 * (p.checked r).load j - 128 * gamma r x D 0)
      (g := fun j => 2 ^ 120 * (p.checked r).kappaSq j) fun j => by
        have := key j
        have : 0 ≤ reserve r * (p.checked r).kappaSq j := mul_nonneg ω0 (sq_nonneg _)
        linarith
    rw [avg_mul] at m2
    simp only [avg, mul_zero, zero_add, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at m1 m2
    have m3 : 0 ≤ sd (p.checked r).kappaSq := Real.sqrt_nonneg _
    have m4 : (p.checked r).len ^ 2 ≤ 0.17 ^ 2 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hϖ.le) hr 2
    unfold avg at first
    push_cast at m2
    linarith
  refine ⟨small, fun m hm => ?_, fun j => ?_, fun j => ?_, first⟩
  · have := congrFun (conj_whole p.kappa) m
    rw [conj, if_neg hm] at this
    show ((whole p.kappa (-m) : ℤ) : ℝ) / varpi = -(((whole p.kappa m : ℤ) : ℝ) / varpi)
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

theorem quiet (hw : Wide r) (hD : 0 < D) (hD' : D ≤ 2 ^ 32) (hV : ∀ p, variance r p ≤ 2 ^ 64) (h : gamma r x D 0 ≤ 0.0006) :
    (∀ j t, |x j t| ≤ 2 ^ 62) ∧ load r x D 0 ≤ 2 ^ 110 := by
  refine ⟨fun j t => ?_, ?_⟩
  · have a1 := single_le_sum (f := fun j => mul (lift (x j)) (conj (lift (x j))) 0 / scale r D j)
      (fun j _ => div_nonneg ((abs_nonneg _).trans (gram_le _ 0)) (scale_pos hw hD j).le) (mem_univ j)
    have a2 := a1.trans h
    have a3 := single_le_sum (f := fun k => lift (x j) k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
    have a4 : scale r D j ≤ (2 ^ 32) ^ 2 * 2 ^ 64 := by
      unfold scale
      exact_mod_cast mul_le_mul (pow_le_pow_left₀ hD.le hD' 2) (hV _) (variance_pos hw _).le (by positivity)
    rw [div_le_iff₀ (scale_pos hw hD j), gram_zero] at a2
    have : (x j t : ℝ) ^ 2 ≤ (2 ^ 62) ^ 2 := a3.trans (a2.trans (by linarith))
    exact abs_le_of_sq_le_sq (by exact_mod_cast this) (by positivity)
  · have a1 : (load r x D 0 : ℝ) - 2 ^ 120 * gamma r x D 0 ≤ 2 := (abs_le.1 (load_near hw hD 0)).2
    have : (load r x D 0 : ℝ) ≤ 2 ^ 110 := by linarith
    exact_mod_cast this

theorem load_scale {m : ℤ} (hm : 0 < m) : load r (fun j t => m * x j t) (m * D) = load r x D :=
  funext fun t => sum_congr rfl fun p _ => by
    have e : ∀ k, energy (fun j t => m * x j t) p k = m ^ 2 * energy x p k := fun k => by
      simp only [energy, spin, adjoint, mul_sum, Int.cast_id]
      exact sum_congr rfl fun j _ => sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [e, mul_left_comm, mul_pow, mul_assoc (m ^ 2), Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem spread_of_passes {p : Part} (h : p.Passes r) : Spread r p.kappa := spread_iff.2 ((first_iff r p).1 h.2.2.2)

theorem shaped_scale {m : ℤ} (hm : 0 < m) : shaped r (fun j t => m * x j t) (m * D) = shaped r x D := by
  have h1 : goal r (fun j t => m * x j t) (m * D) = goal r x D := funext fun k => by simp only [goal, load_scale hm]
  have h2 : draft r (fun j t => m * x j t) (m * D) = draft r x D := funext fun k => by simp only [draft, h1]
  exact funext fun t => by simp only [shaped, h1, h2]

theorem shape_some {κ : Fin 128 → ℤ} (h : shape r x D = some κ) : κ = shaped r x D ∧ Spread r (shaped r x D) := by
  unfold shape at h
  split_ifs at h with h'
  exact ⟨(Option.some.inj h).symm, h'.2.2⟩

theorem shape_eq (h : (∀ j t, |x j t| ≤ 2 ^ 62) ∧ load r x D 0 ≤ 2 ^ 110) (hs : Spread r (shaped r x D)) :
    shape r x D = some (shaped r x D) := if_pos ⟨h.1, h.2, hs⟩

theorem shaped_proof : Shaped := by
  intro r x D share hr hw hD
  have main := passes_of_spread (x := x) share hr hw hD
  refine ⟨⟨fun h => (main h).2, fun h => ?_⟩, fun κ hκ => ?_, fun hD' hV hs => shape_eq (quiet hw hD hD' hV (main hs).1) hs,
    fun m hm => shaped_scale hm⟩
  · exact spread_of_passes (p := ⟨share, fun j t => x j t / D, shaped r x D⟩) h
  · obtain ⟨rfl, hs⟩ := shape_some hκ
    exact (main hs).2

end Pingo.Squares
