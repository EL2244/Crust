import RimeEarned.Statement.NoCheck
import RimeCapped.Proof.Any.Check.Tilt
/-! # One vector whose coefficients have the generating functions of real Gaussians, or less -/
noncomputable section
namespace RimeEarned.Bare
open Classical Finset MeasureTheory Real Common Common.Spectrum RimeCapped Row RimeCapped.Check RimeCapped.Any.Check
open scoped ENNReal
variable {ρ : Row} {X : Type} {P : PMF X} {φ : X → Centre}

/-- All exponentials of linear forms have at most their mean for a real Gaussian of the row's widths. -/
def Sub (ρ : Row) (P : PMF X) (φ : X → Centre) : Prop := Tilt P (fun x => coords (φ x)) (both (ρ.σ1 ^ 2) (ρ.σ2 ^ 2)) (fun _ => 0) 1

theorem tilt_widen {ι : Type} [Fintype ι] {ψ : X → ι → ℝ} {v v' : ι → ℝ} {C : ℝ≥0∞} (h : Tilt P ψ v (fun _ => 0) C) (e : ∀ i, v i ≤ v' i) :
    Tilt P ψ v' (fun _ => 0) C := fun u => (h u).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
  (prod_le_prod₀ (fun i _ => normalTilt_nonneg ..) fun i _ => by
    simp only [normalTilt, mul_zero, zero_mul, add_zero, sqrt_one, inv_one, one_mul, mul_one]
    exact exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (e i) (sq_nonneg _)) zero_le_two))) _)
theorem tiltAt_grid {s : ℝ} (hs : s ≠ 0) (w : ℝ) : TiltAt (gauss (1024 * s)) (fun z => w * (z / 1024)) (w ^ 2 * s ^ 2) 0 1 := fun u => by
  have := Gauss.mgf_le (s := 1024 * s) (by positivity) (u * w / 1024)
  simp only [normalTilt, mul_zero, zero_mul, add_zero, sqrt_one, inv_one, one_mul, mul_one, neg_zero, zero_add]
  convert this using 4 with z <;> ring_nf
theorem tiltAt_stock (w : ℝ) : TiltAt (interval (-4) 8) (fun z => w * z) (w ^ 2 * (20 / 3)) 0 1 := by
  have := tiltAt_nine (w := w) (μ := 0) (m := 0) le_rfl (by simp) (by norm_num)
  norm_num [nineVar] at this
  exact this

theorem nu_squares (U : Unchecked ρ) (I : Places ρ.m) (c : Challenge) :
    ∃ L : Fin (5 * 256) ⊕ Place → Centre →ₗ[ℝ] ℝ, ∀ y, ρ.χ * nu I c y ^ 2 = ∑ k, L k y ^ 2 / 2 := by
  obtain ⟨V, vA, vB, -, -, χ⟩ := U.positive
  have v (p : Place) : 0 < var I p := by unfold var; split_ifs <;> assumption
  refine ⟨Sum.elim (fun i => √(2 * ρ.χ / ρ.V1) • (LinearMap.proj i ∘ₗ .fst .. ∘ₗ shiftMap ρ c))
    fun p => √(2 * ρ.χ / var I p) • (LinearMap.proj p ∘ₗ .snd .. ∘ₗ shiftMap ρ c), fun y => ?_⟩
  rw [nu, Row.inner, sq_sqrt (add_nonneg (sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) V.le)
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (v p).le)), Fintype.sum_sum_type, mul_add, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun p _ => ?_)
  · show _ = (√(2 * ρ.χ / ρ.V1) * (ρ.shift c y).1 i) ^ 2 / 2
    rw [mul_pow, sq_sqrt (by positivity)]; ring
  · show _ = (√(2 * ρ.χ / var I p) * (ρ.shift c y).2 p) ^ 2 / 2
    rw [mul_pow, sq_sqrt (by have := v p; positivity)]; ring
theorem excess_zero (U : Unchecked ρ) (x : Centre) : ρ.excess x = 0 := by
  obtain ⟨-, a, b, c⟩ := U.none
  simp [excess, a, b, c]

theorem moment [Countable X] (U : Unchecked ρ) (h : Sub ρ P φ) {I : Places ρ.m} {c : Challenge} (hc : Admissible I c) :
    mean P (fun x => .ofReal (exp (ρ.χ * nu I c (φ x) ^ 2))) ≤ .ofReal (exp ρ.Ω0) := by
  obtain ⟨-, -, -, σ1, σ2, -⟩ := U.positive
  obtain ⟨-, t1, t2, -⟩ := U.none
  obtain ⟨L, hL⟩ := nu_squares U I c
  have h' : Tilt P (fun x => coords (φ x)) (both (ρ.σ1 ^ 2) (ρ.σ2 ^ 2)) (both ρ.ϑ1 ρ.ϑ2) 1 := by
    rwa [show both ρ.ϑ1 ρ.ϑ2 = fun _ => 0 from funext (by rintro (i | i); exacts [t1, t2])]
  have := squares (h := fun y => -ρ.excess y) (by unfold excess RimeCapped.energy; fun_prop)
    (fun l => l.continuous_of_finiteDimensional.measurable) (linear_of_tilt σ1 σ2 t1.ge t2.ge h') L univ 0
  simp only [LinearMap.zero_apply, add_zero, ← hL, neg_add_eq_sub, one_mul] at this
  refine le_trans (le_of_eq ?_) (this.trans hc)
  simp only [excess_zero U, sub_zero]

/-- The pair is admitted, and its shift on x is longer than ν. -/
abbrev Long (ρ : Row) (x : Centre) (ν : ℝ) (y : Places ρ.m × Challenge) : Prop := ρ.admits y.1 y.2 ∧ ν < nu y.1 y.2 x
theorem long_pair [Countable X] (U : Unchecked ρ) (h : Sub ρ P φ) {ν : ℝ} (hν : 0 ≤ ν) (y : Places ρ.m × Challenge) :
    mean P (fun x => ind (Long ρ (φ x) ν y)) ≤ .ofReal (meanRate ρ ν) := by
  by_cases a : ρ.admits y.1 y.2
  · have χ := U.positive.2.2.2.2.2
    calc _ ≤ mean P fun x => .ofReal (exp (-(ρ.χ * ν ^ 2))) * .ofReal (exp (ρ.χ * nu y.1 y.2 (φ x) ^ 2)) :=
          mean_mono _ fun x _ => by
            by_cases hx : Long ρ (φ x) ν y
            · rw [ind_pos hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal, one_le_exp_iff]
              linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν hx.2.le 2) χ.le]
            · simp [ind_neg hx]
      _ ≤ .ofReal (exp (-(ρ.χ * ν ^ 2))) * .ofReal (exp ρ.Ω0) := by
          rw [mean_mul]; exact mul_le_mul_right (moment U h (U.admits _ _ a)) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, meanRate, neg_add_eq_sub]
          exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (ρ.Ω0 - ρ.χ * ν ^ 2)])
  · simp [Long, a]
theorem card_pairs_eq (ρ : Row) : (Fintype.card (Places ρ.m) * #Ball : ℝ) = #((univ : Finset (Places ρ.m)) ×ˢ Ball) := by
  rw [card_product, card_univ, Nat.cast_mul]
theorem share_le_one (E : Places ρ.m × Challenge → Prop) : share ρ E ≤ 1 := by
  rw [share, card_pairs_eq]
  exact div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le ..)) (Nat.cast_nonneg _)
theorem long_share [Countable X] (U : Unchecked ρ) (h : Sub ρ P φ) {ν : ℝ} (hν : 0 ≤ ν) :
    mean P (fun x => .ofReal (share ρ (Long ρ (φ x) ν))) ≤ .ofReal (meanRate ρ ν) := by
  set S : Finset (Places ρ.m × Challenge) := univ ×ˢ Ball with hS
  have card : (Fintype.card (Places ρ.m) * #Ball : ℝ) = #S := card_pairs_eq ρ
  rcases S.eq_empty_or_nonempty with e | e
  · have zero (E) : share ρ E = 0 := by rw [share, card, e, card_empty, Nat.cast_zero, div_zero]
    simp only [zero, ENNReal.ofReal_zero, mean_const, zero_le]
  have pos : (0 : ℝ) < #S := Nat.cast_pos.2 e.card_pos
  have e' (x : X) : .ofReal (share ρ (Long ρ (φ x) ν)) = (#S : ℝ≥0∞)⁻¹ * ∑ y ∈ S, ind (Long ρ (φ x) ν y) := by
    rw [share, card, ← hS, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, card_filter]
    simp only [ind, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr!
  simp only [e']
  rw [mean_mul, mean_sum]
  refine (mul_le_mul_right (sum_le_card_nsmul S _ _ fun y _ => long_pair U h hν y) _).trans_eq ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 e.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
theorem level_nonneg (U : Unchecked ρ) : ∀ z ≤ ρ.Z, 0 ≤ ρ.level z
  | 0, _ => U.levels.1
  | z + 1, h => (level_nonneg U z (by omega)).trans (U.levels.2 z h)
theorem meanRate_pos (ρ : Row) (ν : ℝ) : 0 < meanRate ρ ν := by unfold meanRate; positivity
/-- Markov's inequality at one level. At the rate 1 the event is empty. -/
theorem one_level [Countable X] (U : Unchecked ρ) (h : Sub ρ P φ) (b : ℕ) {z : ℕ} (hz : z ≤ ρ.Z) :
    mean P (fun x => ind (rate ρ b z < share ρ (Long ρ (φ x) (ρ.level z)))) ≤ .ofReal (1 / 2 ^ b) := by
  have r := meanRate_pos ρ (ρ.level z)
  have hp : 0 < 2 ^ b * meanRate ρ (ρ.level z) := by positivity
  rw [show (1 / 2 ^ b : ℝ) = meanRate ρ (ρ.level z) / (2 ^ b * meanRate ρ (ρ.level z)) by field_simp, ENNReal.ofReal_div_of_pos hp,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hp).ne') (.inl ENNReal.ofReal_ne_top), ← mean_mul_const]
  refine le_trans (mean_mono _ fun x _ => ?_) (long_share U h (level_nonneg U z hz))
  by_cases hx : rate ρ b z < share ρ (Long ρ (φ x) (ρ.level z))
  · rw [ind_pos hx, one_mul]
    exact ENNReal.ofReal_le_ofReal ((min_lt_iff.1 hx).resolve_left (not_lt.2 (share_le_one _))).le
  · simp [ind_neg hx]
theorem mild [Countable X] (U : Unchecked ρ) (h : Sub ρ P φ) (b : ℕ) : mean P (fun x => ind ¬ Mild ρ b (φ x)) ≤ .ofReal ((ρ.Z + 1) / 2 ^ b) := by
  refine (mean_ind_mono _ (E' := fun x => ∃ z ∈ range (ρ.Z + 1), rate ρ b z < share ρ (Long ρ (φ x) (ρ.level z))) fun x _ hx => ?_).trans
    ((mean_ind_exists_le _ _ fun z x => rate ρ b z < share ρ (Long ρ (φ x) (ρ.level z))).trans
      ((sum_le_card_nsmul _ _ _ fun z hz => one_level U h b (Nat.lt_succ_iff.1 (mem_range.1 hz))).trans_eq ?_))
  · by_contra n
    exact hx fun z hz => not_lt.1 fun lt => n ⟨z, mem_range.2 (Nat.lt_succ_iff.2 hz), lt⟩
  · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring

/-! ## Twenty deviations -/
theorem one_tail {σ : Coord → ℝ} (hσ : ∀ c, 0 < σ c) (h : Tilt P (fun x => coords (φ x)) (fun c => σ c ^ 2) (fun _ => 0) 1) (c : Coord) :
    mean P (fun x => ind (20 * σ c ≤ |coords (φ x) c|)) ≤ .ofReal (2 * exp (-200)) := by
  have s := hσ c
  have one (e : ℝ) (he : e ^ 2 = 1) : mean P (fun x => ind (20 * σ c ≤ e * coords (φ x) c)) ≤ .ofReal (exp (-200)) := by
    have := h (Pi.single c (20 / σ c * e))
    refine (Gauss.chernoff P (fun x => e * coords (φ x) c) (l := 20 / σ c) (K := 200) (by positivity) ?_).trans_eq ?_
    · convert this using 4 with x
      · rw [sum_eq_single c (fun d _ hd => by simp [Pi.single_eq_of_ne hd]) (by simp)]; simp; ring
      · rw [one_mul, prod_eq_single c (fun d _ hd => by simp [Pi.single_eq_of_ne hd, normalTilt]) (by simp)]
        simp only [normalTilt, Pi.single_eq_same, mul_zero, zero_mul, add_zero, sqrt_one, inv_one, one_mul, mul_one, mul_pow, he]
        congr 2; field_simp; norm_num
    · congr 2; field_simp; norm_num
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  simpa using le_abs.1 hx
theorem exp_small : 2816 * (2 * exp (-200)) ≤ (1 / 2 ^ 275 : ℝ) := by
  have : (2 : ℝ) ^ 288 ≤ exp 200 := by
    calc (2 : ℝ) ^ 288 = (2 ^ 36) ^ 8 := by rw [← pow_mul]
      _ ≤ (exp 1 ^ 25) ^ 8 := by gcongr; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 25)
      _ = _ := by rw [← pow_mul, ← exp_nat_mul]; norm_num
  have e : exp (-200) ≤ 1 / 2 ^ 288 := by rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) this
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e zero_le_two) (by norm_num)).trans ?_
  rw [show (2 : ℝ) ^ 288 = 2 ^ 13 * 2 ^ 275 by rw [← pow_add]]
  generalize hy : (2 : ℝ) ^ 275 = y
  have : 0 < y := hy ▸ by positivity
  field_simp; norm_num
theorem range (σ1 : 0 < ρ.σ1) (σ2 : 0 < ρ.σ2) (h : Sub ρ P φ) : mean P (fun x => ind ¬ InRange ρ (φ x)) ≤ .ofReal (1 / 2 ^ 275) := by
  have h' : Tilt P (fun x => coords (φ x)) (fun c => both ρ.σ1 ρ.σ2 c ^ 2) (fun _ => 0) 1 := by
    rwa [show (fun c => both ρ.σ1 ρ.σ2 c ^ 2) = both (ρ.σ1 ^ 2) (ρ.σ2 ^ 2) from funext (by rintro (c | c) <;> rfl)]
  refine (mean_ind_mono _ (E' := fun x => ∃ c ∈ (univ : Finset Coord), 20 * both ρ.σ1 ρ.σ2 c ≤ |coords (φ x) c|) fun x _ hx => ?_).trans
    ((mean_ind_exists_le _ _ fun c x => 20 * both ρ.σ1 ρ.σ2 c ≤ |coords (φ x) c|).trans
      ((sum_le_card_nsmul _ _ _ fun c _ => one_tail (by rintro (c | c); exacts [σ1, σ2]) h' c).trans ?_))
  · by_contra n
    exact hx ⟨fun i => (not_le.1 fun l => n ⟨.inl i, mem_univ _, l⟩).le, fun p => (not_le.1 fun l => n ⟨.inr p, mem_univ _, l⟩).le⟩
  · rw [card_univ, show Fintype.card Coord = 2816 by simp only [Fintype.card_sum, Fintype.card_fin], nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast exp_small)
end RimeEarned.Bare
