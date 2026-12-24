import RoomLocal.Tables.Proof.Basics
/-! # The smoothed rule at the edges of the cells, and the pass rate -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
variable {b : Base} {R : ℕ}

/-! ## One cell -/
theorem exp_neg_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∑ l ∈ range 6, (-x) ^ l / l.factorial ≤ exp (-x) := by
  have := (abs_le.1 (Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 7) (by norm_num))).1
  rw [sum_range_succ, abs_neg, abs_of_nonneg h0] at this
  have e : x ^ 7 ≤ x ^ 6 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have p := pow_nonneg h0 6
  rw [show (-x) ^ 6 = x ^ 6 by ring] at this
  norm_num [Nat.factorial] at this ⊢; linarith
/-- `∫ τ^(2 i) e^(-λ τ²) dτ` over `|τ| ≤ 1/2`. -/
def evenMoment (lam : ℝ) (i : ℕ) : ℝ := ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), τ ^ (2 * i) * exp (-(lam * τ ^ 2))
theorem evenMoment_nonneg (lam : ℝ) (i : ℕ) : 0 ≤ evenMoment lam i :=
  intervalIntegral.integral_nonneg (by norm_num) fun τ _ => mul_nonneg (by rw [pow_mul]; positivity) (exp_pos _).le
theorem integral_even (k : ℕ) : ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), τ ^ (2 * k) = 1 / (4 ^ k * (2 * k + 1)) := by
  rw [integral_pow, Odd.neg_pow ⟨k, rfl⟩, pow_succ, pow_mul]; push_cast
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]; field_simp; norm_num
theorem le_evenMoment {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (i : ℕ) :
    ∑ l ∈ range 6, (-lam) ^ l / (l.factorial * 4 ^ (i + l) * (2 * i + 2 * l + 1)) ≤ evenMoment lam i := by
  have e : ∑ l ∈ range 6, (-lam) ^ l / (l.factorial * 4 ^ (i + l) * (2 * i + 2 * l + 1)) =
      ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), ∑ l ∈ range 6, (-lam) ^ l / l.factorial * τ ^ (2 * (i + l)) := by
    rw [intervalIntegral.integral_finsetSum fun l _ => by apply Continuous.intervalIntegrable; fun_prop]
    refine sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_even]; push_cast; field_simp
  rw [e]
  refine intervalIntegral.integral_mono_on (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun τ hτ => ?_
  have t : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (exp_neg_ge (x := lam * τ ^ 2) (by positivity)
    (mul_le_one₀ h1 (sq_nonneg _) t)) (by rw [pow_mul]; positivity))
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by rw [← neg_mul, mul_pow, ← pow_mul, mul_add, pow_add]; ring
theorem cell_ge (lam : ℝ) (k n : ℕ) : exp (-(lam * (k + 1 / 2) ^ 2)) * ∑ i ∈ range n, (lam * (2 * k + 1)) ^ (2 * i) / (2 * i).factorial * evenMoment lam i ≤
    ∫ x in (k : ℝ)..(k + 1), exp (-lam * x ^ 2) := by
  set c : ℝ := lam * (2 * k + 1)
  have e : ∫ x in (k : ℝ)..(k + 1), exp (-lam * x ^ 2) =
      exp (-(lam * (k + 1 / 2) ^ 2)) * ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), exp (-(c * τ)) * exp (-(lam * τ ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_add_left (fun x => exp (-lam * x ^ 2)) (a := -(1 / 2)) (b := 1 / 2) ((k : ℝ) + 1 / 2)
    rw [show (k : ℝ) + 1 / 2 + -(1 / 2) = k by ring, show (k : ℝ) + 1 / 2 + 1 / 2 = k + 1 by ring] at this
    rw [← this]
    congr 1; funext τ; rw [← exp_add, ← exp_add]; congr 1; simp only [c]; ring
  have flip := intervalIntegral.integral_comp_neg (fun τ : ℝ => exp (-(c * τ)) * exp (-(lam * τ ^ 2))) (a := -(1 / 2)) (b := 1 / 2)
  simp only [neg_neg, mul_neg, neg_sq] at flip
  have i1 : IntervalIntegrable (fun τ : ℝ => exp (-(c * τ)) * exp (-(lam * τ ^ 2))) volume (-(1 / 2)) (1 / 2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun τ : ℝ => exp (c * τ) * exp (-(lam * τ ^ 2))) volume (-(1 / 2)) (1 / 2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have even : ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), exp (-(c * τ)) * exp (-(lam * τ ^ 2)) =
      ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), cosh (c * τ) * exp (-(lam * τ ^ 2)) := by
    have : (fun τ : ℝ => cosh (c * τ) * exp (-(lam * τ ^ 2))) =
        fun τ => (exp (c * τ) * exp (-(lam * τ ^ 2)) + exp (-(c * τ)) * exp (-(lam * τ ^ 2))) / 2 := by
      funext τ; rw [cosh_eq]; ring
    rw [this, intervalIntegral.integral_div, intervalIntegral.integral_add i2 i1, flip]; ring
  rw [e, even]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  simp only [evenMoment, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun l _ => by apply Continuous.intervalIntegrable; fun_prop]
  refine intervalIntegral.integral_mono_on (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun τ _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (sum_le_hasSum (range n) (fun i _ => by rw [pow_mul]; positivity)
    (Real.hasSum_cosh (c * τ))) (exp_pos _).le)
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_pow c τ]; ring
theorem coefTerm_mem (a i l : ℕ) {d : ℕ} (hd : 0 < d) :
    let x : ℝ := 2 ^ 320 * (a / d) ^ (2 * i) / (2 * i).factorial * ((a / d) ^ l / (l.factorial * 4 ^ (i + l) * (2 * i + 2 * l + 1)))
    (coefTerm a d i l : ℝ) ≤ x ∧ x ≤ coefTerm a d i l + 1 := by
  intro x
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : x = ((2 ^ 320 * a ^ (2 * i + l) : ℕ) : ℝ) / (d ^ (2 * i + l) * (l.factorial * 4 ^ (i + l) * (2 * i + 2 * l + 1) * (2 * i).factorial) : ℕ) := by
    simp only [x, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, div_pow, pow_add (a : ℝ), pow_add (d : ℝ)]
    generalize (2 : ℝ) ^ 320 = T; field_simp
  rw [e]
  exact ⟨Nat.cast_div_le, (lt_div_succ _ (by positivity)).trans_eq (by rw [Nat.cast_add, Nat.cast_one]; rfl)⟩
theorem coef_le {a d : ℕ} (hd : 0 < d) (h : a ≤ d) (i : ℕ) :
    (coef a d i : ℝ) ≤ 2 ^ 320 * (a / d) ^ (2 * i) / (2 * i).factorial * evenMoment (a / d) i := by
  have l := le_evenMoment (lam := a / d) (by positivity) (div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)) i
  have n := evenMoment_nonneg (a / d) i
  have t0 := (coefTerm_mem a i 0 hd).1; have t1 := (coefTerm_mem a i 1 hd).2; have t2 := (coefTerm_mem a i 2 hd).1
  have t3 := (coefTerm_mem a i 3 hd).2; have t4 := (coefTerm_mem a i 4 hd).1; have t5 := (coefTerm_mem a i 5 hd).2
  have T0 : 0 ≤ (2 : ℝ) ^ 320 * (a / d) ^ (2 * i) / (2 * i).factorial :=
    div_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (Nat.cast_nonneg _)
  generalize (2 : ℝ) ^ 320 * (a / d) ^ (2 * i) / (2 * i).factorial = T at *
  have m := mul_le_mul_of_nonneg_left l T0
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, mul_add, Odd.neg_pow (show Odd 1 by decide), Odd.neg_pow (show Odd 3 by decide),
    Odd.neg_pow (show Odd 5 by decide), Even.neg_pow (show Even 0 by decide), Even.neg_pow (show Even 2 by decide),
    Even.neg_pow (show Even 4 by decide), neg_div, mul_neg] at m
  simp only [mul_add] at t0 t1 t2 t3 t4 t5
  unfold coef
  rcases le_total (coefTerm a d i 1 + coefTerm a d i 3 + coefTerm a d i 5 + 3) (coefTerm a d i 0 + coefTerm a d i 2 + coefTerm a d i 4) with c | c
  · rw [Nat.cast_sub c]; simp only [Nat.cast_add (R := ℝ) (coefTerm ..), Nat.cast_add (R := ℝ) (_ + _), Nat.cast_ofNat]; linarith
  · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; positivity
theorem hornerN_eq (t : ℕ) (l : List ℕ) : hornerN t l = Nat.ofDigits t l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Nat.ofDigits_cons, ← ih]; rfl
theorem lowFrom_cons (β : List ℕ) (e : ℕ) (l : List ℕ) (k : ℕ) :
    lowFrom β (e :: l) k = ((e * hornerN (k * k) β) >>> 320) :: lowFrom β l (k + 2) :=
  (force_eq (k * k) fun t => force ((e * hornerN t β) >>> 320) fun x => force (k + 2) fun k' => x :: lowFrom β l k').trans
    ((force_eq _ fun x => force (k + 2) fun k' => x :: lowFrom β l k').trans (force_eq ..))
theorem lowFrom_length (β l : List ℕ) (k : ℕ) : (lowFrom β l k).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons e l ih => rw [lowFrom_cons, List.length_cons, ih, List.length_cons]
theorem lowFrom_getD (β l : List ℕ) (k j : ℕ) :
    (lowFrom β l k).getD j 0 = (l.getD j 0 * hornerN ((k + 2 * j) * (k + 2 * j)) β) >>> 320 := by
  induction l generalizing k j with
  | nil => simp [lowFrom]
  | cons e l ih =>
    rw [lowFrom_cons]
    cases j with
    | zero => rfl
    | succ j => rw [List.getD_cons_succ, List.getD_cons_succ, ih, show k + 2 + 2 * j = k + 2 * (j + 1) by ring]
theorem lowMass_length (a d K : ℕ) : (lowMass a d K).length = K := by
  simp only [lowMass, forceL_eq, force_eq, lowFrom_length, chain_length]
theorem lowMass_le {a d K j : ℕ} (hd : 0 < d) (h : 2 * a ≤ d) (hj : j < K) :
    ((lowMass a d K).getD j 0 : ℝ) ≤ S1 * ∫ x in (j : ℝ)..(j + 1), exp (-(a / d : ℝ) * x ^ 2) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have q := neg_le (n := 24) S1_pos hd h (by norm_num)
  have e := neg_le (n := 24) (a := a) (d := 4 * d) S1_pos (by positivity) (by omega) (by norm_num)
  rw [S1_cast] at q e
  have c := chain_le q e q hj
  simp only [lowMass, forceL_eq, force_eq]
  rw [lowFrom_getD, Nat.shiftRight_eq_div_pow, hornerN_eq, ofDigits_sum _ _ (N := 9) (by simp)]
  refine Nat.cast_div_le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cell_ge (a / d) j 9) (Nat.cast_nonneg _))
  rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_sum, ← mul_assoc, mul_assoc _ (∑ i ∈ range 9, _), sum_mul]
  refine mul_le_mul (c.trans_eq ?_) (sum_le_sum fun i hi => ?_) (by positivity) (by positivity)
  · rw [S1_cast]; congr 2; push_cast; field_simp; ring
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (mem_range.1 hi), Option.map_some, Option.getD_some, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (coef_le hd (by omega) i) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← sq, ← pow_mul, mul_pow]; push_cast
    generalize (2 : ℝ) ^ 320 = T; rw [add_comm (1 : ℝ)]; ring
theorem le_total' {a d : ℕ} (ha : 0 < a) : S1 * √(π / (a / d)) ≤ total a d := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h := (Nat.cast_le (α := ℝ)).2 (le_sqrtHi (S1 ^ 2 * 314159265358979323847 * d / (10 ^ 20 * a) + 1))
  have l := lt_div_succ (S1 ^ 2 * 314159265358979323847 * d) (c := 10 ^ 20 * a) (by positivity)
  refine abs_le_of_sq_le_sq' (le_trans ?_ (l.trans (h.trans_eq (Nat.cast_pow ..)))) (Nat.cast_nonneg _) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, le_div_iff₀ (by positivity)]; push_cast
  have : (S1 : ℝ) ^ 2 * (π * d / a) * (100000000000000000000 * a) = S1 ^ 2 * (π * 100000000000000000000) * d := by field_simp
  rw [this]; gcongr; linarith [Real.pi_lt_d20]

/-! ## All cells -/
theorem padded_getD (h : Shape b) (K j : ℕ) : (padded b.tab K).getD j 0 = b.tab.getD (min ((j : ℤ) - K).toNat (20 * b.m + 1)) 0 := by
  have len := h.len
  unfold padded
  rcases lt_or_ge j K with x | x
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa), List.getD_replicate _ x, show min ((j : ℤ) - K).toNat (20 * b.m + 1) = 0 by omega]
  rcases lt_or_ge j (K + (20 * b.m + 2)) with y | y
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simpa), List.length_replicate]
    congr 1; omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), show min ((j : ℤ) - K).toNat (20 * b.m + 1) = 20 * b.m + 1 by omega, h.last]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem Shape.m_pos (h : Shape b) : 0 < b.m := by rcases h.m with e | e <;> omega

theorem smoothed_spec (h : Shape b) {s : ℝ} {a d K : ℕ} (hs : 0 < s) (e : (1 / (b.m * s)) ^ 2 / 2 = a / d) (ha : 0 < a) (h1 : 2 * a ≤ d) (h2 : d ≤ 1000 * a)
    (hK : K ≤ 1000) : ∃ C Z τ : ℕ, (∀ (α : Type) (k : ℕ → ℕ → ℕ → α), smoothed b.tab a d K k = k C Z τ) ∧ Z ≤ τ ∧ 0 < τ ∧ ∀ i ≤ 20 * b.m,
      (digit C i : ℝ) / (2 ^ 63 * τ) ≤ smoothM b.row s (i / b.m - 10) ∧
        smoothM b.row s (i / b.m - 10) ≤ (digit C i + 2 ^ 63 * (τ - Z : ℕ)) / (2 ^ 63 * τ) := by
  have m0 := h.m_pos
  have mr : (0 : ℝ) < b.m := by exact_mod_cast m0
  have hd : 0 < d := by omega
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have s1 : (0 : ℝ) < S1 := by exact_mod_cast S1_pos
  set μ := lowMass a d K
  set ker := μ.reverse ++ μ
  set c : ℝ := 1 / (b.m * s)
  have c0 : 0 < c := by positivity
  set τ0 : ℝ := S1 * √(π / (a / d))
  have t0 : 0 < τ0 := by positivity
  have tτ : τ0 ≤ total a d := le_total' ha
  have len : μ.length = K := lowMass_length ..
  have klen : ker.length = 2 * K := by simp [ker, len]; omega
  have ksum : ker.sum = 2 * sumL μ 0 := by rw [sumL_eq, List.sum_append, List.sum_reverse]; omega
  have one {j : ℕ} (hj : j < K) : (μ.getD j 0 : ℝ) / τ0 ≤ cellMass c j := by
    rw [AllLive.Witness.cellMass_eq c0, e, div_le_iff₀ t0]
    refine (lowMass_le hd h1 hj).trans_eq ?_
    have : c / √(2 * π) * √(π / (a / d)) = 1 := by
      rw [← e, ← Real.sqrt_sq c0.le, ← Real.sqrt_div (sq_nonneg _), Real.sq_sqrt (sq_nonneg _), ← Real.sqrt_mul (by positivity), Real.sqrt_eq_one]
      field_simp
    simp only [τ0, Int.cast_natCast]
    linear_combination (-(S1 : ℝ) * ∫ x in (j : ℝ)..(j + 1), exp (-(a / d : ℝ) * x ^ 2)) * this
  have cell {j : ℕ} (hj : j < 2 * K) : (ker.getD j 0 : ℝ) / τ0 ≤ cellMass c (j - K) := by
    rcases lt_or_ge j K with x | x
    · rw [List.getD_append _ _ _ _ (by simpa [len]), List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
        ← List.getD_eq_getElem?_getD, len, show (j : ℤ) - K = -((K - 1 - j : ℕ) : ℤ) - 1 by omega, AllLive.Witness.cellMass_neg c0]
      exact one (by omega)
    · rw [List.getD_append_right _ _ _ _ (by simpa [len]), List.length_reverse, len, show (j : ℤ) - K = ((j - K : ℕ) : ℤ) by omega]
      exact one (by omega)
  have inj : Set.InjOn (fun j : ℕ => (j : ℤ) - K) (range (2 * K)) := fun x _ y _ e => by simpa using e
  have encl (t : ℝ) (ht : τ0 ≤ t) (i : ℕ) :
      ∑ j ∈ range (2 * K), ext b.row (i + (j - K) + 1) * (ker.getD j 0 / t) ≤ smoothM b.row s (i / b.m - 10) ∧
      smoothM b.row s (i / b.m - 10) ≤ ∑ j ∈ range (2 * K), ext b.row (i + (j - K) + 1) * (ker.getD j 0 / t) + (1 - ker.sum / t) := by
    have := AllLive.Witness.smooth_encl (r := b.row) m0 hs i ((range (2 * K)).image fun j : ℕ => (j : ℤ) - K)
      (fun k => ker.getD (k + K).toNat 0 / t) fun k hk => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
        rw [sub_add_cancel, Int.toNat_natCast]
        exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) t0 ht).trans (cell (mem_range.1 hj))
    simp only [sum_image inj, sub_add_cancel, Int.toNat_natCast] at this
    rw [← sum_div, ← Nat.cast_sum, ← klen, sum_getD, klen] at this
    exact this
  have Z0 : (ker.sum : ℝ) ≤ τ0 := by
    have := encl τ0 le_rfl 0
    exact (div_le_one t0).1 (by linarith [this.1, this.2])
  have small : 2 ^ 63 * ker.sum < 2 ^ 192 := by
    have r : √(π / (a / d)) ≤ 64 := Real.sqrt_le_iff.2 ⟨by norm_num, by
      have : (d : ℝ) ≤ 1000 * a := by exact_mod_cast h2
      rw [div_div_eq_mul_div, div_le_iff₀ a0]; nlinarith [Real.pi_lt_d2]⟩
    have : (ker.sum : ℝ) ≤ (2 ^ 102 : ℕ) := Z0.trans ((mul_le_mul_of_nonneg_left r s1.le).trans_eq (by rw [S1_cast]; norm_num))
    have : ker.sum ≤ 2 ^ 102 := by exact_mod_cast this
    omega
  have Zτ : 2 * sumL μ 0 ≤ total a d := by rw [← ksum]; exact_mod_cast Z0.trans tτ
  have τp : (0 : ℝ) < total a d := t0.trans_le tτ
  refine ⟨corr (padded b.tab K).tail ker, 2 * sumL μ 0, total a d, fun α k => by simp only [smoothed, forceL_eq, force_eq]; rfl, Zτ,
    by exact_mod_cast τp, fun i _ => ?_⟩
  have dg : (digit (corr (padded b.tab K).tail ker) i : ℝ) / (2 ^ 63 * total a d) =
      ∑ j ∈ range (2 * K), ext b.row (i + (j - K) + 1) * (ker.getD j 0 / total a d) := by
    have mem : ∀ x ∈ (padded b.tab K).tail, x ≤ 2 ^ 63 := fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_tail hx)
      rw [← List.getD_eq_getElem _ 0, padded_getD h]; exact getD_le h.le _
    rw [digit_corr mem small (by have := h.len; rcases h.m with e | e <;> simp [padded] <;> omega) (by omega), klen, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem?_getD (l := List.tail _), List.getElem?_tail, ← List.getD_eq_getElem?_getD, padded_getD h, AllLive.Witness.ext, h.entry_eq,
      show ((i + j + 1 : ℕ) : ℤ) - K = i + (j - K) + 1 by omega, Nat.cast_mul]
    show _ = ((b.tab.getD (min (i + (j - K) + 1 : ℤ).toNat (20 * b.m + 1)) 0 : ℕ) : ℝ) / 2 ^ 63 * _
    field_simp
  obtain ⟨lo, hi⟩ := encl _ tτ i
  refine ⟨dg ▸ lo, hi.trans_eq ?_⟩
  rw [add_div, dg, Nat.cast_sub Zτ, ← ksum]; field_simp
theorem rate_mem (h : Shape b) : ((rate b.m b.tab).1 : ℝ) ≤ S1 * b.row.p ∧ S1 * b.row.p ≤ (rate b.m b.tab).2 := by
  have m0 := h.m_pos
  have mr : (0 : ℝ) < b.m := by exact_mod_cast m0
  have s1 : (0 : ℝ) < S1 := by exact_mod_cast S1_pos
  obtain ⟨C, Z, τ, e, -, τ0, enc⟩ := smoothed_spec h (s := 1) (a := 1) (d := 2 * b.m ^ 2) (K := 10 * b.m) one_pos
    (by push_cast; field_simp) one_pos (by nlinarith) (by rcases h.m with e | e <;> rw [e] <;> norm_num) (by rcases h.m with e | e <;> omega)
  obtain ⟨lo, hi⟩ := enc (10 * b.m) (by omega)
  have p : smoothM b.row 1 (((10 * b.m : ℕ) : ℝ) / b.m - 10) = b.row.p := by
    rw [show ((10 * b.m : ℕ) : ℝ) / b.m - 10 = 0 by push_cast; field_simp; ring]
    simp only [smoothM, zero_add, one_mul]; rfl
  rw [p] at lo hi
  rw [rate, e, force_eq]
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (_ : ℝ) (S1 : ℝ), mul_div_assoc]; exact mul_le_mul_of_nonneg_left lo s1.le
  · refine le_trans ?_ (lt_div_succ _ (by positivity))
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (_ + _ : ℝ) (S1 : ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi s1.le
theorem variation_le : ∀ (l : List ℕ) (n : ℕ), n + 1 ≤ l.length → ∑ j ∈ range n, |(l.getD (j + 1) 0 : ℝ) - l.getD j 0| ≤ variationN l
  | _, 0, _ => by simp
  | [], _ + 1, h => by simp at h
  | [_], _ + 1, h => by simp at h
  | x :: y :: l, n + 1, h => by
    have := variation_le (y :: l) n (by simpa using h)
    rw [sum_range_succ', variationN]
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
    have e : |(y : ℝ) - x| = ((x - y + (y - x) : ℕ) : ℝ) := by
      rcases le_total x y with c | c
      · rw [Nat.sub_eq_zero_of_le c, zero_add, Nat.cast_sub c, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast c))]
      · rw [Nat.sub_eq_zero_of_le c, add_zero, Nat.cast_sub c, abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast c)), neg_sub]
    rw [Nat.cast_add, ← e]; linarith
theorem fit_of (h : baseOk b R = true) : Fit b R := by
  simp only [baseOk, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨m, b0, b1, v0, v1, len, le, last, plo, phi, lo, hi, var, var', top⟩ := h
  have sh : Shape b := ⟨m, len, le, last⟩
  obtain ⟨p0, p1⟩ := rate_mem sh
  refine ⟨sh, ⟨b0, b1⟩, ⟨v0, v1⟩, le_trans (by exact_mod_cast plo) p0, p1.trans (by exact_mod_cast phi), lo, hi, ?_, var', top⟩
  refine le_trans (le_of_eq ?_) ((variation_le b.tab (20 * b.m + 1) len.ge).trans (by exact_mod_cast var))
  rw [variation, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [jump, sh.entry_eq, sh.entry_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63), div_mul_cancel₀ _ (by positivity)]
end RoomLocal.Tables.Proof
