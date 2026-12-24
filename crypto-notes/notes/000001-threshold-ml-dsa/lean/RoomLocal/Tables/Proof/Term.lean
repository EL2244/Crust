import RoomLocal.Tables.Proof.Basics
import AllLive.Witness.SharpSumCuts
/-! # The mean of a power of a rising step function at `k/80 + ρ |ξ|` -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (cellMass_eq cellMass_neg pdf0 step_stein stepAt integrable_step integrable_pow)
open ProbabilityTheory

attribute [local irreducible] S mask negHi sqrtHi sqrtLo chain corr digit
theorem running_cons (a c G : ℕ) (l l' : List ℕ) : running (a :: l) (c :: l') G =
    max G (min S (max a c + 2 ^ 24)) :: running l l' (max G (min S (max a c + 2 ^ 24))) := by
  simp only [running, force_eq, maxN_eq, minN_eq]; rfl
theorem running_length : ∀ (l l' : List ℕ) (G : ℕ), (running l l' G).length = min l.length l'.length
  | [], _, _ => by simp [running]
  | _ :: _, [], _ => rfl
  | a :: l, c :: l', G => by rw [running_cons, List.length_cons, running_length]; simp [Nat.succ_min_succ]
theorem running_mem : ∀ (l l' : List ℕ) (G n : ℕ), G ≤ S → G ≤ (running l l' G).getD n S ∧ (running l l' G).getD n S ≤ S ∧
    (running l l' G).getD n S ≤ (running l l' G).getD (n + 1) S
  | [], _, _, _, h => ⟨h, le_rfl, le_rfl⟩
  | _ :: _, [], _, _, h => ⟨h, le_rfl, le_rfl⟩
  | a :: l, c :: l', G, n, h => by
    have h' : max G (min S (max a c + 2 ^ 24)) ≤ S := max_le h (min_le_left ..)
    rw [running_cons]
    cases n with
    | zero => exact ⟨le_max_left .., h', (running_mem l l' _ 0 h').1⟩
    | succ n => exact ⟨(le_max_left ..).trans (running_mem l l' _ n h').1, (running_mem l l' _ n h').2⟩
theorem running_mono (l l' : List ℕ) : Monotone fun n => (running l l' 0).getD n S :=
  monotone_nat_of_le_succ fun n => (running_mem l l' 0 n (Nat.zero_le _)).2.2
theorem running_at : ∀ (l l' : List ℕ) (G i : ℕ), i < (running l l' G).length →
    min S (max (l.getD i 0) (l'.getD i 0) + 2 ^ 24) ≤ (running l l' G).getD i S
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, c :: l', G, 0, _ => by rw [running_cons]; exact le_max_right ..
  | a :: l, c :: l', G, i + 1, h => by
    rw [running_cons] at h ⊢
    exact running_at l l' _ i (by simpa using h)
/-- The running maximum outward from the place `c`. -/
def outward (U : List ℕ) (c : ℕ) : List ℕ := running (U.drop c) (U.take (c + 1)).reverse 0
theorem outward_length (U : List ℕ) (c : ℕ) : (outward U c).length = min (U.length - c) (min (c + 1) U.length) := by
  simp [outward, running_length]
theorem outward_covers {U : List ℕ} {c n j : ℕ} (hn : n < (outward U c).length) (h1 : c ≤ j + n) (h2 : j ≤ c + n) :
    min S (U.getD j 0 + 2 ^ 24) ≤ (outward U c).getD n S := by
  have l := outward_length U c
  rcases le_total c j with a | a
  · refine le_trans (min_le_min_left _ (Nat.add_le_add_right ?_ _)) ((running_at _ _ 0 (j - c) (by unfold outward at hn; omega)).trans (running_mono _ _ (by omega)))
    refine le_max_of_le_left (le_of_eq ?_)
    simp [List.getD_eq_getElem?_getD, a]
  · refine le_trans (min_le_min_left _ (Nat.add_le_add_right ?_ _)) ((running_at _ _ 0 (c - j) (by unfold outward at hn; omega)).trans (running_mono _ _ (by omega)))
    refine le_max_of_le_right (le_of_eq ?_)
    have : (U.take (c + 1)).length = c + 1 := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), this, List.getElem?_take_of_lt (by omega)]
    congr 2; omega
/-- The step function of a list on parts of length `1/Φ`, with the value 1 beyond its end. -/
def steps (G : List ℕ) (Φ : ℕ) (z : ℝ) : ℝ := (G.getD ⌈Φ * z⌉₊ S : ℕ) / S
theorem steps_mono (U : List ℕ) (c Φ : ℕ) : Monotone (steps (outward U c) Φ) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (running_mono _ _ (Nat.ceil_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))) (Nat.cast_nonneg _)
theorem outward_le (U : List ℕ) (c n : ℕ) : (outward U c).getD n S ≤ S := (running_mem _ _ 0 n (Nat.zero_le _)).2.1
theorem powers_eq (C r d : ℕ) (l : List ℕ) : powers C r d l = l.map fun G => C * G ^ r / d + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; simp only [powers, force_eq]; rfl
theorem upMass_eq (w : ℕ) (l : List ℕ) : upMass w l = l.map fun e => w * e / 2 ^ 64 + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih, ← Nat.shiftRight_eq_div_pow]; simp only [upMass, force_eq]; rfl

theorem cell_le {lam : ℝ} (l0 : 0 ≤ lam) (j : ℝ) : ∫ x in j..(j + 1), exp (-lam * x ^ 2) ≤ exp (-(lam * (1 - lam / 2)) * (j + 1 / 2) ^ 2) := by
  set x0 := j + 1 / 2
  set a := lam * x0
  have pt (x : ℝ) (hx : x ∈ Set.Icc j (j + 1)) : exp (-lam * x ^ 2) ≤ exp (-lam * x0 ^ 2) * (cosh a - 2 * sinh a * (x - x0)) := by
    have c := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (-a)) (show 0 ≤ j + 1 - x by linarith [hx.2]) (show 0 ≤ x - j by linarith [hx.1]) (by ring)
    simp only [smul_eq_mul] at c
    calc _ ≤ exp (-lam * x0 ^ 2) * exp ((j + 1 - x) * a + (x - j) * -a) := by
          rw [← exp_add]; refine exp_le_exp.2 ?_
          simp only [a, x0]; nlinarith [mul_nonneg l0 (sq_nonneg (x - (j + 1 / 2)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (c.trans_eq (by rw [cosh_eq, sinh_eq]; simp only [x0]; ring)) (exp_pos _).le
  refine (intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) pt).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp), integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  calc _ = exp (-lam * x0 ^ 2) * cosh a := by simp only [x0]; ring
    _ ≤ exp (-lam * x0 ^ 2) * exp (a ^ 2 / 2) := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq a) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; simp only [a]; ring
theorem ring_le {c : ℝ} (hc : 0 < c) (j : ℕ) : γ1 {ξ | j * c ≤ |ξ| ∧ |ξ| < (j + 1) * c} ≤
    .ofReal (2 * (c / √(2 * π) * exp (-(c ^ 2 / 2 * (1 - c ^ 2 / 2 / 2)) * (j + 1 / 2) ^ 2))) := by
  have one (k : ℤ) (hk : cellMass c k = cellMass c j) : γ1 (Set.Icc (k * c) ((k + 1) * c)) ≤
      .ofReal (c / √(2 * π) * exp (-(c ^ 2 / 2 * (1 - c ^ 2 / 2 / 2)) * (j + 1 / 2) ^ 2)) := by
    have : NullSingletonClass γ1 := nullSingletonClass_gaussianReal one_ne_zero
    rw [← measure_congr Ico_ae_eq_Icc, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((show _ = _ from hk).trans_le ?_)
    rw [cellMass_eq hc]
    exact mul_le_mul_of_nonneg_left (by simpa using cell_le (lam := c ^ 2 / 2) (by positivity) j) (by positivity)
  refine (measure_mono (t := Set.Icc (((j : ℤ) : ℝ) * c) (((j : ℤ) + 1) * c) ∪ Set.Icc (((-j - 1 : ℤ) : ℝ) * c) (((-j - 1 : ℤ) + 1) * c))
    fun x hx => ?_).trans ((measure_union_le ..).trans ((add_le_add (one j rfl) (one _ (cellMass_neg hc j))).trans_eq ?_))
  · obtain ⟨h1, h2⟩ := hx
    rcases abs_cases x with a | a <;> rw [a.1] at h1 h2 <;> [left; right] <;> constructor <;> push_cast <;> linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
theorem mills' {y : ℝ} (y0 : 0 < y) : γ1 (Set.Ioi y) ≤ .ofReal (exp (-y ^ 2 / 2) / √(2 * π) / y) := by
  have a := step_stein y 1
  simp only [mul_one, Polynomial.derivative_one, sub_zero, Polynomial.eval_X, Polynomial.eval_one] at a
  have i : Integrable (fun θ => stepAt y θ * θ) γ1 := integrable_step y (by simpa using integrable_pow 1)
  have b : ∫ θ, (Set.Ioi y).indicator (fun _ => y) θ ∂γ1 ≤ ∫ θ, stepAt y θ * θ ∂γ1 :=
    integral_mono ((integrable_const y).indicator measurableSet_Ioi) i fun θ => by
      by_cases c : y < θ
      · simp [stepAt, c, c.le]
      · simp only [Set.indicator, Set.mem_Ioi, c, if_false, stepAt]; split_ifs with d <;> linarith
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, a] at b
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ y0).2 (b.trans_eq ?_))
  simp [gaussianPDFReal, div_eq_inv_mul]
theorem far_le {y : ℝ} (y0 : 0 < y) : γ1 {ξ | y ≤ |ξ|} ≤ .ofReal (2 * (exp (-y ^ 2 / 2) / √(2 * π) / y)) := by
  have : NullSingletonClass γ1 := nullSingletonClass_gaussianReal one_ne_zero
  have a : γ1 (Set.Ici y) ≤ _ := (measure_congr Ioi_ae_eq_Ici).symm.trans_le (mills' y0)
  have b : γ1 (Set.Iic (-y)) = γ1 (Set.Ici y) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [γ1, ← this, Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  refine (measure_mono (t := Set.Ici y ∪ Set.Iic (-y)) fun x (hx : y ≤ |x|) => ?_).trans ((measure_union_le ..).trans ?_)
  · rcases le_abs.1 hx with c | c
    exacts [.inl c, .inr (by simpa using _root_.le_neg.1 c)]
  · rw [b]; refine (add_le_add a a).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
/-- A function of `|ξ|` that is bounded on each ring of width `c` and beyond the last one. -/
theorem rings_le {F : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) (K : ℕ) (P : ℕ → ℝ≥0∞) (cap : ℝ≥0∞) (h1 : ∀ ξ, F ξ ≤ cap)
    (h2 : ∀ j < K, ∀ ξ, |ξ| < (j + 1) * c → F ξ ≤ P j) : ∫⁻ ξ, F ξ ∂γ1 ≤
      ∑ j ∈ range K, P j * γ1 {ξ | j * c ≤ |ξ| ∧ |ξ| < (j + 1) * c} + cap * γ1 {ξ | K * c ≤ |ξ|} := by
  have m1 (j : ℕ) : MeasurableSet {ξ : ℝ | j * c ≤ |ξ| ∧ |ξ| < (j + 1) * c} :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_lt continuous_abs.measurable measurable_const)
  have m2 : MeasurableSet {ξ : ℝ | K * c ≤ |ξ|} := measurableSet_le measurable_const continuous_abs.measurable
  simp only [← lintegral_indicator_const (m1 _), ← lintegral_indicator_const m2]
  rw [← lintegral_finsetSum _ fun j _ => measurable_const.indicator (m1 j), ← lintegral_add_right _ (measurable_const.indicator m2)]
  refine lintegral_mono fun ξ => ?_
  by_cases a : K * c ≤ |ξ|
  · exact le_add_left ((h1 ξ).trans_eq (Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | K * c ≤ |ξ|} from a) fun _ => cap).symm)
  · have d : 0 ≤ |ξ| / c := by positivity
    have e1 := (le_div_iff₀ hc).1 (Nat.floor_le d)
    have e2 := (div_lt_iff₀ hc).1 (Nat.lt_floor_add_one (|ξ| / c))
    have e3 : ⌊|ξ| / c⌋₊ < K := (Nat.floor_lt d).2 ((div_lt_iff₀ hc).2 (not_le.1 a))
    refine le_add_right (le_trans ?_ (single_le_sum (f := fun j : ℕ => {ξ : ℝ | j * c ≤ |ξ| ∧ |ξ| < (j + 1) * c}.indicator (fun _ => P j) ξ)
      (fun _ _ => zero_le) (mem_range.2 e3)))
    exact (h2 _ e3 ξ e2).trans_eq (Set.indicator_of_mem (show ξ ∈ {x : ℝ | (⌊|ξ| / c⌋₊ : ℕ) * c ≤ |x| ∧ |x| < ((⌊|ξ| / c⌋₊ : ℕ) + 1) * c} from ⟨e1, e2⟩) fun _ => P _).symm
theorem S_real : (0 : ℝ) < S := by exact_mod_cast S_pos
theorem steps_mem (U : List ℕ) (c Φ : ℕ) (z : ℝ) : 0 ≤ steps (outward U c) Φ z ∧ steps (outward U c) Φ z ≤ 1 :=
  ⟨by unfold steps; positivity, (div_le_one S_real).2 (Nat.cast_le.2 (outward_le ..))⟩
theorem term_length (g r p C Φ c : ℕ) (U ks : List ℕ) : (term g r p C Φ c U ks).length = ks.length := by
  simp only [term, force_eq, forceL_eq]; cases _ && _ && _ <;> simp
theorem le_negHi (a : ℕ) {d : ℕ} (hd : 0 < d) : 2 ^ 64 * exp (-((a : ℝ) / d)) ≤ negHi S a d := by
  rw [← S_cast, negHi, expLo]; exact le_neg S_pos hd (by norm_num)
theorem mass_le {g e K j : ℕ} {c : ℝ} (e0 : 0 < e) (ge : g ≤ e) (c2 : c ^ 2 / 2 = g / e) (hj : j < K) :
    2 * (c / √(2 * π) * exp (-(g / e * (1 - g / e / 2)) * (j + 1 / 2) ^ 2)) ≤
      (((chain 64 1 (negHi S (g * (2 * e - g)) (e ^ 2)) K (negHi S (g * (2 * e - g)) (8 * e ^ 2)) (negHi S (g * (2 * e - g)) (e ^ 2))).map
        fun x => sqrtHi (S ^ 2 * 4 * g * 10 ^ 8 / (e * 314159265) + 1) * x / 2 ^ 64 + 1).getD j 0 : ℕ) / S := by
  have S0 := S_real
  have e' : (0 : ℝ) < e := by exact_mod_cast e0
  have w0 := (Nat.cast_le (α := ℝ)).2 (le_sqrtHi (S ^ 2 * 4 * g * 10 ^ 8 / (e * 314159265) + 1))
  generalize sqrtHi _ = w at *
  have w1 : 2 * (c / √(2 * π)) * S ≤ w := by
    rw [Nat.cast_pow] at w0
    refine abs_le_of_sq_le_sq' (le_trans (le_trans ?_ (lt_div_succ _ (by positivity))) w0) (Nat.cast_nonneg w) |>.2
    have : c ^ 2 = 2 * (g / e) := by linarith
    rw [mul_pow, mul_pow, div_pow, sq_sqrt (by positivity), this, le_div_iff₀ (by positivity)]
    push_cast
    have := pi_gt_d20
    have : (0 : ℝ) ≤ g := by positivity
    field_simp
    nlinarith
  set lam : ℝ := g / e * (1 - g / e / 2)
  have a : ((g * (2 * e - g) : ℕ) : ℝ) = 2 * lam * e ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp only [lam]; push_cast; field_simp
  have q := le_negHi (g * (2 * e - g)) (d := e ^ 2) (by positivity)
  have q0 := le_negHi (g * (2 * e - g)) (d := 8 * e ^ 2) (by positivity)
  have := le_chain (w := 64) (n := K) (k := j) q q0 q hj
  rw [List.getD_eq_getElem _ _ (by rw [chain_length]; exact hj), a, show -(2 * lam * (e : ℝ) ^ 2 / (8 * e ^ 2 : ℕ)) + j * -(2 * lam * e ^ 2 / (e ^ 2 : ℕ)) +
    j * (j - 1) / 2 * -(2 * lam * e ^ 2 / (e ^ 2 : ℕ)) = -lam * (j + 1 / 2) ^ 2 by push_cast; field_simp; ring] at this
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, chain_length]; exact hj), List.getElem_map, le_div_iff₀ S0]
  refine le_trans ?_ (lt_div_succ _ (by norm_num))
  rw [le_div_iff₀ (by positivity), Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul w1 this (by positivity) (Nat.cast_nonneg _))
  push_cast; ring
theorem cap_le (C : ℕ) {p x : ℕ} (p0 : 0 < p) (hx : x ≤ S) : C * x ^ p / S ^ (p - 1) + 1 ≤ C * S + 1 := by
  refine Nat.succ_le_succ (Nat.div_le_of_le_mul ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p0.ne'
  calc C * x ^ (n + 1) ≤ C * S ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = _ := by rw [Nat.succ_sub_one]; ring
theorem power_le (C K : ℕ) {G : List ℕ} (hG : ∀ n, G.getD n S ≤ S) {p i0 n : ℕ} (p0 : 0 < p) (hn : i0 ≤ n) (hn' : n - i0 < (G.drop i0).length + K) :
    (C : ℝ) * ((G.getD n S : ℕ) / S) ^ p ≤
      (((G.drop i0).map fun x => C * x ^ p / S ^ (p - 1) + 1) ++ List.replicate K (C * S + 1)).getD (n - i0) 0 / S := by
  have S0 := S_real
  have up : (C : ℝ) * ((G.getD n S : ℕ) / S) ^ p = ((C * G.getD n S ^ p : ℕ) : ℝ) / (S ^ (p - 1) : ℕ) / S := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p0.ne'
    rw [Nat.succ_sub_one]; push_cast; rw [div_pow, pow_succ (S : ℝ)]; field_simp
  rw [up]
  refine div_le_div_of_nonneg_right ((lt_div_succ _ (pow_pos S_pos _)).trans (Nat.cast_le.2 ?_)) S0.le
  rcases lt_or_ge (n - i0) (G.drop i0).length with a | a
  · have : n < G.length := by rw [List.length_drop] at a; omega
    rw [List.getD_append _ _ _ _ (by rwa [List.length_map]), List.getD_eq_getElem G _ this, List.getD_eq_getElem _ _ (by rwa [List.length_map]),
      List.getElem_map, List.getElem_drop]
    simp only [Nat.add_sub_cancel' hn, le_refl]
  · rw [List.getD_append_right _ _ _ _ (by rwa [List.length_map]), List.length_map, List.getD_replicate _ (by omega)]
    exact cap_le C p0 (hG n)
theorem last_le {K : ℕ} {c lam x : ℝ} (c0 : 0 < c) (K0 : 0 < K) (b : 1 ≤ (K * c) ^ 2) (l0 : lam ≤ c ^ 2 / 2)
    (a : 2 * (c / √(2 * π) * exp (-lam * (((K - 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) ≤ x) : 2 * (exp (-(K * c) ^ 2 / 2) / √(2 * π) / (K * c)) ≤ x * K := by
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast K0
  have d : exp (-(K * c) ^ 2 / 2) ≤ exp (-lam * (((K - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
    refine exp_le_exp.2 ?_
    have : (((K - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤ K ^ 2 := by rw [Nat.cast_sub K0]; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right l0 (sq_nonneg (((K - 1 : ℕ) : ℝ) + 1 / 2)), sq_nonneg c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by linarith))
  calc _ = 2 * (exp (-(K * c) ^ 2 / 2) / √(2 * π)) / (K * c) * 1 := by ring
    _ ≤ 2 * (exp (-lam * (((K - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) / √(2 * π)) / (K * c) * (K * c) ^ 2 := by gcongr
    _ = _ := by field_simp
theorem steps_pow_le (U : List ℕ) (c Φ C p : ℕ) (z : ℝ) : (C : ℝ≥0∞) * ENNReal.ofReal (steps (outward U c) Φ z) ^ p ≤ C :=
  mul_le_of_le_one_right' (pow_le_one' (ENNReal.ofReal_le_one.2 (steps_mem ..).2) p)
theorem width_sq {g r Φ : ℕ} (g0 : 0 < g) (r0 : 0 < r) (hΦ : 0 < Φ) : (1 / (Φ * √((r : ℝ) / g))) ^ 2 / 2 = g / (2 * Φ ^ 2 * r : ℕ) := by
  have ⟨g', r', Φ'⟩ : (0 : ℝ) < g ∧ (0 : ℝ) < r ∧ (0 : ℝ) < Φ := ⟨by exact_mod_cast g0, by exact_mod_cast r0, by exact_mod_cast hΦ⟩
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]; push_cast; field_simp
theorem term_core {g r p C Φ c K k i0 i e : ℕ} {U G P μ : List ℕ} (hG : G = outward U c) (hP : P = (G.drop i0).map fun x => C * x ^ p / S ^ (p - 1) + 1)
    (he : e = 2 * Φ ^ 2 * r) (g0 : 0 < g) (r0 : 0 < r) (p0 : 0 < p) (hΦ : 0 < Φ) (K0 : 0 < K) (μl : μ.length = K)
    (μj : ∀ j < K, 2 * (1 / (Φ * √((r : ℝ) / g)) / √(2 * π) * exp (-(g / e * (1 - g / e / 2)) * (j + 1 / 2) ^ 2)) ≤ (μ.getD j 0 : ℝ) / S)
    (o1 : (C * S + 1) * μ.sum ≤ mask) (o2 : P.length + K ≤ 4096) (o3 : Φ ^ 2 * r ≤ K ^ 2 * g) (o4 : i0 ≤ i) (o5 : i - i0 ≤ P.length) (hi : k * Φ + 80 ≤ 80 * i) :
    ∫⁻ ξ, (C : ℝ≥0∞) * ENNReal.ofReal (steps G Φ (k / 80 + √(r / g) * |ξ|)) ^ p ∂γ1 ≤
      .ofReal ((digit (corr (P ++ List.replicate K (C * S + 1)) μ) (i - i0) + (C * S + 1) * μ.getLastD 0 * K : ℕ) / S ^ 2) := by
  have S0 := S_real
  have ⟨g', r', Φ'⟩ : (0 : ℝ) < g ∧ (0 : ℝ) < r ∧ (0 : ℝ) < Φ := ⟨by exact_mod_cast g0, by exact_mod_cast r0, by exact_mod_cast hΦ⟩
  have ρ0 : 0 < √((r : ℝ) / g) := by positivity
  have c2 := he ▸ width_sq g0 r0 hΦ
  have one (ξ : ℝ) : (C : ℝ≥0∞) * ENNReal.ofReal (steps G Φ (k / 80 + √(r / g) * |ξ|)) ^ p ≤ C := hG ▸ steps_pow_le ..
  set c' : ℝ := 1 / (Φ * √((r : ℝ) / g))
  have c0 : 0 < c' := by positivity
  have Pl : P.length = (G.drop i0).length := hP ▸ List.length_map _
  subst hP hG
  set G := outward U c
  set P := (G.drop i0).map fun x => C * x ^ p / S ^ (p - 1) + 1
  rw [digit_corr (c := C * S + 1) (fun x hx => ?_) (by rw [mask_eq] at o1; omega) (by simpa) (by omega), μl]
  swap
  · rcases List.mem_append.1 hx with a | a
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hy)
      exact cap_le C p0 (by have := outward_le U c n; rwa [List.getD_eq_getElem _ _ hn] at this)
    · exact (List.eq_of_mem_replicate a).le
  refine (rings_le c0 K (fun j => .ofReal ((P ++ List.replicate K (C * S + 1)).getD (i - i0 + j) 0 / S)) C one fun j hj ξ hξ => ?_).trans ?_
  · have z : ⌈(Φ : ℝ) * (k / 80 + √(r / g) * |ξ|)⌉₊ ≤ i + j := by
      refine Nat.ceil_le.2 ?_
      have a : ((k * Φ + 80 : ℕ) : ℝ) ≤ 80 * i := by exact_mod_cast hi
      rw [mul_one_div, lt_div_iff₀ (by positivity)] at hξ
      push_cast at a ⊢; nlinarith
    have := power_le C K (G := G) (outward_le U c) (i0 := i0) (n := i + j) p0 (by omega) (by omega)
    rw [show i + j - i0 = i - i0 + j by omega] at this
    rw [← ENNReal.ofReal_pow (steps_mem ..).1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (steps_mem ..).1 ?_ p) (Nat.cast_nonneg _)) this)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (running_mono _ _ z)) S0.le
  have K' : (0 : ℝ) < K := by exact_mod_cast K0
  have far : 2 * (exp (-(K * c') ^ 2 / 2) / √(2 * π) / (K * c')) ≤ μ.getLastD 0 / S * K := by
    have l : μ.getLastD 0 = μ.getD (K - 1) 0 := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, μl, List.getD_eq_getElem?_getD]
    refine last_le c0 K0 ?_ ?_ (l ▸ μj (K - 1) (by omega))
    · have := (Nat.cast_le (α := ℝ)).2 o3
      rw [mul_pow, show c' ^ 2 = 2 * (g / e) by linarith, he]; push_cast at this ⊢
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    · rw [c2]; exact mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ g / e / 2 by positivity])
  refine (add_le_add (sum_le_sum fun j hj => mul_le_mul_right ((ring_le c0 j).trans (ENNReal.ofReal_le_ofReal (c2 ▸ μj j (mem_range.1 hj)))) _)
    (mul_le_mul_right ((far_le (by positivity)).trans (ENNReal.ofReal_le_ofReal far)) _)).trans ?_
  rw [← ENNReal.ofReal_natCast C]
  simp (disch := positivity) only [← ENNReal.ofReal_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_add (sum_nonneg fun _ _ => by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [add_div, sum_div]
  refine add_le_add (sum_le_sum fun j _ => le_of_eq (by field_simp)) ?_
  rw [le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ μ.getLastD 0 * K := by positivity
  field_simp; nlinarith
theorem term_spec {g r p C Φ c : ℕ} (U ks : List ℕ) (g0 : 0 < g) (hg : g ≤ 32) (r0 : 0 < r) (p0 : 0 < p) (hΦ : 10 ≤ Φ) (hC : C ≤ S) {t : ℕ} (ht : t < ks.length) :
    (C : ℝ≥0∞) * ∫⁻ ξ, ENNReal.ofReal (steps (outward U c) Φ (ks.getD t 0 / 80 + √(r / g) * |ξ|)) ^ p ∂γ1 ≤
      .ofReal ((term g r p C Φ c U ks).getD t 0 / S ^ 2) := by
  have S0 := S_real
  set G := outward U c with hG
  set k := ks.getD t 0 with hk
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top C)]
  have fail : ∫⁻ ξ, (C : ℝ≥0∞) * ENNReal.ofReal (steps G Φ (k / 80 + √(r / g) * |ξ|)) ^ p ∂γ1 ≤ .ofReal ((S ^ 3 : ℕ) / S ^ 2) := by
    refine (lintegral_mono fun ξ => steps_pow_le ..).trans ?_
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 hC).trans_eq ?_)
    push_cast; field_simp
  have ge : g ≤ 2 * Φ ^ 2 * r := by have : 10 ^ 2 ≤ Φ ^ 2 := Nat.pow_le_pow_left hΦ 2
                                    nlinarith
  have Φ0 : 0 < Φ := by omega
  have K0 : 0 < sqrtLo (72 * Φ ^ 2 * r / g) + 1 := Nat.add_pos_right _ one_pos
  simp only [term, force_eq, forceL_eq, powers_eq, upMass_eq, sumL_eq, zero_add]
  rw [← outward, ← hG]
  generalize sqrtLo (72 * Φ ^ 2 * r / g) + 1 = K at K0 ⊢
  have μj (j : ℕ) (hj : j < K) := mass_le (K := K) (by omega) ge (width_sq g0 r0 Φ0) hj
  have μl := (List.length_map (as := chain 64 1 (negHi S (g * (2 * (2 * Φ ^ 2 * r) - g)) ((2 * Φ ^ 2 * r) ^ 2)) K (negHi S (g * (2 * (2 * Φ ^ 2 * r) - g)) (8 * (2 * Φ ^ 2 * r) ^ 2))
    (negHi S (g * (2 * (2 * Φ ^ 2 * r) - g)) ((2 * Φ ^ 2 * r) ^ 2))) fun x => sqrtHi (S ^ 2 * 4 * g * 10 ^ 8 / (2 * Φ ^ 2 * r * 314159265) + 1) * x / 2 ^ 64 + 1).trans (chain_length ..)
  generalize List.map _ (chain ..) = μ at μj μl ⊢
  generalize (ks.headD 0 * Φ + 79) / 80 + 1 = i0
  generalize hP : List.map _ (G.drop i0) = P
  generalize ok : (Nat.ble ((C * S + 1) * μ.sum) mask && Nat.ble (P.length + K) 4096 && Nat.ble (Φ ^ 2 * r) (K ^ 2 * g)) = test
  cases test
  · rw [cond_false, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]; exact fail
  rw [cond_true, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, ← List.getD_eq_getElem ks 0 ht, ← hk]
  have hi : k * Φ + 80 ≤ 80 * ((k * Φ + 79) / 80 + 1) := by omega
  generalize (k * Φ + 79) / 80 + 1 = i at hi ⊢
  generalize ok' : (Nat.ble i0 i && Nat.ble (i - i0) P.length) = test
  cases test
  · rw [cond_false]; exact fail
  rw [cond_true]
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok ok'
  exact term_core hG hP.symm rfl g0 r0 p0 Φ0 K0 μl μj ok.1.1 ok.1.2 ok.2 ok'.1 ok'.2 hi
end RoomLocal.Tables.Proof
