import MomentMatching.Near.Statement
import MomentMatching.Proof.Floor
/-! # The floor for every rule: proofs -/
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Nat
namespace MomentMatching.Proof.Near
open Hermite

/-- The mean of a polynomial. -/
def I (P : ℝ[X]) : ℝ := ∫ z, P.eval z ∂γ1

theorem I_add (P Q : ℝ[X]) : I (P + Q) = I P + I Q := by
  simp only [I, eval_add]; exact integral_add (integrable_poly _) (integrable_poly _)
theorem I_sub (P Q : ℝ[X]) : I (P - Q) = I P - I Q := by
  simp only [I, eval_sub]; exact integral_sub (integrable_poly _) (integrable_poly _)
theorem I_C (c : ℝ) (P : ℝ[X]) : I (C c * P) = c * I P := by
  simp only [I, eval_mul, eval_C]; exact integral_const_mul _ _
theorem I_one : I 1 = 1 := by simp [I]
theorem I_mono {P Q : ℝ[X]} (h : ∀ z, P.eval z ≤ Q.eval z) : I P ≤ I Q :=
  integral_mono (integrable_poly _) (integrable_poly _) h
theorem I_X (P : ℝ[X]) : I (X * P) = I (derivative P) := stein_poly P
theorem I_low (j : ℕ) (Q : ℝ[X]) (h : Q.natDegree < j) : I (Hp j * Q) = 0 := by
  simp only [I, eval_mul]; exact int_He_low j Q h
theorem I_sq (j : ℕ) : I (Hp j * Hp j) = j ! := by
  have := integral_He_He j j
  simp only [He_eq_eval, if_true] at this
  simpa only [I, eval_mul] using this

theorem D_Hp (k : ℕ) : derivative (Hp (k + 1)) = C (k + 1 : ℝ) * Hp k := by
  rw [Hp, derivative_map, derivative_hermite_succ, Polynomial.map_mul, map_C]; simp [Hp]

theorem root_pos (k : ℕ) : (0 : ℝ) < √(k ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)

/-- `h_k` as a polynomial. -/
def hp (k : ℕ) : ℝ[X] := C (√(k ! : ℝ))⁻¹ * Hp k
theorem hp_eval (k : ℕ) (z : ℝ) : (hp k).eval z = h k z := by
  simp only [hp, eval_mul, eval_C, h, He_eq_eval]; ring
theorem h_zero (z : ℝ) : h 0 z = 1 := by simp [h, He_zero]

theorem expand (n : ℕ) : ∀ P : ℝ[X], P.degree < n → ∃ a : ℕ → ℝ, ∀ z, P.eval z = ∑ k ∈ range n, a k * h k z := by
  induction n with
  | zero =>
    intro P hP
    have : P = 0 := by simpa using hP
    exact ⟨0, fun z => by simp [this]⟩
  | succ n ih =>
    intro P hP
    obtain ⟨a, ha⟩ := ih (P - C (P.coeff n) * Hp n) (by
      rw [degree_lt_iff_coeff_zero] at hP ⊢
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases hm.eq_or_lt with e | e
      · subst e
        have := (Hp_monic n).coeff_natDegree
        rw [Hp_natDegree] at this
        rw [this, mul_one, sub_self]
      · rw [hP m e, coeff_eq_zero_of_natDegree_lt (p := Hp n) (by rw [Hp_natDegree]; exact e), mul_zero, sub_self])
    refine ⟨fun k => if k = n then P.coeff n * √(n ! : ℝ) else a k, fun z => ?_⟩
    have e := ha z
    rw [eval_sub, eval_mul, eval_C] at e
    have s : ∑ k ∈ range n, (if k = n then P.coeff n * √(n ! : ℝ) else a k) * h k z = ∑ k ∈ range n, a k * h k z :=
      sum_congr rfl fun k hk => by rw [if_neg (mem_range.1 hk).ne]
    simp only [sum_range_succ, if_true]
    rw [s, ← e, h, He_eq_eval]
    have := (root_pos n).ne'
    field_simp
    ring

theorem integrable_hh (j k : ℕ) : Integrable (fun z => h j z * h k z) γ1 := by
  simpa only [eval_mul, hp_eval] using integrable_poly (hp j * hp k)

theorem parseval (a : ℕ → ℝ) (n : ℕ) : ∫ z, (∑ k ∈ range n, a k * h k z) ^ 2 ∂γ1 = ∑ k ∈ range n, a k ^ 2 := by
  have e (j k : ℕ) (z : ℝ) : a j * h j z * (a k * h k z) = a j * a k * (h j z * h k z) := by ring
  simp only [sq, sum_mul_sum, e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (integrable_hh j k).const_mul _]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_hh j k).const_mul _]
  simp only [integral_const_mul, herm_ortho j, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos hj]

theorem mean_sum (a : ℕ → ℝ) (n : ℕ) : ∫ z, ∑ k ∈ range (n + 1), a k * h k z ∂γ1 = a 0 := by
  have e (k : ℕ) (z : ℝ) : a k * h k z = a k * (h 0 z * h k z) := by rw [h_zero, one_mul]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (integrable_hh 0 k).const_mul _]
  simp only [integral_const_mul, herm_ortho 0, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 n.succ_pos)]

theorem Rhat_eq (B : ℝ) (ψ : Rule) (k : ℕ) : Rhat B ψ.ψ k = (∫ t, h k (t + B) * ψ.ψ t ∂γ1) / pr ψ.ψ := by
  have := int_poly_R B ψ (hp k)
  simp only [hp_eval] at this
  rw [← this, Rhat]
  simp only [mul_comm]

theorem fourth (k : ℕ) : I (Hp k ^ 4) ≤ 9 ^ k * (k ! : ℝ) ^ 2 := by
  induction k with
  | zero => simp [Hp_zero, I_one]
  | succ k ih =>
    have s := herm_stein k (Hp (k + 1) ^ 3)
    simp only [He_eq_eval, ← eval_mul] at s
    have e : I (Hp (k + 1) ^ 4) = I (Hp k * derivative (Hp (k + 1) ^ 3)) := by
      rw [show Hp (k + 1) ^ 4 = Hp (k + 1) * Hp (k + 1) ^ 3 by ring]; exact s
    have m : I (Hp k * derivative (Hp (k + 1) ^ 3)) ≤
        I (C (1 / 2) * Hp (k + 1) ^ 4 + C (9 * (k + 1 : ℝ) ^ 2 / 2) * Hp k ^ 4) := I_mono fun z => by
      rw [derivative_pow, D_Hp]
      simp only [eval_mul, eval_add, eval_C, eval_pow]
      push_cast
      nlinarith [sq_nonneg ((Hp (k + 1)).eval z ^ 2 - 3 * (k + 1) * (Hp k).eval z ^ 2)]
    rw [I_add, I_C, I_C, ← e] at m
    rw [Nat.factorial_succ]
    push_cast
    have : 9 * (k + 1 : ℝ) ^ 2 * I (Hp k ^ 4) ≤ 9 * (k + 1 : ℝ) ^ 2 * (9 ^ k * (k ! : ℝ) ^ 2) := by gcongr
    calc _ ≤ 9 * (k + 1 : ℝ) ^ 2 * (9 ^ k * (k ! : ℝ) ^ 2) := by linarith
      _ = _ := by ring

theorem fourth_h (k : ℕ) : ∫ z, h k z ^ 4 ∂γ1 ≤ 9 ^ k := by
  have f : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos _
  have e (z : ℝ) : h k z ^ 4 = ((k ! : ℝ) ^ 2)⁻¹ * (Hp k ^ 4).eval z := by
    rw [h, He_eq_eval, div_pow, show √(k ! : ℝ) ^ 4 = (√(k ! : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt f.le, eval_pow]; ring
  simp only [e]
  rw [integral_const_mul, inv_mul_le_iff₀ (by positivity), mul_comm]
  exact fourth k

theorem sum_three (j : ℕ) : ∑ k ∈ range j, (3 : ℝ) ^ k ≤ 3 ^ j / 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ]; linarith

/-- The fourth moment of a polynomial of degree below `j`. -/
theorem hyper (j : ℕ) (q : ℝ[X]) (hq : q.natDegree < j) :
    ∫ z, (q.eval z ^ 2) ^ 2 ∂γ1 ≤ (3 ^ j / 2 * ∫ z, q.eval z ^ 2 ∂γ1) ^ 2 := by
  obtain ⟨b, hb⟩ := expand j q (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
  have S : ∫ z, q.eval z ^ 2 ∂γ1 = ∑ k ∈ range j, b k ^ 2 := by simp only [hb]; exact parseval b j
  have i (k : ℕ) : Integrable (fun z => h k z ^ 4 / 3 ^ k) γ1 := by
    exact ((integrable_poly (hp k ^ 4)).div_const (3 ^ k : ℝ)).congr
      (ae_of_all _ fun z => by simp only [Polynomial.eval_pow, hp_eval])
  rw [S]
  set s := ∑ k ∈ range j, b k ^ 2
  set T := ∑ k ∈ range j, (3 : ℝ) ^ k
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  calc _ ≤ ∫ z, s ^ 2 * T * ∑ k ∈ range j, h k z ^ 4 / 3 ^ k ∂γ1 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
          ((integrable_finsetSum _ fun k _ => i k).const_mul _) (ae_of_all _ fun z => ?_)
        have a : q.eval z ^ 2 ≤ s * ∑ k ∈ range j, h k z ^ 2 := by rw [hb]; exact sum_mul_sq_le_sq_mul_sq _ _ _
        have c : (∑ k ∈ range j, h k z ^ 2) ^ 2 ≤ T * ∑ k ∈ range j, h k z ^ 4 / 3 ^ k :=
          sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun _ _ => by positivity) (fun _ _ => by positivity)
            fun _ _ => by field_simp
        calc (q.eval z ^ 2) ^ 2 ≤ (s * ∑ k ∈ range j, h k z ^ 2) ^ 2 := by gcongr
          _ = s ^ 2 * (∑ k ∈ range j, h k z ^ 2) ^ 2 := by ring
          _ ≤ s ^ 2 * (T * ∑ k ∈ range j, h k z ^ 4 / 3 ^ k) := by gcongr
          _ = _ := by ring
    _ ≤ s ^ 2 * T * T := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => i k]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
        rw [integral_div, div_le_iff₀ (by positivity), ← mul_pow]
        exact (fourth_h k).trans_eq (by norm_num)
    _ = (T * s) ^ 2 := by ring
    _ ≤ _ := by gcongr; exact sum_three j

theorem nearFloor_holds : NearFloor := by
  intro j B ψ q hp0 hq
  have hd : (q ^ 2).degree < ((2 * j - 2 + 1 : ℕ) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    have : (q ^ 2).natDegree ≤ 2 * q.natDegree := natDegree_pow_le
    exact_mod_cast (by omega : (q ^ 2).natDegree < 2 * j - 2 + 1)
  obtain ⟨a, ha⟩ := expand _ _ hd
  simp only [eval_pow] at ha
  generalize hn : 2 * j - 2 = n at ha
  have a0 : ∫ z, q.eval z ^ 2 ∂γ1 = a 0 := by simp only [ha]; exact mean_sum a n
  have a0' : 0 ≤ a 0 := a0 ▸ integral_nonneg fun z => sq_nonneg _
  have split (f : ℕ → ℝ) : ∑ k ∈ range (n + 1), f k = f 0 + ∑ k ∈ Icc 1 n, f k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot n.succ_pos]; rfl
  have a2 : ∑ k ∈ Icc 1 n, a k ^ 2 ≤ (3 ^ j / 2 * a 0) ^ 2 := by
    have := hyper j q hq
    rw [a0] at this
    simp only [ha] at this
    rw [parseval, split] at this
    nlinarith [sq_nonneg (a 0)]
  have i (k : ℕ) : Integrable (fun t => a k * (h k (t + B) * ψ.ψ t)) γ1 := by
    simpa only [hp_eval] using (integrable_shift_poly B ψ (hp k)).const_mul (a k)
  have J : (∫ t, q.eval (t + B) ^ 2 * ψ.ψ t ∂γ1) / pr ψ.ψ = a 0 + ∑ k ∈ Icc 1 n, a k * Rhat B ψ.ψ k := by
    have r0 : Rhat B ψ.ψ 0 = 1 := by
      rw [Rhat_eq]; simp only [h_zero, one_mul]; exact div_self hp0.ne'
    simp only [ha, sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun k _ => i k, sum_div]
    simp only [integral_const_mul, mul_div_assoc, ← Rhat_eq]
    rw [split, r0, mul_one]
  have cs : -(3 ^ j / 2 * a 0 * √(∑ k ∈ Icc 1 n, Rhat B ψ.ψ k ^ 2)) ≤ ∑ k ∈ Icc 1 n, a k * Rhat B ψ.ψ k := by
    refine (abs_le.1 (abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2)).1
    have n0 : 0 ≤ ∑ k ∈ Icc 1 n, Rhat B ψ.ψ k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt n0]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right a2 n0)
  have up : (∫ t, q.eval (t + B) ^ 2 * ψ.ψ t ∂γ1) / pr ψ.ψ ≤ (∫ z, q.eval (z + B) ^ 2 ∂γ1) / pr ψ.ψ := by
    refine div_le_div_of_nonneg_right (integral_mono ?_ ?_ fun t => ?_) hp0.le
    · exact (integrable_shift_poly B ψ (q ^ 2)).congr (ae_of_all _ fun z => by simp only [Polynomial.eval_pow])
    · exact (integrable_poly ((q ^ 2).comp (X + C B))).congr (ae_of_all _ fun z => by simp [eval_comp])
    · exact mul_le_of_le_one_right (sq_nonneg _) (ψ.mem t).2
  rw [a0, miss, hn]
  linarith

/-- `He_k(z + B)` as a polynomial. -/
def S (B : ℝ) (k : ℕ) : ℝ[X] := (Hp k).comp (X + C B)

theorem S_zero (B : ℝ) : S B 0 = 1 := by simp [S, Hp_zero]
theorem D_S (B : ℝ) (k : ℕ) : derivative (S B (k + 1)) = C (k + 1 : ℝ) * S B k := by
  simp only [S, derivative_comp, D_Hp, mul_comp, C_comp]; simp
theorem S_step (B : ℝ) (k : ℕ) (P : ℝ[X]) : I (P * S B (k + 1)) = B * I (P * S B k) + I (derivative P * S B k) := by
  have e : S B (k + 1) = C B * S B k + (X * S B k - derivative (S B k)) := by
    simp only [S, Hp_succ, sub_comp, mul_comp, X_comp, derivative_comp]; simp; ring
  rw [e, show P * (C B * S B k + (X * S B k - derivative (S B k))) =
    C B * (P * S B k) + (X * (P * S B k) - P * derivative (S B k)) by ring, I_add, I_C, I_sub, I_X, derivative_mul, I_add]
  ring

theorem S_bound (B : ℝ) (k : ℕ) : I (S B k * S B k) ≤ k ! * (1 + B ^ 2) ^ k ∧
    B * I (S B k * S B (k + 1)) ≤ (k + 1) * k ! * B ^ 2 * (1 + B ^ 2) ^ k := by
  induction k with
  | zero =>
    have z : I 0 = 0 := by simp [I]
    rw [S_step, S_zero]
    simp [I_one, z, sq]
  | succ k ih =>
    obtain ⟨g, d⟩ := ih
    have k0 : (0 : ℝ) ≤ k + 1 := by positivity
    have G : I (S B (k + 1) * S B (k + 1)) ≤ (k + 1)! * (1 + B ^ 2) ^ (k + 1) := by
      rw [S_step, D_S, mul_assoc, I_C, mul_comm (S B (k + 1)), Nat.factorial_succ]
      push_cast
      have := mul_le_mul_of_nonneg_left g k0
      calc _ ≤ (k + 1) * k ! * B ^ 2 * (1 + B ^ 2) ^ k + (k + 1) * (k ! * (1 + B ^ 2) ^ k) := by linarith
        _ = _ := by ring
    refine ⟨G, ?_⟩
    rw [S_step, D_S, mul_assoc, I_C]
    rw [Nat.factorial_succ] at G ⊢
    push_cast at G ⊢
    have a := mul_le_mul_of_nonneg_left G (sq_nonneg B)
    have b := mul_le_mul_of_nonneg_left d k0
    have c : (0 : ℝ) ≤ (k + 1) * ((k + 1) * k ! * B ^ 2 * (1 + B ^ 2) ^ k) * B ^ 2 := by positivity
    calc _ = B ^ 2 * I (S B (k + 1) * S B (k + 1)) + (k + 1) * (B * I (S B k * S B (k + 1))) := by ring
      _ ≤ B ^ 2 * ((k + 1) * k ! * (1 + B ^ 2) ^ (k + 1)) + (k + 1) * ((k + 1) * k ! * B ^ 2 * (1 + B ^ 2) ^ k) +
          (k + 1) * ((k + 1) * k ! * B ^ 2 * (1 + B ^ 2) ^ k) * B ^ 2 := by linarith
      _ = _ := by ring

theorem exp_le (t : ℝ) : Real.exp t ≤ 1 + t + t ^ 2 / 3 + t ^ 2 * Real.exp t / 6 := by
  let Φ : ℝ → ℝ := fun s => t ^ 2 * (-(1 - s) ^ 3 / 3 + Real.exp t * (s ^ 2 / 2 - s ^ 3 / 3)) -
    ((1 - s) * t + 1) * Real.exp (s * t)
  have d (s : ℝ) : HasDerivAt Φ (t ^ 2 * (1 - s) * ((1 - s) + s * Real.exp t - Real.exp (s * t))) s := by
    have u : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := (hasDerivAt_id s).const_sub 1
    have a := ((((u.pow 3).neg.div_const 3).add
      ((((hasDerivAt_id s).pow 2).div_const 2).sub (((hasDerivAt_id s).pow 3).div_const 3) |>.const_mul (Real.exp t))).const_mul
      (t ^ 2)).sub (((u.mul_const t).add_const 1).mul ((hasDerivAt_id s).mul_const t).exp)
    refine a.congr_deriv ?_
    simp
    ring
  have m : MonotoneOn Φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s _ => (d s).continuousAt.continuousWithinAt)
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(d s).deriv]
    have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.2 hs.2.le) hs.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at c
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hs.2.le)) (by linarith)
  have := m (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [Φ, zero_mul, one_mul, Real.exp_zero] at this
  linarith

theorem integrable_poly_exp (P : ℝ[X]) (B : ℝ) : Integrable (fun u => P.eval u * Real.exp (B * u - B ^ 2 / 2)) γ1 := by
  have a : MemLp (fun u => P.eval u) 2 γ1 := by simpa using herm_polymem P 2
  have b : MemLp (fun u => Real.exp (B * u - B ^ 2 / 2)) 2 γ1 := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((integrable_exp_mul_gaussianReal (2 * B)).mul_const (Real.exp (-B ^ 2))).congr (ae_of_all _ fun u => ?_)
    simp only [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  exact a.integrable_mul b

theorem nearSlope_holds : NearSlope := by
  intro j x B ψ hx hp0
  have hj : 0 < j := Nat.pos_of_ne_zero fun e => by rw [e, He_zero] at hx; exact one_ne_zero hx
  have hroot : IsRoot (Hp j) (-x) := by
    have := herm_parity j x
    rw [hx, mul_zero, He_eq_eval] at this
    exact this
  obtain ⟨q, hq, hd⟩ : ∃ q : ℝ[X], (X + C x) * q = Hp j ∧ q.natDegree < j := by
    refine ⟨Hp j /ₘ (X - C (-x)), ?_, ?_⟩
    · simpa using mul_divByMonic_eq_iff_isRoot.2 hroot
    · rw [natDegree_divByMonic _ (monic_X_sub_C _), Hp_natDegree, natDegree_X_sub_C]; omega
  have f : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos _
  have m1 : I (Hp j * q) = 0 := I_low j q hd
  have m0 : I (q * q) = j ! := by
    have a := I_X (Hp j * q)
    have l : I (Hp j * derivative q) = 0 := I_low j _ ((natDegree_derivative_le q).trans_lt (by omega))
    rw [show X * (Hp j * q) = Hp j * Hp j - C x * (Hp j * q) by rw [← hq]; ring, I_sub, I_C, m1, I_sq,
      show derivative (Hp j * q) = q * q + C 2 * (Hp j * derivative q) by
        rw [← hq]; simp only [derivative_mul, derivative_add, derivative_X, derivative_C, map_ofNat]; ring,
      I_add, I_C, l] at a
    linarith
  set E := Real.exp (-(x * B + B ^ 2 / 2)) with hE
  have F : ∫ z, q.eval (z + B) ^ 2 ∂γ1 ≤ E * (j ! + B ^ 2 / 3 * j !) + B ^ 2 / 6 * (j ! * (1 + B ^ 2) ^ j) := by
    have s1 := integral_shift B fun t => q.eval (t + B) ^ 2
    have s2 := integral_shift B fun t => (Hp j * Hp j).eval (t + B)
    simp only [sub_add_cancel] at s1 s2
    have s3 : ∫ t, (Hp j * Hp j).eval (t + B) ∂γ1 = I (S B j * S B j) := by simp [I, S, eval_comp]
    rw [← s1]
    calc _ ≤ ∫ u, (C E * (q * q + C B * (Hp j * q) + C (B ^ 2 / 3) * (Hp j * Hp j))).eval u +
          B ^ 2 / 6 * ((Hp j * Hp j).eval u * Real.exp (B * u - B ^ 2 / 2)) ∂γ1 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => by positivity)
            ((integrable_poly _).add ((integrable_poly_exp _ B).const_mul _)) (ae_of_all _ fun u => ?_)
          have e : Real.exp (B * u - B ^ 2 / 2) = E * Real.exp (B * (u + x)) := by
            rw [hE, ← Real.exp_add]; congr 1; ring
          have t := mul_le_mul_of_nonneg_left (exp_le (B * (u + x)))
            (mul_nonneg (sq_nonneg (q.eval u)) (Real.exp_pos (-(x * B + B ^ 2 / 2))).le)
          simp only [← hq, eval_mul, eval_add, eval_C, eval_X, e]
          rw [← hE] at t
          linarith
      _ = _ * I _ + _ := by
          rw [integral_add (integrable_poly _) ((integrable_poly_exp _ B).const_mul _), integral_const_mul, s2, s3]
          exact congrArg (· + _) (I_C _ _)
      _ ≤ _ := by
          rw [I_add, I_add, I_C, I_C, m0, m1, I_sq, mul_zero, add_zero]
          have := mul_le_mul_of_nonneg_left (S_bound B j).1 (by positivity : 0 ≤ B ^ 2 / 6)
          linarith
  have fl := nearFloor_holds j B ψ q hp0 hd
  have q2 : ∫ z, q.eval z ^ 2 ∂γ1 = j ! := by rw [← m0]; simp only [I, eval_mul, sq]
  have inv : E * Real.exp (x * B + B ^ 2 / 2) = 1 := by rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set W := Real.exp (x * B + B ^ 2 / 2) * (1 + B ^ 2) ^ j with hW
  have top : ∫ z, q.eval (z + B) ^ 2 ∂γ1 ≤ j ! * Real.exp (-(x * B - bend j x B * B ^ 2)) := by
    have e : Real.exp (-(x * B - bend j x B * B ^ 2)) = E * Real.exp (B ^ 2 / 3 + B ^ 2 / 6 * W) := by
      rw [hE, ← Real.exp_add, bend, ← hW]; congr 1; ring
    have w : (1 + B ^ 2) ^ j = E * W := by rw [hW, ← mul_assoc, inv, one_mul]
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B ^ 2 / 3 + B ^ 2 / 6 * W))
      (mul_nonneg f.le (Real.exp_pos (-(x * B + B ^ 2 / 2))).le)
    rw [← hE] at a
    rw [w] at F
    rw [e]
    linarith
  have last := fl.trans (div_le_div_of_nonneg_right top hp0.le)
  rw [q2, Real.exp_neg, mul_comm _ (j ! : ℝ), mul_div_assoc, mul_le_mul_iff_right₀ f] at last
  have ep := Real.exp_pos (x * B - bend j x B * B ^ 2)
  calc _ ≤ (Real.exp (x * B - bend j x B * B ^ 2))⁻¹ / pr ψ.ψ * Real.exp (x * B - bend j x B * B ^ 2) := by gcongr
    _ = _ := by field_simp

end MomentMatching.Proof.Near
