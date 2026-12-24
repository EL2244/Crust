import AllLive.Witness.FiguresRule
import AllLive.Proof.Facts.SharpDamp
/-! # Norms under the normal distribution: damping contracts, and a check of the table bounds the deviation -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching MomentMatching.Proof
open scoped ENNReal Nat

theorem sq_integral_le {f : ℝ → ℝ} (hf : Measurable f) : ENNReal.ofReal ((∫ x, f x ∂γ1) ^ 2) ≤ ∫⁻ x, .ofReal (f x ^ 2) ∂γ1 := by
  have h : ‖∫ x, f x ∂γ1‖ₑ ≤ (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂γ1) ^ (1 / 2 : ℝ) := by
    rw [lp2_eq_eLpNorm _ _ hf.aestronglyMeasurable]
    refine (enorm_integral_le_lintegral_enorm f).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have := ENNReal.rpow_le_rpow h (z := 2) (by norm_num)
  rwa [enorm_rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at this
/-- Damping does not raise the norm. -/
theorem n2_Tr_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {g : ℝ → ℝ} (hg : Measurable g) : n2 (Tr ρ g) ≤ n2 g := by
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have unit : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hm : Measurable fun q : ℝ × ℝ => ρ * q.1 + √(1 - ρ ^ 2) * q.2 := by fun_prop
  have hG : Measurable fun u => ENNReal.ofReal (g u ^ 2) := by fun_prop
  calc ∫⁻ x, ENNReal.ofReal (Tr ρ g x ^ 2) ∂γ1 ≤ ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (g (ρ * x + √(1 - ρ ^ 2) * ξ) ^ 2) ∂γ1 ∂γ1 :=
        lintegral_mono fun x => sq_integral_le (hg.comp (by fun_prop))
    _ = ∫⁻ q, ENNReal.ofReal (g (ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2) ∂γ1.prod γ1 :=
        (lintegral_prod _ (hG.comp hm).aemeasurable).symm
    _ = ∫⁻ u, ENNReal.ofReal (g u ^ 2) ∂(γ1.prod γ1).map fun q => ρ * q.1 + √(1 - ρ ^ 2) * q.2 := (lintegral_map hG hm).symm
    _ = _ := by rw [Proof.Sharp.mix unit]
theorem n2_le {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂γ1 ≤ .ofReal (c ^ 2)) : n2 g ≤ .ofReal c := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow hc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) γ1 := by
  simpa using Hermite.integrable_poly (Polynomial.X ^ n)
theorem moment_succ (n : ℕ) : ∫ x, x ^ (n + 2) ∂γ1 = (n + 1) * ∫ x, x ^ n ∂γ1 := by
  have := Hermite.stein_poly (Polynomial.X ^ (n + 1))
  simp only [← pow_succ', Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Nat.add_sub_cancel, integral_const_mul] at this
  rw [this]; push_cast; rfl
theorem moment_eight : ∫ x, x ^ 8 ∂γ1 = 105 := by
  rw [moment_succ 6, moment_succ 4, moment_succ 2, moment_succ 0]; simp; norm_num

/-! ## The check -/
/-- Bounds on `e^x` for `|x| ≤ 1`. -/
def expMid (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
def expErr (x : ℚ) : ℚ := x ^ 6 * (7 / 4320)
theorem exp_near {x : ℚ} (h : |x| ≤ 1) : ((expMid x - expErr x : ℚ) : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (expMid x + expErr x : ℚ) := by
  have := Real.exp_bound (x := x) (by exact_mod_cast h) (n := 6) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
  rw [show |(x : ℝ)| ^ 6 = x ^ 6 from Even.pow_abs (by decide) _] at this
  unfold expMid expErr; push_cast at this ⊢
  obtain ⟨a, b⟩ := abs_le.1 this
  constructor <;> linarith
def entryQ (r : Row) (n : ℕ) : ℚ := min 1 ((r.tab.getD n 0 : ℕ) / 2 ^ 63)
theorem entryQ_cast (r : Row) (n : ℕ) : (entryQ r n : ℝ) = entry r n := by unfold entryQ entry; push_cast; rfl
/-- On the cell above edge `j` the weighted entry lies within `√(a + b u⁸)` of `κ`. -/
def cellOk (r : Row) (κ a b : ℚ) (j : ℕ) : Bool :=
  let B : ℚ := r.bnd / 10 ^ 4; let uL : ℚ := j / r.m - 10 + B; let uR := uL + 1 / r.m
  let xL := B * uL - B ^ 2 / 2; let xR := B * uR - B ^ 2 / 2; let w := entryQ r (j + 1)
  let u := if 0 ≤ uL then uL else if uR ≤ 0 then -uR else 0
  |xL| ≤ 1 ∧ |xR| ≤ 1 ∧ (w * (expMid xL - expErr xL) - κ) ^ 2 ≤ a + b * u ^ 8 ∧ (w * (expMid xR + expErr xR) - κ) ^ 2 ≤ a + b * u ^ 8
/-- The check of a row, with the bound `s² ≥ a + 105 b`. -/
def tableOk (r : Row) (κ a b s : ℚ) : Bool :=
  0 < r.m ∧ r.m ≤ 100 ∧ r.bnd ≤ 1000 ∧ r.tab.getD (20 * r.m + 1) 0 = 0 ∧ κ ≤ 1 ∧ 0 ≤ s ∧ s < κ ∧ κ + s < 1 ∧ 0 ≤ a ∧
    1 ≤ b * 9 ^ 8 ∧ a + 105 * b ≤ s ^ 2 ∧ (List.range (20 * r.m)).all (cellOk r κ a b)
/-- The weighted rule, whose mean is the pass rate. -/
def Fw (r : Row) (u : ℝ) : ℝ := r.W (u - r.B) * Real.exp (r.B * u - r.B ^ 2 / 2)
theorem sq_between {lo x hi κ c : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) (a : (lo - κ) ^ 2 ≤ c) (b : (hi - κ) ^ 2 ≤ c) : (x - κ) ^ 2 ≤ c := by
  rcases le_total x κ with h | h <;> nlinarith
variable {r : Row} {κ a b s : ℚ}
theorem Fw_near (h : tableOk r κ a b s) (u : ℝ) : (Fw r u - κ) ^ 2 ≤ a + b * u ^ 8 := by
  simp only [tableOk, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨m0, -, hb, top, κ1, s0, sκ, -, a0, b9, -, cells⟩ := h
  have B0 : 0 ≤ r.B := by unfold Row.B; positivity
  have B1 : r.B ≤ 0.1 := by
    unfold Row.B; rw [div_le_iff₀ (by norm_num)]; have : (r.bnd : ℝ) ≤ 1000 := by exact_mod_cast hb
    linarith
  have ⟨κ0, κ1', a0', b9'⟩ : (0 : ℝ) ≤ κ ∧ (κ : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ a ∧ (1 : ℝ) ≤ b * 9 ^ 8 :=
    ⟨by exact_mod_cast s0.trans sκ.le, by exact_mod_cast κ1, by exact_mod_cast a0, by exact_mod_cast b9⟩
  have b0 : (0 : ℝ) ≤ b := by by_contra n; nlinarith [not_le.1 n]
  have far (h9 : 9 ≤ |u|) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : (x - κ) ^ 2 ≤ a + b * u ^ 8 := by
    have : (9 : ℝ) ^ 8 ≤ u ^ 8 := by rw [← Even.pow_abs (by decide) u]; exact pow_le_pow_left₀ (by norm_num) h9 8
    nlinarith [mul_le_mul_of_nonneg_left this b0]
  have l := idx_le r (u - r.B)
  rcases Nat.eq_zero_or_pos (idx r (u - r.B)) with z | z
  · have : ¬ edge r 0 ≤ u - r.B := fun c => by have := (le_iff_lt_idx (Nat.zero_le _)).1 c; omega
    have hu : u ≤ -9 := by simp only [edge, Nat.cast_zero, zero_div, not_le] at this; linarith
    refine far (le_abs.2 (.inr (by linarith))) (mul_nonneg (W_mem _).1 (Real.exp_pos _).le) ?_
    exact mul_le_one₀ (W_mem _).2 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith))
  obtain ⟨j, hj⟩ : ∃ j, idx r (u - r.B) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos z).symm⟩
  have lo : edge r j ≤ u - r.B := (le_iff_lt_idx (by omega)).2 (by omega)
  rcases (by omega : j = 20 * r.m ∨ j < 20 * r.m) with e | e
  · have h10 : 10 ≤ u - r.B := by
      have : (r.m : ℝ) ≠ 0 := by positivity
      rw [e, edge] at lo; push_cast at lo; rw [mul_div_assoc, div_self this] at lo; linarith
    rw [Fw, W_top top m0 h10, zero_mul]
    exact far (le_abs.2 (.inl (by linarith))) le_rfl zero_le_one
  have hi : u - r.B < edge r (j + 1) := lt_of_not_ge fun c => by have := (le_iff_lt_idx (by omega)).1 c; omega
  have c := cells j e
  simp only [cellOk, decide_eq_true_eq] at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  have eB : (((r.bnd : ℚ) / 10 ^ 4 : ℚ) : ℝ) = r.B := by unfold Row.B; push_cast; rfl
  set B : ℚ := r.bnd / 10 ^ 4
  set uL : ℚ := j / r.m - 10 + B
  set uR : ℚ := uL + 1 / r.m
  have eL : (uL : ℝ) = edge r j + r.B := by simp only [uL, edge, ← eB]; push_cast; rfl
  have eR : (uR : ℝ) = edge r (j + 1) + r.B := by simp only [uR]; push_cast; rw [eL, edge_succ]; ring
  have w0 := (entry_mem r (j + 1)).1
  have m : (((if 0 ≤ uL then uL else if uR ≤ 0 then -uR else 0 : ℚ) : ℝ)) ^ 8 ≤ u ^ 8 := by
    rw [← Even.pow_abs (by decide) u]
    split_ifs with p q
    · exact pow_le_pow_left₀ (by exact_mod_cast p) (le_abs.2 (.inl (by linarith))) 8
    · push_cast; exact pow_le_pow_left₀ (by have : (uR : ℝ) ≤ 0 := by exact_mod_cast q
                                            linarith) (le_abs.2 (.inr (by linarith))) 8
    · simp
  have m' := mul_le_mul_of_nonneg_left m b0
  have d3 := (Rat.cast_le (K := ℝ)).2 c3
  have d4 := (Rat.cast_le (K := ℝ)).2 c4
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_sub, Rat.cast_mul, entryQ_cast] at d3 d4
  rw [Fw, W_idx, hj]
  refine sq_between (mul_le_mul_of_nonneg_left ((exp_near c1).1.trans (Real.exp_le_exp.2 ?_)) w0)
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans (exp_near c2).2) w0) (by linarith) (by linarith) <;>
    push_cast <;> rw [eB] <;> nlinarith
theorem measurable_Fw : Measurable (Fw r) := (measurable_W.comp (by fun_prop)).mul (by fun_prop)
theorem Fw_eq (u : ℝ) : Fw r u = Rf r.B 1 r.W u := (div_one _).symm
theorem integrable_Fw : Integrable (Fw r) γ1 := by
  simpa only [funext Fw_eq] using integrable_Rf (B := r.B) one_pos measurable_W W_mem
theorem integral_Fw : ∫ u, Fw r u ∂γ1 = r.p := by simp only [Fw_eq, integral_Rf, div_one]; rfl
/-- The pass rate lies within `s` of `κ`, and the deviation of the ratio has norm at most `s / p`. -/
theorem table_bounds (h : tableOk r κ a b s) : |r.p - κ| ≤ s ∧ n2 (δf r.B (rule r)) ≤ .ofReal (s / r.p) := by
  have h' := h
  simp only [tableOk, decide_eq_true_eq] at h'
  obtain ⟨-, -, -, -, -, s0, sκ, -, -, -, hs, -⟩ := h'
  have ⟨s0, sκ, hs⟩ : (0 : ℝ) ≤ s ∧ (s : ℝ) < κ ∧ (a : ℝ) + 105 * b ≤ s ^ 2 :=
    ⟨by exact_mod_cast s0, by exact_mod_cast sκ, by exact_mod_cast hs⟩
  have ip : Integrable (fun u : ℝ => (a : ℝ) + b * u ^ 8) γ1 := (integrable_const _).add ((integrable_pow 8).const_mul _)
  have i2 : Integrable (fun u => (Fw r u - κ) ^ 2) γ1 :=
    ip.mono' (by have := @measurable_Fw r; fun_prop) (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact Fw_near h u)
  have e2 : ∫ u, (Fw r u - κ) ^ 2 ∂γ1 ≤ s ^ 2 := (integral_mono i2 ip (Fw_near h)).trans (by
    rw [integral_add (integrable_const _) ((integrable_pow 8).const_mul _), integral_const_mul, moment_eight]; simp; linarith)
  have i1 : Integrable (fun u => 2 * (κ - r.p) * Fw r u + (r.p ^ 2 - κ ^ 2)) γ1 := (integrable_Fw.const_mul _).add (integrable_const _)
  have split (u : ℝ) : (Fw r u - r.p) ^ 2 = (Fw r u - κ) ^ 2 + (2 * (κ - r.p) * Fw r u + (r.p ^ 2 - κ ^ 2)) := by ring
  have i3 : Integrable (fun u => (Fw r u - r.p) ^ 2) γ1 := (i2.add i1).congr (ae_of_all _ fun u => (split u).symm)
  have e3 : ∫ u, (Fw r u - r.p) ^ 2 ∂γ1 = ∫ u, (Fw r u - κ) ^ 2 ∂γ1 - (r.p - κ) ^ 2 := by
    simp only [split]
    rw [integral_add i2 i1, integral_add (integrable_Fw.const_mul _) (integrable_const _), integral_const_mul, integral_Fw]
    simp; ring
  have n3 : 0 ≤ ∫ u, (Fw r u - r.p) ^ 2 ∂γ1 := integral_nonneg fun _ => sq_nonneg _
  have near : |r.p - κ| ≤ s := abs_le_of_sq_le_sq' (by linarith) s0 |> abs_le.2
  have p0 : 0 < r.p := by linarith [(abs_le.1 near).1]
  refine ⟨near, n2_le (div_nonneg s0 p0.le) ?_⟩
  have e (u : ℝ) : δf r.B (rule r) u ^ 2 = (Fw r u - r.p) ^ 2 / r.p ^ 2 := by
    show (Fw r u / r.p - 1) ^ 2 = _; field_simp
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (i3.div_const _) (ae_of_all _ fun _ => by positivity), integral_div, div_pow]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (r.p - κ)]) (by positivity))
end AllLive.Witness
