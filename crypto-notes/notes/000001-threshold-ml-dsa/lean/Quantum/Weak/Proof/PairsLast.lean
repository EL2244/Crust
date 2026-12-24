import Quantum.Weak.Proof.PairsInv
/-! # No test against the pass w, and the symmetry of the distance -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε ι : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)

theorem M_sub_comm (u v : S.Basis → ℂ) : M (u - v) = M (v - u) := by unfold M; rw [mass_sub_comm]
theorem dd_symm (w w' : ℝ) (t : Tree S Q R α) (s u v e) :
    dd E val h hit stop w w' t s u v e = dd E val h hit stop w' w t s v u e := by
  induction t generalizing s u v e with
  | ret a => exact M_sub_comm u v
  | draw p k ih => simp only [dd, ih]
  | ask x k ih => simp only [dd, ih, M_sub_comm u v]
  | act m op k ih => simp only [dd, ih]
  | layer l f k ih => simp only [dd, ih]

theorem wsum_one (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) (D A : ι → ℝ≥0∞) (c1 c2 m : ℝ≥0∞)
    (h : ∀ i, w i ≠ 0 → D i ≤ c1 * m + c2 * A i) : ∑' i, w i * D i ≤ c1 * m + c2 * ∑' i, w i * A i := by
  calc ∑' i, w i * D i ≤ ∑' i, w i * (c1 * m + c2 * A i) := wsum_le h
    _ = _ := by rw [wsum_add, wsum_mul, wsum_mul, ENNReal.tsum_mul_right, hw, one_mul]

theorem one_le_of {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d : ℕ} (hab : 1 / a + d / b ≤ 1) : 1 ≤ a := by
  have h0 : (0 : ℝ) ≤ d / b := by positivity
  have : 1 / a ≤ 1 := by linarith
  rwa [div_le_one ha] at this

/-- The runs with no test and with pass w: for weights 1/a and d/b that sum to at most one. -/
theorem last_inv {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) {b : ℝ} (hb : 0 < b) {t : Tree S Q R α} {c ok q d n}
    (ht : t.Caps c ok q d n) {a : ℝ} (ha : 0 < a) (hab : 1 / a + d / b ≤ 1) (s u v e) :
    dd E val h hit stop 1 w t s u v e ≤ .ofReal a * M (u - v) +
      .ofReal (b * (1 - w) ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w t v s e := by
  induction t generalizing s u v e q d n a with
  | ret x =>
    simp only [dd, wt, mul_zero, add_zero]
    calc M (u - v) = 1 * M (u - v) := (one_mul _).symm
      _ ≤ _ := by gcongr; exact ENNReal.one_le_ofReal.2 (one_le_of ha hb hab)
  | draw p k ih =>
    simp only [dd, wt]
    exact wsum_one _ p.tsum_coe _ _ _ _ _ fun r hr => ih r (ht r ((PMF.mem_support_iff p r).2 hr)) ha hab s u v e
  | ask x k ih =>
    simp only [dd, wt]
    by_cases h1 : hit s x
    · simp only [h1, if_true, true_or, mul_zero, add_zero]
      calc M (u - v) = 1 * M (u - v) := (one_mul _).symm
        _ ≤ _ := by gcongr; exact ENNReal.one_le_ofReal.2 (one_le_of ha hb hab)
    · by_cases h2 : stop s x
      · simp only [h1, h2, if_false, if_true, or_true, mul_zero, add_zero]
        calc M (u - v) = 1 * M (u - v) := (one_mul _).symm
          _ ≤ _ := by gcongr; exact ENNReal.one_le_ofReal.2 (one_le_of ha hb hab)
      · simp only [h1, h2, if_false, or_self]
        exact wsum_one _ (PMF.tsum_coe _) _ _ _ _ _ fun r _ => ih r.1.1 (ht.2 r.1.1) ha hab r.1.2 u v r.2
  | act m op k ih =>
    simp only [dd, wt]
    calc ∑ o, dd E val h hit stop 1 w (k o) s (op o *ᵥ u) (op o *ᵥ v) e
        ≤ ∑ o, (.ofReal a * M (op o *ᵥ u - op o *ᵥ v) +
            .ofReal (b * (1 - w) ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w (k o) (op o *ᵥ v) s e) :=
          Finset.sum_le_sum fun o _ => ih o (ht.2 o) ha hab s _ _ e
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M_op_sub ht.1 u v]
  | layer l f k ih =>
    simp only [dd, wt]
    rw [scale_one, scale_sub_cut w _ v]
    obtain ⟨-, -, d1, hk⟩ := ht
    set P := Meets (hit s) l f
    set x := adds val h f s e
    -- the weight of the rest: 1/a' = 1/a + 1/b
    set a' : ℝ := 1 / (1 / a + 1 / b)
    have ha' : 0 < a' := by positivity
    have inv' : 1 / a' = 1 / a + 1 / b := by simp only [a', one_div_one_div]
    have hab' : 1 / a' + ((d - 1 : ℕ) : ℝ) / b ≤ 1 := by
      rw [inv', Nat.cast_sub d1, Nat.cast_one]
      have : 1 / a + 1 / b + (↑d - 1) / b = 1 / a + ↑d / b := by field_simp; ring
      linarith
    have I := ih hk ha' hab' s (shift l x (scale 1 P u)) (shift l x (scale w P v)) e
    rw [M_layer, scale_one, scale_sub_cut] at I
    -- split u - (v - (1 - w) • cut P v) with the weights a'/a and a'/b
    have hp : 0 < a' / a := by positivity
    have hp1 : a' / a < 1 := by
      rw [div_lt_one ha]
      have hb' : 0 < 1 / b := by positivity
      have : 1 / a < 1 / a' := by rw [inv']; linarith
      exact (one_div_lt_one_div ha ha').1 this
    have sp := mass_add_weights (u - v) (((1 - w : ℝ) : ℂ) • cut P v) hp hp1
    have e1 : u - (v - ((1 - w : ℝ) : ℂ) • cut P v) = (u - v) + ((1 - w : ℝ) : ℂ) • cut P v := by abel
    have e2 : mass (((1 - w : ℝ) : ℂ) • cut P v) = (1 - w) ^ 2 * mass (cut P v) := by
      rw [mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e3 : a' * (mass (u - v) / (a' / a)) = a * mass (u - v) := by field_simp
    have e4 : a' * ((1 - w) ^ 2 * mass (cut P v) / (1 - a' / a)) = b * (1 - w) ^ 2 * mass (cut P v) := by
      have : 1 - a' / a = a' / b := by
        have h2 : a' * (1 / a + 1 / b) = 1 := by rw [← inv']; field_simp
        have key : a' * b + a' * a = a * b := by field_simp at h2; linear_combination h2
        field_simp; linear_combination -key
      rw [this]; field_simp
    have key : .ofReal a' * M (u - (v - ((1 - w : ℝ) : ℂ) • cut P v)) ≤
        .ofReal a * M (u - v) + .ofReal (b * (1 - w) ^ 2) * M (cut P v) := by
      rw [e1]; unfold M
      have m0 := mass_nonneg (u - v); have m1 := mass_nonneg (cut P v)
      rw [← ENNReal.ofReal_mul ha'.le, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (sp.trans (le_of_eq (by rw [e2]))) ha'.le
      rw [mul_add, e3, e4] at this; linarith
    calc dd E val h hit stop 1 w k s (shift l x u) (shift l x (v - ((1 - w : ℝ) : ℂ) • cut P v)) e
        ≤ .ofReal a' * M (u - (v - ((1 - w : ℝ) : ℂ) • cut P v)) +
          .ofReal (b * (1 - w) ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (v - ((1 - w : ℝ) : ℂ) • cut P v)) s e := I
      _ ≤ (.ofReal a * M (u - v) + .ofReal (b * (1 - w) ^ 2) * M (cut P v)) +
          .ofReal (b * (1 - w) ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (v - ((1 - w : ℝ) : ℂ) • cut P v)) s e := by
          gcongr
      _ = _ := by ring
end Quantum.Weak
