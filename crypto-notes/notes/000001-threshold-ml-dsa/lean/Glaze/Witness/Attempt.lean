import Glaze.Proof.Release

/-! # Glaze: the premises on one attempt can be met, and a large ripple breaks the bounds -/
noncomputable section
namespace Glaze.Witness
open MeasureTheory ProbabilityTheory Glaze
open scoped Matrix RealInnerProductSpace

/-- A signer at the smallest size with a rest that is not zero: `Σ = 2`, `X = 1`, `κ = 1`, `c = 1`, `B = 2`. -/
def smallSigner : Party 1 1 := ⟨(2 : ℝ) • 1, 1, 1, EuclideanSpace.single 0 1, 2⟩

lemma smallSigner_ok : smallSigner.Ok := by
  refine ⟨Matrix.PosDef.one.smul two_pos, by simp [smallSigner], ?_, ?_⟩
  · simp [smallSigner, Party.kc]
  · have : smallSigner.cov - smallSigner.lift * smallSigner.liftᵀ = 1 := by
      simp only [smallSigner, Party.lift, inv_one, Matrix.mul_one, Matrix.transpose_one]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [this]; exact Matrix.PosSemidef.one

lemma smallSigner_shiftSq : smallSigner.shiftSq = 1 / 2 := by
  have : smallSigner.cov⁻¹ = (1 / 2 : ℝ) • 1 := Matrix.inv_eq_left_inv (by simp [smallSigner, smul_smul])
  rw [Party.shiftSq, this]
  simp [smallSigner, Party.shift, inner_smul_right]

/-- Two signers whose responses are shifted by the key meet `Signers` at `D₀ = 1`. -/
theorem signers_met : Signers (fun _ : Fin 2 => smallSigner) 1 ∧ smallSigner.shiftSq ≠ 0 := by
  refine ⟨⟨two_pos, one_pos, fun _ => ⟨smallSigner_ok, ?_⟩⟩, ?_⟩ <;> rw [smallSigner_shiftSq]
  · norm_num [smallSigner]
  · norm_num

/-- At `D₀ = 1` every table has a ripple of at most `10⁻⁴`, so with `signers_met` all premises of `OneAttempt` hold together. -/
theorem ripple_met {N : ℕ} (table : Fin N → ℝ) (hN : 0 < N) : ripple table 1 ≤ 1 / 10 ^ 4 := by
  have term : ∀ k : ℕ, ‖coeff table (k + 1)‖ * Real.exp (-freq (k + 1) ^ 2 * 1 ^ 2 / 2) ≤
      (1 / 2 ^ 16 : ℝ) * (1 / 2 ^ 16) ^ k := fun k => by
    have hk : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hf : 6 * (k + 1 : ℝ) ≤ freq (k + 1) := by
      unfold freq
      push_cast
      rw [le_div_iff₀ log_two_pos']
      nlinarith [Real.pi_gt_three, Real.log_two_lt_d9]
    have h1 : Real.exp (-1) ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
    calc _ ≤ Real.exp (-freq (k + 1) ^ 2 * 1 ^ 2 / 2) :=
          mul_le_of_le_one_left (Real.exp_pos _).le (Proof.norm_coeff_le table hN _)
      _ ≤ Real.exp (((16 * (k + 1) : ℕ) : ℝ) * -1) := Real.exp_le_exp.2 (by push_cast; nlinarith)
      _ ≤ (1 / 2) ^ (16 * (k + 1)) := by
          rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1 _
      _ = _ := by rw [pow_mul, pow_succ']; norm_num
  have geo : HasSum (fun k : ℕ => (1 / 2 ^ 16 : ℝ) * (1 / 2 ^ 16) ^ k) ((1 / 2 ^ 16) * (1 - 1 / 2 ^ 16)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have := Summable.tsum_le_tsum term (Summable.of_nonneg_of_le (fun k => by positivity) term geo.summable) geo.summable
  rw [geo.tsum_eq] at this
  unfold ripple
  norm_num at this ⊢
  linarith

/-- Control: with a ripple of `ε = 0.9` in place of `ε ≤ 10⁻⁴`, the weights divided by their mean leave `1 ± 2.01 ε` at a
point of mass one tenth. -/
theorem large_ripple_fails : ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (e : Bool → ℝ), (∀ y, Q {y} ≠ 0) ∧
    (∀ y, |e y| ≤ 0.9) ∧ ¬ NearOne Q (fun y => (1 + e y) * (1 + 0) / ∫ z, (1 + e z) * (1 + 0) ∂Q) 0.9 := by
  have s : (9 / 10 : NNReal) + 1 / 10 = 1 := by norm_num
  refine ⟨(9 / 10 : NNReal) • Measure.dirac false + (1 / 10 : NNReal) • Measure.dirac true, ⟨?_⟩,
    fun y => if y then 0.9 else -0.9, fun y => ?_, fun y => ?_, fun h => ?_⟩
  · simp only [Measure.add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
    exact_mod_cast s
  · cases y <;> simp
  · cases y <;> norm_num [abs_of_pos]
  · have := h.2.1 true
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac] at this
    norm_num [NNReal.smul_def, abs_of_pos] at this

end Glaze.Witness
