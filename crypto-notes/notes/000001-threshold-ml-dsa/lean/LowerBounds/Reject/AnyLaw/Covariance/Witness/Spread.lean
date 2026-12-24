import LowerBounds.Reject.AnyLaw.Covariance.Statement
import LowerBounds.Reject.Gauss.Proof.Challenge
/-! # Pieces with independent coefficients meet the bounds on covariances -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec width65 negacyclic)
open scoped ENNReal NNReal

/-- An ML-DSA-65 challenge meets the condition on challenges. -/
theorem challengeOk_negacyclic {c : Fin 256 → ℤ} (hc : IsChallenge c) : ChallengeOk 49 (negacyclic c) :=
  ⟨by simp [Gauss.row_sq hc], (Gauss.negacyclic_ok hc).2⟩

/-- The variance of a linear form in independent coefficients. -/
theorem evariance_pi {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, MemLp id 2 (μ i)) (a : ι → ℝ) :
    evariance (fun y => ∑ i, a i * y i) (Measure.pi μ) = ENNReal.ofReal (∑ i, a i ^ 2 * Var[id; μ i]) := by
  have h1 : ∀ i, MemLp (fun x => a i * x) 2 (μ i) := fun i => (h i).const_mul (a i)
  have h2 : MemLp (fun y : ι → ℝ => ∑ i, a i * y i) 2 (Measure.pi μ) :=
    memLp_finsetSum _ fun i _ => (h1 i).comp_measurePreserving (measurePreserving_eval μ i)
  have e := variance_sum_pi (μ := μ) h1
  rw [← ofReal_variance h2, show (fun y : ι → ℝ => ∑ i, a i * y i) = ∑ i, fun y : ι → ℝ => a i * y i from
    funext fun y => by simp, e]
  exact congrArg _ (sum_congr rfl fun i _ => variance_const_mul (a i) id (μ i))

/-- In each direction the variance is at most `1 / T` of the nonce's. -/
def Equal (T : ℕ) (μ : Measure (Vec 11 256)) : Prop :=
  ∀ a : Vec 11 256, evariance (fun y => ∑ rk, a rk * y rk) μ ≤ ENNReal.ofReal ((∑ rk, (width65 rk.1 * a rk) ^ 2) / T)

theorem equal_pi {T : ℕ} (μ : Fin 11 × Fin 256 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (h : ∀ i, MemLp id 2 (μ i))
    (hv : ∀ i, Var[id; μ i] ≤ width65 i.1 ^ 2 / T) : Equal T (Measure.pi μ) := fun a => by
  rw [evariance_pi μ h, sum_div]
  refine ENNReal.ofReal_le_ofReal (sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)).trans_eq ?_)
  ring

theorem Equal.trace_le {T : ℕ} {μ : Measure (Vec 11 256)} (h : Equal T μ) {C : Matrix (Fin 256) (Fin 256) ℝ}
    (hC : ChallengeOk 49 C) (r : Fin 11) : trace C μ r ≤ ENNReal.ofReal (256 * 49 * width65 r ^ 2 / T) := by
  have e : ∀ b, evariance (fun y : Vec 11 256 => ∑ a, C a b * y (r, a)) μ ≤
      ENNReal.ofReal ((∑ a, C a b ^ 2) * width65 r ^ 2 / T) := fun b => by
    convert h fun rk => if rk.1 = r then C rk.2 b else 0 using 3
    · simp [Fintype.sum_prod_type, ite_mul]
    · simp only [Fintype.sum_prod_type, mul_ite, mul_zero, ite_pow, sum_mul]
      rw [sum_eq_single r (fun r' _ h' => by simp [h']) (by simp)]
      exact sum_congr rfl fun a _ => by rw [if_pos rfl]; ring
  refine (sum_le_sum fun b _ => e b).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity, ← sum_div, ← sum_mul, sum_comm, hC.1]
  norm_num

theorem Equal.shares {T : ℕ} {μ : Measure (Vec 11 256)} (h : Equal T μ) {C : Matrix (Fin 256) (Fin 256) ℝ}
    (hC : ChallengeOk 49 C) : Shares C μ 124000 24500 (1 / T) (1 / T) := by
  constructor
  · refine (sum_le_sum (g := fun _ => ENNReal.ofReal (256 * 49 * 124000 ^ 2 / T)) fun r hr => ?_).trans_eq ?_
    · simpa only [width65, if_pos (mem_filter.1 hr).2] using h.trace_le hC r
    · rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity, sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide]
      congr 1; ring
  · refine (sum_le_sum (g := fun _ => ENNReal.ofReal (256 * 49 * 24500 ^ 2 / T)) fun r hr => ?_).trans_eq ?_
    · simpa only [width65, if_neg (not_lt.2 (mem_filter.1 hr).2)] using h.trace_le hC r
    · rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity, sum_const, show #{r : Fin 11 | 5 ≤ r.val} = 6 by decide]
      congr 1; ring

variable {T : ℕ} {D : Type} [MeasurableSpace D] {P : Parties T D (Vec 11 256) (Vec 11 256)}

theorem sum_inv_le (T : ℕ) : ∑ _j : Fin T, (1 / T : ℝ) ≤ 1 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]; exact div_self_le_one _

theorem narrow_of_equal (h : ∀ j d, Equal T (P.pieceDist j d)) : Narrow P := fun d a => by
  refine (sum_le_sum fun j _ => h j d a).trans ?_
  have h0 : 0 ≤ ∑ rk : Fin 11 × Fin 256, (width65 rk.1 * a rk) ^ 2 := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_congr rfl fun _ _ => div_eq_mul_one_div _ (T : ℝ), ← mul_sum]
  exact mul_le_of_le_one_right h0 (sum_inv_le T)

theorem fixedSplit_of_equal {C : D → Matrix (Fin 256) (Fin 256) ℝ} (hC : ∀ d, ChallengeOk 49 (C d))
    (h : ∀ j d, Equal T (P.pieceDist j d)) : FixedSplit P C :=
  ⟨fun _ => 1 / T, fun _ => 1 / T, fun _ => ⟨by positivity, by positivity⟩, sum_inv_le T, sum_inv_le T,
    fun j d => (h j d).shares (hC d)⟩

end LowerBounds.Reject.AnyLaw.Covariance
