import Pick.Proof.Heights

/-! # The ranked pick over the nonce -/
noncomputable section
namespace Pick
open Classical MeasureTheory Finset Real
open scoped ENNReal

namespace Nonce
variable {J : ℕ} {X : Type} [AddCommGroup X] (n : Nonce J X)

lemma attempt_ok (h : n.Ok) (x : X) : (n.attempt x).Ok := h.2.2

lemma exp_score (h : n.Ok) (x : X) (k : Fin J) :
    exp ((n.attempt x).score k) = n.mass (x + n.shift k) / n.mass x := by
  simp only [attempt]
  rw [exp_sub, exp_log (h.1 _), exp_log (h.1 _)]

/-- `φ(x) · (e^{θ_k(x)} g_k / Z) = φ(x + ν_k) g_k / Z`. -/
lemma mass_mul_ideal (h : n.Ok) (x : X) (k : Fin J) :
    n.mass x * (n.attempt x).ideal k = n.idealMass k (x + n.shift k) := by
  rw [Attempt.ideal, exp_score n h, idealMass]
  have := (h.1 x).ne'
  simp only [attempt, Attempt.weight, Attempt.total]
  field_simp

lemma summable_shift (h : n.Ok) (k : Fin J) : Summable fun x => n.mass (x + n.shift k) :=
  (Equiv.addRight (n.shift k)).summable_iff.mpr h.2.1.summable

lemma lost_nonneg (x : X) : 0 ≤ (n.attempt x).lost := by
  unfold Attempt.lost
  refine div_nonneg (Finset.sum_nonneg fun i _ => le_max_left _ _) ?_
  exact Finset.sum_nonneg fun i _ => (exp_pos _).le

lemma lost_le (h : n.Ok) (x : X) :
    n.mass x * (n.attempt x).lost ≤ (n.attempt x).total⁻¹ * ∑ _i : Fin J, ∑ j, n.mass (x + n.shift j) := by
  have hx := h.1 x
  unfold Attempt.lost
  rw [div_eq_inv_mul, ← mul_assoc, mul_comm (n.mass x), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => (exp_pos _).le))
  obtain ⟨j, hj⟩ := exists_le_kthLargest (n.attempt x).score i
  calc n.mass x * max 0 (exp (kthLargest (n.attempt x).score i) - exp ((n.attempt x).cap i))
      ≤ n.mass x * exp ((n.attempt x).score j) := by
        refine mul_le_mul_of_nonneg_left (max_le (exp_pos _).le ?_) hx.le
        linarith [exp_le_exp.mpr hj, exp_pos ((n.attempt x).cap i)]
    _ = n.mass (x + n.shift j) := by rw [exp_score n h]; field_simp
    _ ≤ ∑ j, n.mass (x + n.shift j) :=
        Finset.single_le_sum (f := fun j => n.mass (x + n.shift j)) (fun j _ => (h.1 _).le) (Finset.mem_univ j)

end Nonce

theorem overNonce : OverNonce := by
  intro J X _ _ n h
  have hmi : ∀ x, _ := fun x => massIdentity J (n.attempt x) (n.attempt_ok h x)
  have hreal : ∀ k x, n.real k (x + n.shift k) = n.mass x * (n.attempt x).mass k := by
    intro k x; simp [Nonce.real]
  refine ⟨fun k z => ?_, ?_⟩
  · have e : z = (z - n.shift k) + n.shift k := by abel
    rw [e, hreal, ← n.mass_mul_ideal h]
    exact mul_le_mul_of_nonneg_left ((hmi _).1 k) (h.1 _).le
  · -- the gap at challenge `k`, read at the nonce
    let gap : Fin J → X → ℝ := fun k x => n.mass x * ((n.attempt x).ideal k - (n.attempt x).mass k)
    have hgap : ∀ k x, n.idealMass k (x + n.shift k) - n.real k (x + n.shift k) = gap k x := by
      intro k x; simp only [gap]; rw [hreal, ← n.mass_mul_ideal h, mul_sub]
    have hgap_nn : ∀ k x, 0 ≤ gap k x := fun k x =>
      mul_nonneg (h.1 x).le (sub_nonneg.mpr ((hmi x).1 k))
    have hgap_sum : ∀ k, Summable (gap k) := by
      intro k
      refine Summable.of_nonneg_of_le (hgap_nn k) (fun x => ?_)
        ((n.summable_shift h k).mul_right ((n.attempt 0).weight k / (n.attempt 0).total))
      have hm : 0 ≤ (n.attempt x).mass k := measureReal_nonneg
      calc gap k x ≤ n.mass x * (n.attempt x).ideal k := by
            simp only [gap]; exact mul_le_mul_of_nonneg_left (by linarith) (h.1 x).le
        _ = n.mass (x + n.shift k) * ((n.attempt 0).weight k / (n.attempt 0).total) := by
            rw [n.mass_mul_ideal h, Nonce.idealMass, mul_div_assoc]; rfl
    have hlost_sum : Summable fun x => n.mass x * (n.attempt x).lost := by
      refine Summable.of_nonneg_of_le (fun x => mul_nonneg (h.1 x).le (n.lost_nonneg x)) (n.lost_le h) ?_
      have e : (fun x => (n.attempt x).total⁻¹ * ∑ _i : Fin J, ∑ j, n.mass (x + n.shift j)) =
          fun x => (n.attempt 0).total⁻¹ * ∑ _i : Fin J, ∑ j, n.mass (x + n.shift j) := rfl
      rw [e]
      exact Summable.mul_left _ (summable_sum fun i _ => summable_sum fun j _ => n.summable_shift h j)
    calc ∑ k, ∑' z, (n.idealMass k z - n.real k z) = ∑ k, ∑' x, gap k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← (Equiv.addRight (n.shift k)).tsum_eq]
          exact tsum_congr fun x => hgap k x
      _ = ∑' x, ∑ k, gap k x := (Summable.tsum_finsetSum fun k _ => hgap_sum k).symm
      _ ≤ ∑' x, n.mass x * (n.attempt x).lost := by
          refine Summable.tsum_le_tsum (fun x => ?_) (summable_sum fun k _ => hgap_sum k) hlost_sum
          simp only [gap]
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hmi x).2 (h.1 x).le
      _ = n.lostMean := rfl

end Pick
