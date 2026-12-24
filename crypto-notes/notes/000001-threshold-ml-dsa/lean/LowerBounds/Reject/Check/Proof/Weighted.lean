import LowerBounds.Reject.Check.Statement
import LowerBounds.Reject.Proof.Quantile
/-! # The weighted bound for one party in `L¹` distance

The proof of `oneParty_quantile` with a level `M z` that depends on the response. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z : Type}

theorem shown_le_mulW (A : Party U R Z) (ψ : U × R → ℝ≥0∞) (M : Z → ℝ≥0∞)
    (h : ∀ x ∈ A.state.support, ψ x ≤ M (A.resp x.1 x.2))
    (u : U) (hu : u ∈ A.key.support) (z : Z) : A.shown ψ u z ≤ M z * A.shown 1 u z := by
  unfold Party.shown
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  split_ifs with hr
  · by_cases h0 : A.nonce u r = 0
    · simp [h0]
    · have : (u, r) ∈ A.state.support := by
        rw [PMF.mem_support_iff, Party.state_apply]; exact mul_ne_zero hu h0
      rw [Pi.one_apply, mul_one, mul_comm (M z)]
      have h1 := h _ this
      simp only at h1
      rw [hr] at h1
      exact mul_le_mul_of_nonneg_left h1 zero_le
  · simp

theorem weighted_quantile (A : Party U R Z) (E : ErrorMeasure U Z) (hE : E.err = l1Error A.key) (g : Z → ℝ≥0∞)
    (π : ℝ≥0∞) (hπ : π ≠ 0) (hq : ∀ z, π ≤ mean A.key fun u => if A.shown 1 u z ≤ g z then 1 else 0) :
    Weighted A E g (1 + π⁻¹) := by
  intro ψ M hM
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · rw [mean_state]; simp
  have hπ1 : π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((hq z₀).trans (mean_le_one _ fun u => by split_ifs <;> simp))
  have hlam : 1 + π⁻¹ ≠ ⊤ := by simp [hπ]
  rw [hE, l1Error, ENNReal.mul_iInf_of_ne (by simp) hlam, ENNReal.add_iInf]
  refine le_iInf fun G => ?_
  set F := A.shown ψ
  let e : Z → ℝ≥0∞ := fun z => mean A.key fun u => (F u z - G z) + (G z - F u z)
  have hG : ∀ z, G z ≤ g z * M z + π⁻¹ * e z := by
    intro z
    have h1 : π * (G z - g z * M z) ≤ e z := by
      calc π * (G z - g z * M z) ≤ (mean A.key fun u => if A.shown 1 u z ≤ g z then 1 else 0) * (G z - g z * M z) :=
            mul_le_mul_of_nonneg_right (hq z) zero_le
        _ = mean A.key fun u => (if A.shown 1 u z ≤ g z then 1 else 0) * (G z - g z * M z) := by
            simp only [mean, ← ENNReal.tsum_mul_right, mul_assoc]
        _ ≤ e z := mean_mono _ fun u hu => by
            split_ifs with h
            · rw [one_mul]
              refine le_add_left (tsub_le_tsub_left ?_ _)
              rw [mul_comm]
              exact (shown_le_mulW A ψ M hM u hu z).trans (mul_le_mul_of_nonneg_left h zero_le)
            · simp
    have h2 : G z - g z * M z ≤ π⁻¹ * e z := by
      calc G z - g z * M z = π⁻¹ * (π * (G z - g z * M z)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hπ hπ1, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 zero_le
    rwa [tsub_le_iff_left] at h2
  have hF : ∀ z, (mean A.key fun u => F u z) ≤ g z * M z + (1 + π⁻¹) * e z := by
    intro z
    calc _ ≤ mean A.key fun u => G z + ((F u z - G z) + (G z - F u z)) :=
          mean_mono _ fun u _ => by rw [← add_assoc]; exact le_add_right le_add_tsub
      _ = G z + e z := by rw [mean_add, mean_const]
      _ ≤ g z * M z + π⁻¹ * e z + e z := add_le_add_left (hG z) _
      _ = _ := by ring
  rw [mean_state]
  refine (ENNReal.tsum_le_tsum hF).trans (le_of_eq ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  congr 2
  simp only [e, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem weightedQuantile_holds : WeightedQuantile := fun _ _ _ A E hE g π hπ hq => weighted_quantile A E hE g π hπ hq

end LowerBounds.Reject.Check
