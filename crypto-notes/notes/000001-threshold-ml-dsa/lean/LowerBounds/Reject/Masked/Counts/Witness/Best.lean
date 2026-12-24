import LowerBounds.Reject.Masked.Counts.Witness.BestExists
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # The premises of the counts can be met

At 17 of 25, for any data and ML-DSA-65 challenges, with the hard pair `(1.41, 6.3)`, every set can sign with a key-free
proof and a positive chance of a pass, on the replicated sharing and on a best sharing. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory Finset
open LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (negacyclic width65 Hard)

namespace Even
variable {N T M : ℕ} {D : Type} [MeasurableSpace D]

/-- A signer set at ML-DSA-65's numbers, with a test that never passes. -/
def idle (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) (a : Fin M → ℝ) (ρ₁ ρ₂ : ℝ) : Model T 11 256 M D where
  data := data
  chal d := negacyclic (c d)
  width := width65
  spread r := if r.val < 5 then ρ₁ else ρ₂
  key := a
  acc _ _ _ := 0

theorem idle_ok (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) (a : Fin M → ℝ) (ρ₁ ρ₂ : ℝ) : (idle T data c a ρ₁ ρ₂).Ok 49 := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure data), fun i j => ?_, measurable_const, fun _ _ _ => zero_le_one, fun r => ?_, by norm_num, fun d =>
    ⟨by simp [idle, Gauss.row_sq (hc d)], (Gauss.negacyclic_ok (hc d)).2⟩⟩
  · have h : Measurable fun d => (c d (i - j) : ℝ) :=
      (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply _).comp hm)
    simp only [idle, negacyclic]
    split_ifs
    exacts [h, h.neg]
  · simp only [idle, width65]; split_ifs <;> norm_num

/-- If each set has parts, each set signs with a positive chance. -/
theorem all_sign (hT : 1 ≤ T) (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) {a : Fin M → ℝ} {ψ : Sets N (T - 1) → Fin M → ℝ}
    (hv : ∀ S, ∃ v, Parts a (miss S) ψ v) (ρ₁ ρ₂ : ℝ) : ∃ P : Sets N T → Model T 11 256 M D, ∀ S,
      (P S).data = data ∧ (∀ d, (P S).chal d = negacyclic (c d)) ∧ Signs a ψ ρ₁ ρ₂ S (P S) ∧ 0 < (P S).pass := by
  choose v hv using hv
  choose acc h1 h2 h3 using fun S => witness_cut T 11 256 M D _ (idle T data c a ρ₁ ρ₂) (miss S) ψ (v S) 49 (1 / 2 ^ 64)
    (idle_ok data hm hc a ρ₁ ρ₂) (miss_nonempty hT S) (hv S) (by positivity)
  exact ⟨fun S => { idle T data c a ρ₁ ρ₂ with acc := acc S }, fun S =>
    ⟨rfl, fun _ => rfl, ⟨h1 S, rfl, rfl, fun _ => rfl, h2 S⟩, h3 S⟩⟩

end Even

/-- **Witness for all sharings.** For any data and ML-DSA-65 challenges, some sharing among 25 parties meets every premise
of `AnySharing`, and each set of 17 passes with a positive chance. -/
theorem witness_all (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Model 17 11 256 M D),
      Sharing a ψ ∧ Hard 1.41 6.3 ∧ ∀ S, (P S).data = data ∧ (∀ d, (P S).chal d = negacyclic (c d)) ∧
        Signs a ψ 6.3 1.41 S (P S) ∧ 0 < (P S).pass := by
  obtain ⟨P, hP⟩ := Even.all_sign (N := 25) (T := 17) (by norm_num) data hm hc (Even.parts_unit (by norm_num)) 6.3 1.41
  exact ⟨_, _, _, P, Even.sharing_unit, Gauss.hard_vertex, hP⟩

/-- **Witness for the best sharing.** For any data and ML-DSA-65 challenges, a best sharing among 25 parties meets every
premise of `BestSharing` at each set of 17, which passes with a positive chance. -/
theorem witness_best (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Model 17 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ Hard 1.41 6.3 ∧ ∀ S, (P S).data = data ∧ (∀ d, (P S).chal d = negacyclic (c d)) ∧
        Signs a ψ 6.3 1.41 S (P S) ∧ 0 < (P S).pass := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best 25 17 (by norm_num) (by norm_num)
  obtain ⟨P, hP⟩ := Even.all_sign (N := 25) (T := 17) (by norm_num) data hm hc
    (parts_of_best 25 17 M (by norm_num) a ψ ha hb) 6.3 1.41
  exact ⟨M, a, ψ, P, ha, hb, Gauss.hard_vertex, hP⟩

end LowerBounds.Reject.Masked.Witness
