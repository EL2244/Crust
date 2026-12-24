import LowerBounds.Reject.Talk.Calls.Witness.Basic
import LowerBounds.Reject.Talk.Calls.Edges.Statement
/-! # The budget of 133 attempts can be met, and the counts need it -/
namespace LowerBounds.Reject.Talk
open Finset Common
open scoped ENNReal

/-- At 17 parties on equal pieces, one call among all parties meets every premise of `Edges17`. -/
theorem witness_edges (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Calls 17 11 256 1 D Unit Bool (Fin 1) ℝ, P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧
      1 / 134 ≤ P.pass ∧ (∀ j r, P.share j r ≤ 1 / 17) ∧ ∀ i, P.Party 0 i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := oneCall_ok (Gauss.control_checked data c hc).2.2
  refine ⟨_, rfl, fun _ _ => rfl, h1, h2, h3, le_trans ?_ h5,
    fun _ _ => by simp [oneCall, grouped, Gauss.joint65, Gauss.equal65], h4⟩
  rw [one_div, one_div, ENNReal.inv_le_inv]; exact_mod_cast (by norm_num : 22 ≤ 134)

/-- A protocol that meets every premise of `Edges17` but the budget passes with positive chance, and at most one pair
meets. -/
theorem control_one_pair (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Calls 17 11 256 1 D Unit Bool (Fin 16) ℝ, P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧
      (∀ j r, P.share j r ≤ 1 / 17) ∧ 1 / ((1080000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.meet.edgeSet.ncard ≤ 1 := by
  have hF := pair_factors data c
  have h := pair_ok data c hc
  have one : ∀ (a : Fin 16) (i j : Fin 17), i ∈ pairGroup a → j ∈ pairGroup a → i ≠ j → s(i, j) = s(0, 1) := by
    decide +kernel
  refine ⟨grouped (pair65 data c) pairGroup (pairKeep data c), rfl, fun _ _ => rfl, grouped_ok hF,
    grouped_mldsa65 (Gauss.mldsa65_equal (by norm_num) hc hF.testOk) _ _, grouped_keyFree hF h.1,
    fun _ _ => by simp [grouped, pair65, Gauss.equal65], h.2.trans (grouped_pass hF).ge, ?_⟩
  refine (Set.ncard_le_ncard (t := {s(0, 1)}) (fun e he => ?_)).trans (by simp)
  induction e using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet, Calls.meet, SimpleGraph.iSup_adj] at he
    obtain ⟨d, hij, ⟨_, _, _, _, a, -, h1, h2⟩ | ⟨_, _, _, _, a, -, h2, h1⟩⟩ := he <;>
      exact one a i j (grouped_takes h1) (grouped_takes h2) hij

end LowerBounds.Reject.Talk
