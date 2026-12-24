import MoulinMajority.Proof.Packed.AlgAll
import MoulinMajority.Proof.Packed.FindRunAll
import MoulinMajority.Proof.Packed.FlowAll
import MoulinMajority.Witness.Packed.Lucky2
import MoulinMajority.Witness.Packed.Values
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

theorem trueRunSums : TrueRunSums := fun G t ht γ o T L => by
  have Z := sizes G t ht
  have full (b) := trueFit G t ht γ o 17 (by norm_num) T b
  choose c hcv using full
  have hcv (b j) (hj : j ∈ holders t b) : pointsOf t o b j = curve (degree t b) (c b) (G.point j) := by
    rw [← hcv b j hj, min_eq_right (by omega)]
    simp only [pointsOf, points, if_pos hj, cut_cut, min_self]
  have A := Check.summed sizes Check.added G t ht _ _ _ L (curves_values ht (pointsOf t o))
  have r2 : 2 * (plan t).k1 - 2 ≤ 6400 := Z.check.2.1.2.2
  have r4 : 2 * ((plan t).k2 + 1) - 2 ≤ 6400 := Z.check.2.2.1.2.2
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [nth_eq, dif_pos (by omega), ← (A e).1, ← sum_congr rfl fun j hj => (Tru.fields_along ht Z hcv L hj e).1]
    exact Tru.sum_quad T (e := e) (n := 13) (len := 16 * (plan t).k1 - 16) (by omega) (by omega) (by omega) fun _ => rfl
  · rw [nth_eq, dif_pos (by omega), ← (A e).2, ← sum_congr rfl fun j hj => (Tru.fields_along ht Z hcv L hj e).2]
    exact Tru.sum_quad T (e := e) (n := 15) (len := 16 * ((plan t).k2 + 1) - 16) (by omega) (by omega) (by omega) fun _ => rfl

theorem premises_hold : Premises := premises trueRun (trueExists sizes causal trueRun (shifts sizes)) trueRunSums
end MoulinMajority.Packed.Wit
