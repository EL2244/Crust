import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Task
import MoulinMajority.Proof.AlgVals
namespace MoulinMajority
open Finset Polynomial Moulin.Proof Shared.Games

theorem sum_range_list' {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
theorem cut_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  simp only [curve, ← cutL_apply, map_sum, map_smul]

end MoulinMajority
