import Refine.MoulinMajorityFull.Proof.Game.Run.CopyDealEq
import Refine.MoulinMajorityFull.Proof.Game.Run.CopyFitEq
import MoulinMajority.Model.Online
open Moulin
namespace MoulinMajority
open Finset Moulin.Proof Shared.Games

theorem foldl_range_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (List.range n).foldl (fun s k => s + f k) 0 = ∑ k ∈ range n, f k := by rw [foldl_add_eq', zero_add, sum_range_list']
theorem foldl_if_sum {M : Type} [AddCommMonoid M] (n : ℕ) (p : ℕ → Bool) (f : ℕ → M) :
    (List.range n).foldl (fun s k => if p k then s + f k else s) 0 = ∑ k ∈ range n, if p k then f k else 0 := by
  rw [← foldl_range_sum]; congr 1; funext s k; split_ifs <;> simp
def admittedC (r : Row) (gv : Fp) (j : ℕ) : Bool := let lo : ℕ := 2 ^ 37 * j; let hi : ℕ := min (lo + 2 ^ 37) P - 1
  decide (r.wlo ≤ (gv - hi).val ∧ (gv - hi).val ≤ (gv - lo).val ∧ (gv - lo).val < r.whi)
def accC (r : Row) (gv : Fp) (τ : ℕ) (o : OutputShares) : Fp := let c := o (.noise τ)
  (List.range 120).foldl (fun s j => if admittedC r gv j then s + (c (1 + j)).1 else s) 0
theorem admittedC_iff (r : Row) (gv : Fp) (j : ℕ) : admittedC r gv j = true ↔ Admitted r gv j := by
  simp only [admittedC, Admitted, decide_eq_true_eq]
open Classical in
theorem accC_eq (r : Row) (gv : Fp) (τ : ℕ) (o : OutputShares) :
    accC r gv τ o = ∑ j ∈ range 120 with Admitted r gv j, (o (.noise τ) (1 + j)).1 := by
  unfold accC
  rw [sum_filter]
  refine (foldl_if_sum 120 _ _).trans (sum_congr rfl fun j _ => ?_)
  simp only [admittedC_iff]
end MoulinMajority
