import MoulinHelped.Witness.Controls.RunFitSum4
import MoulinHelped.Witness.Controls.RunFitTau
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem sum_dealers {V : Type} [AddCommMonoid V] (f : Party G3 → V) (h3 : f s3 = 0) :
    ∑ j, f j = ∑ j ∈ t3.dealers.toFinset, f j := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  have : j = s3 := by
    rw [dealers3] at hj
    fin_cases j <;> simp_all [s0, s1, s2, s3]
  rw [this, h3]

theorem tau4_true (T : Table G3) {c c5 : ℕ → Vals}
    (hfit : fit G3.point t3.dealers.toFinset t3.f (walkReply T 3 (walkFlows T 3)).list = some c)
    (hfit5 : fit G3.point t3.dealers.toFinset t3.f (walkReply T 5 (walkFlows T 5)).list = some c5)
    {cd : Bool → ℕ → Vals} (hcd : ∀ b, ∀ j ∈ t3.dealers.toFinset, P0.points t3 j (heldT T j) b = curve 1 (cd b) (G3.point j))
    (m : ℕ) (hm : 8 * m + 8 ≤ 16 * P0.fourth.len - 16) :
    (wide (skip (8 * m, 0) (walkReply T 6 (walkFlows T 6)).sum)).1 =
      P0.field4 (fun b n => (cd b 0 n).1) [] (wide (c 0)).1 (tau2 T) (wide (c5 0)).1 m := by
  refine summing_valueK (t := t3) (o := heldT T) (pads_cancelT T _) (4 + 3) P0.fourth
    (fun j o => P0.field4 (fun b n => (P0.points t3 j o b n).1) [] (wide (c 0)).1 (tau2 T) (wide (c5 0)).1) _ _ ?_ ?_ m hm
  · show ∑ j, (sentBody (walkFlows T 6 j) (ownAt T 6 j)).sum = _
    rw [sum_dealers _ (by rw [sum_six T hfit hfit5]; exact padded_s3 _ _ _ _)]
    exact Finset.sum_congr rfl fun j _ => sum_six T hfit hfit5 j
  · intro m'
    exact masked_sumD T hcd P0.fourth (P0.claim3_affine [] (wide (c 0)).1 (tau2 T) (wide (c5 0)).1)
      (fun k => P0.mask4_affine k) m'
end MoulinHelped.Ablation.Game.Fit
