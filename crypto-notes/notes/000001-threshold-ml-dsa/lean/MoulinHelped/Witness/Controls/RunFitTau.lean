import MoulinHelped.Witness.Controls.RunFitCoin2
import MoulinHelped.Witness.Controls.RunFitSums
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem s3_ne_of_dealer {j : Party G3} (hj : j ∈ t3.dealers.toFinset) : j ≠ s3 := fun h => s3_not_dealer (h ▸ hj)

theorem dealer_curves (T : Table G3) : ∃ c : Bool → ℕ → Vals, ∀ b, ∀ j ∈ t3.dealers.toFinset,
    P0.points t3 j (heldT T j) b = curve 1 (c b) (G3.point j) := by
  obtain ⟨cp, hcp⟩ := plain_curve T
  obtain ⟨ck, hck⟩ := honest_curve T
  refine ⟨fun b => if b then ck else cp, fun b j hj => ?_⟩
  cases b with
  | false => exact hcp j (List.mem_toFinset.1 hj)
  | true =>
    have hj3 : j.val ≠ 3 := fun h => s3_ne_of_dealer hj (Fin.ext h)
    simp only [if_true]
    rw [held_bump T j, hck j]
    simp [bump, hj3]

theorem masked_sumD (T : Table G3) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t3.dealers.toFinset, P0.points t3 j (heldT T j) b = curve 1 (c b) (G3.point j))
    (R : Fold) {Cl : Dealt → InnerProduct} (hC : ClaimAffine Cl)
    {ρ : Dealt → ℕ → Kp} (hρ : ∀ m, Check.Affine fun v => ρ v m)
    (m : ℕ) :
    ∑ j ∈ t3.dealers.toFinset, (weightIn t3.dealers.toFinset j).1 •
      R.masked (Cl (fun b n => (P0.points t3 j (heldT T j) b n).1)) (ρ (fun b n => (P0.points t3 j (heldT T j) b n).1)) m =
      R.masked (Cl (fun b n => (c b 0 n).1)) (ρ (fun b n => (c b 0 n).1)) m := by
  have h := (Quad.masked R hC hρ m 1 c).at_zero dealers_nodes3.1 (fun a ha => (dealers_nodes3.2 a ha).2)
    (by rw [dealers_card3])
  rw [← Quad.onCurve_zero, ← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : (fun b n => (P0.points t3 j (heldT T j) b n).1) = Quad.onCurve 1 c (G3.point j) := by
    funext b n
    rw [hc b j hj]
  rw [e, weightIn, if_pos hj]
def vOf (T : Table G3) (j : Party G3) : Dealt := fun b n => (P0.points t3 j (heldT T j) b n).1
def tau2 (T : Table G3) : Sums :=
  fun m => (wide (skip (8 * m.val, 0) (walkReply T 4 (walkFlows T 4)).sum)).1

theorem sum_six (T : Table G3) {c c5 : ℕ → Vals}
    (hfit : fit G3.point t3.dealers.toFinset t3.f (walkReply T 3 (walkFlows T 3)).list = some c)
    (hfit5 : fit G3.point t3.dealers.toFinset t3.f (walkReply T 5 (walkFlows T 5)).list = some c5) (j : Party G3) :
    (sentBody (walkFlows T 6 j) (ownAt T 6 j)).sum = (heldT T j).padded t3 j (4 + 3) (16 * P0.fourth.len - 16)
      (flatten (P0.field4 (vOf T j) [] (wide (c 0)).1 (tau2 T) (wide (c5 0)).1)) := by
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, flows_succ, hK, show ownAt T 6 j = heldT T j from rfl]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  rfl
end MoulinHelped.Ablation.Game.Fit
