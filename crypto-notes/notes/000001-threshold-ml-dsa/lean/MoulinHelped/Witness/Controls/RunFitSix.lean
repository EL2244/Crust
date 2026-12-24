import MoulinHelped.Proof.Findings.RunLast
import MoulinHelped.Witness.Controls.RunFitTau
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

def tau4 (T : Table G3) : Sums :=
  fun m => (wide (skip (8 * m.val, 0) (walkReply T 6 (walkFlows T 6)).sum)).1
def phi (T : Table G3) (c3 c5 c7 : ℕ → Vals) : Fin 4 → Dealt → Kp :=
  ![fun v => (P0.claim5 v [] (wide (c3 0)).1 (tau2 T) (wide (c5 0)).1 (tau4 T) (wide (c7 0)).1).x 0,
    fun v => (P0.claim5 v [] (wide (c3 0)).1 (tau2 T) (wide (c5 0)).1 (tau4 T) (wide (c7 0)).1).y 0,
    fun v => (P0.claim5 v [] (wide (c3 0)).1 (tau2 T) (wide (c5 0)).1 (tau4 T) (wide (c7 0)).1).z, fun _ => 0]

theorem entry_eight (T : Table G3) {c3 c5 c7 : ℕ → Vals}
    (hfit : fit G3.point t3.dealers.toFinset t3.f (walkReply T 3 (walkFlows T 3)).list = some c3)
    (hfit5 : fit G3.point t3.dealers.toFinset t3.f (walkReply T 5 (walkFlows T 5)).list = some c5)
    (hfit7 : fit G3.point t3.dealers.toFinset t3.f (walkReply T 7 (walkFlows T 7)).list = some c7)
    (h22 : ∀ e ∈ Icc 1 P0.k2, (wide (c7 0)).1 ≠ (e : Kp)) (j : Party G3) (hj : j ∈ t3.dealers.toFinset) :
    skip (8, 16) ((sentBody (walkFlows T 8 j) (ownAt T 8 j)).entry j) = Find.fourOf (phi T c3 c5 c7) (vOf T j) := by
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, flows_succ, flows_succ, flows_succ, hK, show ownAt T 8 j = heldT T j from rfl]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind]
  rw [hfit7]
  simp only [PartySteps.bind]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos h22]
  simp only [PartySteps.bind, sentBody, if_pos (show j ∈ t3.parties from by rw [show t3.parties = G3.members 0 from rfl, G3_on_zero]; exact mem_univ _),
    Find.skip_cat, if_pos hj, Bool.false_eq_true, if_false]
  unfold Find.fourOf
  refine congrArg (fun V : Fin 4 → Kp => cut (32, 0) (ofP (flatten (nth V)))) ?_
  funext k
  fin_cases k <;> rfl
end MoulinHelped.Ablation.Game.Fit
