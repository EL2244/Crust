import MoulinMajority.Witness.Controls.GameFlow
import MoulinMajority.Witness.Controls.RunFitEnds
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def ownAt (T : Table G3) (n : ℕ) (j : Party G3) : PartyState G3 :=
  if n = 0 then ⟨0, 0, 0⟩ else if n = 1 then ownT T j else heldT T j
def sentBody (f : PreCommit G3 (PrepResult G3)) (o : PartyState G3) : Message G3 := match f with | .send s _ => s.body o | _ => {}
def walkReply (T : Table G3) (n : ℕ) (fl : Party G3 → PreCommit G3 (PrepResult G3)) : Broadcast G3 :=
  common3 (decide (n = 0)) fun j => sentBody (fl j) (ownAt T n j)
def walkFlows (T : Table G3) : ℕ → Party G3 → PreCommit G3 (PrepResult G3)
  | 0 => fun j => noFit P0 t3 j
  | n + 1 => fun j => feed (walkFlows T n j) (walkReply T n (walkFlows T n)) (walkReply T n (walkFlows T n)).list

def WalkRuns : Prop := ∀ T, ¬ BadT T → (∀ n < 10, ∀ j, ∃ s k, walkFlows T n j = .send s k) ∧
  ∀ j, ∃ κ, walkFlows T 10 j = .done κ
def WalkGame : Prop := ∀ T, ¬ BadT T → ((∀ n < 10, ∀ j, ∃ s k, walkFlows T n j = .send s k) ∧
  ∀ j, ∃ κ, walkFlows T 10 j = .done κ) →
  ∀ r ∈ (lawWith (stepC noFit true ρ0 (μS.fixT 0 T)) A3 ((World.empty, false) : World G3 × (U3 G3).σ)).support,
    r.2.2 = true

theorem endsLost_of (hr : WalkRuns) (hg : WalkGame) : EndsLost := fun T hT => hg T hT (hr T hT)
end MoulinMajority.Ablation.Game.Fit
