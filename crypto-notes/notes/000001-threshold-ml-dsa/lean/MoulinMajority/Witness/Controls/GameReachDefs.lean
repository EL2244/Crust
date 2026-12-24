import MoulinMajority.Witness.Controls.GameFlow
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

def Reach (n : ℕ) (f : PreCommit G4 (PrepResult G4)) : Prop :=
  if n < 10 then ∃ m k, f = .send m k ∧ m.spread = false ∧ ∀ e, Reach (n + 1) (k (rep n e).1 (rep n e).2)
  else ∃ κ, f = .done κ ∧ ∀ o, κ.out i4 o .keyMask 0 = ((P0.points t4 i4 o true 0).1, 0)
termination_by 10 - n
def Reaches : Prop := Reach 0 (own P0 t4 i4)
end MoulinMajority.Ablation.Game
