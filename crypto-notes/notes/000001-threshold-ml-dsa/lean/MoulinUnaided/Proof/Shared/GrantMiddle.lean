import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Numbered
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.Committees.Grant
open Classical Shared.Games Common
namespace Engine
open Moulin.Engine (Setup)
open Moulin.Engine (Task Face Move)
variable {G : Setup}

theorem back_seats (t : Moulin.Engine.Task G) : t.back.old = t.old ∧ t.back.to = t.to := by
  obtain ⟨_ | _ | _⟩ := t <;> exact ⟨rfl, rfl⟩
end Engine

end MoulinUnaided.Whole.Committees.Grant
