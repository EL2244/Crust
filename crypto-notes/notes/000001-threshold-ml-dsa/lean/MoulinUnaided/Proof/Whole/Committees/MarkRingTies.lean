import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Shared.RingTies
noncomputable section

namespace MoulinUnaided.Whole.Committees.Ring
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Act Task)
open MoulinUnaided.Whole.CrsLayer (upper marks)
open MoulinUnaided.Whole.ProtocolView (post of_step engine_gate)
open MoulinUnaided.Whole.ProtocolView.Rings (host_keeps gate_cases can_move view_runs)
open MoulinUnaided.Whole.DigestLayer (View run run_map run_call run_bind)
open MoulinUnaided.Whole.DigestLayer.Ring (Ties)
open MoulinUnaided.Whole.Parts.Ring (Kept tied_answer tied_gate)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} (last : α → State G → X Bool)

section
variable (D : Finset (Fin 256))
abbrev tied (ts : List (Moulin.Engine.Task (eng G))) (z : ProtocolView.St D (ProtocolLayer.bound true last)) : Prop :=
  Parts.Ring.Kept ts (post _ _ z).2.2.2.w.1
end

end MoulinUnaided.Whole.Committees.Ring
