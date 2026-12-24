import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.CorruptLock
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC own' L D rid₀ passedAfter enterAll keepB entryAt)
variable {G : Setup}

structure Start (t : Task G) (key : KeyInfo) (w₀ : World G) (s₀ : State G) : Prop where
  stored : ∀ j ∈ hon t, ∃ v, (j, key, v) ∈ s₀.stored
  room : w₀.runs.length + #(hon t) ≤ G.maxRuns
  batches : 0 < G.maxBatches
  kinds : ∀ a ∈ w₀.runs, a.transcript.task.cap.1 ≠ 1
  named : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  tables : ∀ I ∈ w₀.tables.map (·.1), ∃ a ∈ w₀.runs, a.transcript.sid = some I

end MoulinHelped.Fast.Witness
