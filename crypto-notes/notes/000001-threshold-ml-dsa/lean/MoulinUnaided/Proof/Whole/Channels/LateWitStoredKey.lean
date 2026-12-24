import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.Signs
import MoulinUnaided.Proof.Box.WitBase
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitBoard
open Common
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset Function MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Calm
open MoulinUnaided.Box.Wit (mv Next Same)
variable {G : Setup} {ρ₀ : ℕ}
  {OK : (y : Box.Ora) → y.Ans}
  {s : Engine.Crs (E G)}
  {κ : Pair}

variable (OK ρ₀) in
structure Wrote (s s' : State G) (key : StoredShare) (κ : Pair) : Prop where
  same : Same s s'
  whole : Reported OK s' key κ
  place : key.run = 0 ∧ key.home = ρ₀
  recs : ∀ x ∈ s'.stored, x ∈ s.stored ∨ x.2 = key
  reports : ∀ x ∈ s'.reports, x ∈ s.reports ∨ x.2 = key
end Moulin.Proof.Late.Wit
