import Aggregate.Inner.Proof.BoolHalf.Pins
import Aggregate.Unregistered.Proof.Inner.BoolAff
import Aggregate.Unregistered.Proof.Inner.BoolCarried
import Aggregate.Unregistered.Proof.Inner.BoolInner
import Aggregate.Unregistered.Proof.Inner.BoolMain
import Aggregate.Unregistered.Proof.Inner.BoolSplit
import Aggregate.Unregistered.Proof.Inner.BoolStep

namespace Aggregate.Iop.Inner.Any

open Aggregate.Iop.Inner.Any.BoolK Aggregate.Iop.Fields Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ

theorem bool_sound : BoolStmt := bool_sound_of bool_inner bool_step bool_split bool_aff bool_carried

theorem bool_live : BoolLiveStmt := bool_live_of bool_inner bool_step bool_split bool_aff bool_carried

theorem pinned_consts (s : ℕ) (c : CCirc) (msg : ℕ → ℕ → W) :
    Consts (⟨Circuit.xK, Fields.word 0x033ce8beddc8a656, cb 8, cb 16, cb 32, Y, s, c, msg⟩ : Bool8 K E4) β :=
  have h := BoolProof.pinned_ok s msg
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Aggregate.Iop.Inner.Any
