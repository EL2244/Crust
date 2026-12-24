import Refine.ChainRelay.Taken
import Refine.ChainRelay.Witness
/-! # The premises of Takes are met in the run of Pulls, and the premise on remembered votes cannot be dropped -/
namespace Refine.ChainRelay.Witness.Taken
open Spec

instance (C s p k bits) : Decidable (Awaits C s p k bits) := by unfold Awaits; infer_instance

/-- The state of validator 2 after its ask. -/
def waiting : State := (run (conf toy 2) (asking toy)).1

/-- Validator 2 awaits the list of validator 0 with two parts sent, and the answer of Takes is the one that 0 sends. -/
def Met : Prop := ∃ x ∈ readSubject (list 13) 2, ∃ k ∈ cut (conf toy 0) 0 x (list 13) [],
  Awaits (conf toy 2) (waiting.admit 0) 0 k [false, true, true] ∧
  (Message.fill k.digest (k.fill [false, true, true])).encode = last (run (conf toy 0) (holder toy)).2

/-- Control: an answer that leaves out the part of validator 3, for which 2 remembers other bytes, is not awaited and
gives the engine nothing. -/
def Lacks : Prop := ∃ x ∈ readSubject (list 13) 2, ∃ k ∈ cut (conf toy 0) 0 x (list 13) [],
  ¬Awaits (conf toy 2) (waiting.admit 0) 0 k [false, true, false] ∧
  (receive (conf toy 2) waiting (10 ^ 9) 0 (Message.fill k.digest (k.fill [false, true, false])).encode).actions = []

theorem met : Met := by unfold Met; decide +kernel
theorem lacks : Lacks := by unfold Lacks; decide +kernel

end Refine.ChainRelay.Witness.Taken
