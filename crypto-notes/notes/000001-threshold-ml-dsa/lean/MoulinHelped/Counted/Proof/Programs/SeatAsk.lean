import MoulinHelped.Counted.Proof.Programs.Port
import MoulinHelped.Counted.Proof.Programs.SeatTask
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {a b m m' m'' n s β β' π : ℕ}
open Moulin.Proof.Box (Ora)
open Common
variable {held : _root_.Cost.Val → Prop}

instance (priority := 750) [h : Le b (2 ^ 28)] : Le (b + β) (big β) := ⟨by have := h.out; unfold big; omega⟩

end MoulinHelped.Counted.Programs
