import Calls.Answers
import Lang.MachineFacts
/-! Byte strings: lists of numbers below 256. -/
namespace Threshold
open Skel Lang

def IsBytes (b : Bytes) : Prop := ∀ x ∈ b, x < 256

end Threshold
