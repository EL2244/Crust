import Game.Answers
import Lang.MachineFacts
/-! Strings of bytes. -/
namespace MlDsa
open Skel Lang

def IsBytes (b : Bytes) : Prop := ∀ x ∈ b, x < 256

end MlDsa
