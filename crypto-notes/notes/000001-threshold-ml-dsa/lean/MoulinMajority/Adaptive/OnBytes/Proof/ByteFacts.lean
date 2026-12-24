import MoulinMajority.Adaptive.OnBytes.Statement
import MoulinMajority.Proof.ByteFacts
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes
open Classical Common Shared.Games Moulin.Proof
abbrev wideOf := MoulinMajority.wideOf
abbrev HiddenStore.flat := MoulinMajority.HiddenStore.flat
def InputsApart : Prop := ∀ (x x' : StreamId) (y y' : String × List Bytes), x.input = some y → x'.input = some y' →
  label y.1 = label y'.1 → encode y.2 = encode y'.2 → x = x'
end MoulinMajority.Adaptive.OnBytes
