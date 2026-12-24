import MoulinHelped.Adaptive.OnBytes.Statement
import MoulinHelped.Proof.ByteFacts
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Common Shared.Games Moulin.Proof
abbrev wideOf := MoulinHelped.wideOf
abbrev HiddenStore.flat := MoulinHelped.HiddenStore.flat
@[simp] theorem HiddenStore.shifted_nil {G : Setup} (s : HiddenStore G) : s.shifted [] = [] := rfl
def InputsApart : Prop := ∀ (x x' : StreamId) (y y' : String × List Bytes), x.input = some y → x'.input = some y' →
  label y.1 = label y'.1 → encode y.2 = encode y'.2 → x = x'
end MoulinHelped.Adaptive.OnBytes
