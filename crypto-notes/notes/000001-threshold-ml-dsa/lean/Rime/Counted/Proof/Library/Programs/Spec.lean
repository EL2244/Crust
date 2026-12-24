import Rime.Counted.EmptyCode
open Cost
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Lending
open Classical Finset Common Rime.Counted.Library.Named Cost.Val
open Cost.Data (code)
open Common (Layer Gains Nothing Closed Sends)

def lent {β γ : Type} [Data β] [Data γ] (f : β → γ) := boxed fun b => (pure (f b) : Closed γ)

abbrev Forged := Bytes × Vec 6 (ZMod 16) × Vec 5 Fq
end Rime.Counted.Library.Lending
