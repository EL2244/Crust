import Moulin.Counted.EncPack
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c : Code} {m : ℕ}

theorem w1Encode_made   : Made (2 ^ 12) fun c => ∀ E (x : Vec 6 (ZMod 16)) w,
    (w1vec) x w → Ev E w (w1Encode x) (sized 6146) c (2 ^ 28) := Enc.w1
instance   {x : Vec 6 (ZMod 16)} {r} [h : Ev E v x r c m] [s : Sub r (w1vec)] :
    Ev E v (w1Encode x) (sized 6146) (.comp (w1Encode_made).code c) (m + (2 ^ 28) + 1) := h.useAs' s ((w1Encode_made).spec E x)
theorem pkEncode_made   : Made (2 ^ 12) fun c => ∀ E (x : PK) w,
    (pkey) x w → Ev E w (x.encode) (sized 15618) c (2 ^ 28) := Enc.pk
instance   {x : PK} {r} [h : Ev E v x r c m] [s : Sub r (pkey)] :
    Ev E v (x.encode) (sized 15618) (.comp (pkEncode_made).code c) (m + (2 ^ 28) + 1) := h.useAs' s ((pkEncode_made).spec E x)
end Cost
