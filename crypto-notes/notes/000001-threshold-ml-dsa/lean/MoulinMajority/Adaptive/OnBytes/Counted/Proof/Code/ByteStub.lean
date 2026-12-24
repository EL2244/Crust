-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteStub`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteEncode
import MoulinMajority.Counted.Proof.Programs.ByteStub
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (named)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v : Val} {c c' c'' : Code} {a b k m m' m'' n B N β π : ℕ} {κ : Kit G}

instance [L : Lends E G κ β π] : Fact (β < 2 ^ 300) := ⟨L.large.2.2.trans (Nat.pow_lt_pow_right (by decide) (by decide))⟩


theorem input_made : Made 2000 fun g => ∀ E (x : StreamId) w, w = code x →
    Ev E w x.input (maybe (_root_.Cost.both named (many (sized 98) 4))) g (2 ^ 13) := Byte.input_made
instance {x : StreamId} [h : Ev E v x (sized a) c m] : Ev E v x.input (maybe (_root_.Cost.both named (many (sized 98) 4)))
    (.comp input_made.code c) (m + 2 ^ 13 + 1) := h.comp fun w g => input_made.spec E x w g.1
end MoulinMajority.Adaptive.OnBytes.Code
