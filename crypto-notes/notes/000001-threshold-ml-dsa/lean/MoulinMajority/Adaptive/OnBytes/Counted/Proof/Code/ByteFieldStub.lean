-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteFieldStub`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteFieldFlights
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteFieldTarget
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteStub
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (form padded)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {v : Val} {c c' c'' : Code} {a m m' m'' β π : ℕ} {κ : Adaptive.Code.Kit G} {t : Task G} {j : Party G}
  {f : Field G} {b : Bool}

section
variable [Adaptive.Code.Lends E G κ β π] [h : Ev E v t task c m]
instance : Ev E v t.rounds (many fields 32) (.comp (Byte.flights_made G).code c) (m + (2 ^ 18 + 8 * π) + 1) := (Byte.flights_made G).ev h
instance {n l k : ℕ} [h' : Ev E v (n, l, k) (_root_.Cost.both (upto 32) (_root_.Cost.both (upto 32) (upto 32))) c' m'] :
    Ev E v (onlineRounds t n l k) (many fields 6) (.comp (Byte.waving_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 14 + 2 * π) + 1) :=
  (Byte.waving_made G).ev₂ h h'
instance [h' : Ev E v b (sized 2) c' m'] :
    Ev E v (dealForm t b) form (.comp (Byte.dealForm_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 18 + 4 * π) + 1) :=
  (Byte.dealForm_made G).ev₂ h h'
instance [h' : Ev E v f field c' m'] :
    Ev E v (f.senders t) seatList (.comp (Byte.senders_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 17 + 3 * π) + 1) :=
  Byte.Ev.listed ((Byte.senders_made G).ev₂ h h') le_rfl
instance [h' : Ev E v f field c' m'] :
    Ev E v (f.piece t) padded (.comp (Byte.piece_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 19 + 4 * π) + 1) :=
  (Byte.piece_made G).ev₂ h h'
instance [h' : Ev E v f field c' m'] :
    Ev E v (f.common t) (many padded 256) (.comp (Byte.common_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 27 + 6 * π) + 1) :=
  (Byte.common_made G).ev₂ h h'
variable [h' : Ev E v j (sized a) c' m'] [h'' : Ev E v f field c'' m'']
instance : Ev E v (f.entry t j) form (.comp (Byte.entry_made G).code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + (2 ^ 18 + 3 * π) + 1) :=
  have := h'.party; (Byte.entry_made G).ev₂ h (inferInstance : Ev E v (j, f) (_root_.Cost.both seat field) _ _)
instance : Ev E v (f.targets t j) seatList (.comp (Byte.targets_made G).code (.pair c (.pair c' c'')))
    (m + (m' + m'' + 1) + 1 + (2 ^ 24 + 8 * π) + 1) :=
  have := h'.party; Byte.Ev.listed ((Byte.targets_made G).ev₂ h (inferInstance : Ev E v (j, f) (_root_.Cost.both seat field) _ _)) le_rfl
instance : Ev E v (f.sources t j) seatList (.comp (Byte.sources_made G).code (.pair c (.pair c' c'')))
    (m + (m' + m'' + 1) + 1 + (2 ^ 33 + 11 * π) + 1) :=
  have := h'.party; Byte.Ev.listed ((Byte.sources_made G).ev₂ h (inferInstance : Ev E v (j, f) (_root_.Cost.both seat field) _ _)) le_rfl
end
theorem eq_deal : f = .deal b ↔ (fieldParts f).1 = 2 ∧ (fieldParts f).2.2.2.2.2.2.2 = b := by cases f <;> simp [fieldParts]
instance [h : Ev E v ((fieldParts f).1 = 2 ∧ (fieldParts f).2.2.2.2.2.2.2 = b) (sized a) c m] : Ev E v (f = .deal b) (sized 2) c m :=
  h.test eq_deal.symm
end MoulinMajority.Adaptive.OnBytes.Code
