-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteRep`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Counted.Proof.Programs.ByteRep
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (octets)
export MoulinMajority.Counted.Programs (form long named)
namespace Form
export MoulinMajority.Counted.Programs.Form (Ok)
end Form
end MoulinMajority.Adaptive.OnBytes.Code
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N x : ℕ}

abbrev seatList : Cost.Rep (List (Party G)) := many cnt 256
def fieldParts : Field G → ℕ × List (Party G) × List (Party G) × Form × Form × String × ℕ × Bool
  | .nonces => (0, [], [], [], [], "", 0, false) | .ciphertexts s r => (1, s, r, [], [], "", 0, false)
  | .deal b => (2, [], [], [], [], "", 0, b) | .sum s f => (3, s, [], f, [], "", 0, false)
  | .list f => (4, [], [], f, [], "", 0, false) | .echo y s r f g => (5, s, r, f, g, y, 0, false)
  | .batched y x => (6, [], [], [x], [], y, 0, false) | .toCoordinator s f => (7, s, [], f, [], "", 0, false)
  | .octets s => (8, s, [], [], [], "", 0, false) | .word n => (9, [], [], [], [], "", n, false)
  | .image n => (10, [], [], [], [], "", n, false) | .packed n => (11, [], [], [], [], "", n, false)
  | .clear n => (12, [], [], [], [], "", n, false)
abbrev fieldRep : Cost.Rep (ℕ × List (Party G) × List (Party G) × Form × Form × String × ℕ × Bool) :=
  Cost.both (upto 12) (Cost.both seatList (Cost.both seatList (Cost.both form (Cost.both form (Cost.both named (Cost.both (upto long) (sized 2)))))))
def field : Cost.Rep (Field G) := fun f w => fieldRep (fieldParts f) w ∧
  Form.Ok ((fieldParts f).2.2.2.1 ++ (fieldParts f).2.2.2.2.1) ∧ ∀ n, f = .word n → n ≤ 64
abbrev fields : Cost.Rep (List (Field G)) := many field 4
instance {f : Field G} [h : Ev E v f field c m] : Ev E v (fieldParts f) fieldRep c m := h.as fun _ g => g.1



end MoulinMajority.Adaptive.OnBytes.Code
