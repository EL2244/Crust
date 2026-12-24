-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.Base`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Shared
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Adaptive
/-- The parties and the receivers of a task, in order. -/
def Task.partyList {G : Setup} (t : Task G) : List (Party G) := t.parties.sort (· ≤ ·)
def Task.receiverList {G : Setup} (t : Task G) : List (Party G) := t.receivers.sort (· ≤ ·)
end MoulinHelped.Adaptive
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α β : Type}

/-- The parameter that carries the kit in the static programs. It holds no data here. -/
structure Kit (G : Setup) where
class Lends (E : Library) (G : outParam Setup) (k : outParam (Kit G)) (β π : outParam ℕ) : Prop extends Dice E, Flips E where
  ok : G.Ok ∧ True
  large : 2 ^ 20 ≤ β ∧ β ≤ π ∧ β < 2 ^ 257
  caps : G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts < 2 ^ 256
  mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 2 ^ 18
  seat : ∀ j : Party G, Ev E (code j) (G.committee j, G.point j, ()) (sized 1024) (.box 7) π
  roster : ∀ ρ : ℕ, (code ρ).size ≤ β → Ev E (code ρ) (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·)) (sized (2 ^ 16)) (.box 8) π
  bears : ∀ ρ : ℕ, (code ρ).size ≤ β → Ev E (code ρ) (G.f ρ % 256) (sized 9) (.box 6) π
  small : ∀ j : Party G, G.committee j < 2 ^ 256

def seatSet : _root_.Cost.Rep (Finset (Party G)) := fun s w => w = code s ∧ #s ≤ 256
/-- The table of the parties of F. -/
def flags : _root_.Cost.Rep (Finset (Party G)) := fun F w => ∀ j, sized 2 (j ∈ F) (w.get (code j).path)
def Slim (x : KeyInfo) : Prop := x.runNo < 2 ^ 300 ∧ x.keyNo < 2 ^ 300
def record : _root_.Cost.Rep KeyInfo := fun x w => sized (2 ^ 16) x w ∧ Slim x
instance (priority := 430) {E v c m} {x : KeyInfo} [h : Ev E v x record c m] : Ev E v x (sized (2 ^ 16)) c m := h.as fun _ g => g.1
def keyed : Task G → Prop | .keygen _ => True | .batch _ key _ | .reshare _ key _ => record key (code key)
def task : _root_.Cost.Rep (Task G) := fun t w => sized (2 ^ 17) t w ∧ t.Ok ∧ keyed t
def seats (t : Task G) : List (Party G) := t.partyList ++ t.receiverList
def atSeats (t : Task G) (r : _root_.Cost.Rep β) : _root_.Cost.Rep (Party G → β) := fun f w => ∀ j ∈ seats t, r (f j) (w.get (code j).path)
end MoulinHelped.Adaptive.Code
