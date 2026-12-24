import MoulinHelped.Counted.Proof.Coordinator.Rep
import MoulinHelped.Counted.Proof.Programs.WireRep
import MoulinHelped.Proof.CallFormParts
open Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.ByteBlame (Parts)
variable {G : Setup}

def Batch (l : Link G) : Prop := ∃ S key K, l.task = .batch S key K
def hl (β : ℕ) : _root_.Cost.Rep (Link G) := fun l w => Wire.wl β l w ∧ Batch l ∧ 2 ^ 29 ≤ β
abbrev words (β : ℕ) (t : Task G) : _root_.Cost.Rep (Party G → Option Bytes) := atSeats t (maybe (sized (β + 2 ^ 38)))
def crew (t : Task G) : _root_.Cost.Rep (List (Party G)) := fun S w => seatsOn t.committee 128 S w ∧ S.Nodup
abbrev piece : _root_.Cost.Rep Bytes := sized (2 ^ 28)
def parted : _root_.Cost.Rep (ByteBlame.Parts G) := fun p w => many (_root_.Cost.both field (many piece 129)) 4 p w ∧
  ∀ x ∈ p, (x.1 matches .nonces ∨ x.1 matches .octets _) → ∀ y ∈ x.2, y.length ≤ 192
def msgs (t : Task G) : _root_.Cost.Rep (Party G → ByteBlame.Parts G) := fun m w => atSeats t parted m w ∧ ∀ j ∉ seats t, ∀ x ∈ m j, x.2 = []
def Shaped (l : Link G) (m : Party G → ByteBlame.Parts G) : Prop := ∀ j, m j = [] ∨ Road.Formed l j (m j)
def view : _root_.Cost.Rep (ByteBlame.View G) := fun v w => sized (2 ^ 28) v.common w.fst ∧ table (withDefault [] (sized (2 ^ 28))) v.own w.snd
def hlOn (β : ℕ) (t : Task G) : _root_.Cost.Rep (Link G) := fun l w => hl β l w ∧ l.task = t
abbrev past (β : ℕ) (t : Task G) : _root_.Cost.Rep (ByteBlame.RoundLog G) := many (_root_.Cost.both (hlOn β t) (_root_.Cost.both (msgs t) (_root_.Cost.both view (common β)))) 32
def onLink {X : Type} (r : ℕ → Task G → _root_.Cost.Rep X) (β : ℕ) : _root_.Cost.Rep (Link G × X) := fun x w => hl β x.1 w.fst ∧ r β x.1.task x.2 w.snd
abbrev shown : _root_.Cost.Rep (List (Party G × List (ℕ × Pair))) := many (_root_.Cost.both cnt (many (_root_.Cost.both cnt (pairs 70)) 129)) 128

abbrev heardFee : Programs.Poly := ⟨21 * 2 ^ 47, 2 ^ 10, 0, 21 * 2 ^ 16, 0, 0, 0, 0⟩
abbrev takenFee : Programs.Poly := ⟨97 * 2 ^ 40, 2 ^ 9, 0, 2 ^ 19, 0, 0, 0, 0⟩
abbrev formedFee : Programs.Poly := ⟨5 * 2 ^ 47, 0, 0, 9 * 2 ^ 21, 0, 0, 0, 0⟩
abbrev answerFee : Programs.Poly := ⟨29 * 2 ^ 45, 0, 0, 9 * 2 ^ 21, 0, 0, 0, 0⟩
abbrev squaresFee : Programs.Poly := ⟨70 * 2 ^ 40, 0, 0, 2 ^ 14, 0, 0, 0, 0⟩
abbrev auditsFee : Programs.Poly := ⟨176 * 2 ^ 40, 0, 0, 2 ^ 13, 0, 0, 0, 0⟩
abbrev testedFee : Programs.Poly := ⟨150 * 2 ^ 41, 0, 0, 2 ^ 15, 0, 0, 0, 0⟩
abbrev summedFee : Programs.Poly := ⟨2 ^ 42, 0, 0, 2 ^ 10, 0, 0, 0, 0⟩
abbrev wordFee : Programs.Poly := ⟨134 * 2 ^ 40, 0, 0, 2 ^ 15, 0, 0, 1, 0⟩
abbrev takingFee : Programs.Poly := ⟨160 * 2 ^ 38, 2 ^ 5, 0, 2 ^ 14, 0, 1, 2, 0⟩
end MoulinHelped.Counted.Cheaters
