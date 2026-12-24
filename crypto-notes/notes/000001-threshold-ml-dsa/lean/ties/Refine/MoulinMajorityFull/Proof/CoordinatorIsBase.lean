import Refine.MoulinMajorityFull.Proof.StreamKept
import Refine.MoulinMajorityFull.Proof.WireField
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.CallPlan
import MoulinMajority.Proof.Simulation.ShapeDigest
/-! # Quorums, places and fields in the coordinator's code

The relations cover batches and their signing sessions alone, on a machine with words of 64 bits. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup}

/-- The quorum c holds the parties of the task t, which is a valid batch in a valid setup, and words have 64 bits. -/
structure QuorumFits (c : quorum.Quorum) (t : MoulinMajority.Task G) : Prop where
  (is : QuorumIs c t) (ok : G.Ok) (batch : ByteBlame.Road.Batch t) (wide : System.Platform.numBits = 64)
/-- p is the place of party j in the rising list of the task's parties. -/
abbrev At (t : MoulinMajority.Task G) (p : Usize) (j : Party G) : Prop := t.partyList[p.val]? = some j
/-- The list holds at most m vectors, each with fewer than 2^22 values. -/
def Short (m : ℕ) (l : List wire.Vector) : Prop := l.length ≤ m ∧ ∀ v ∈ l, v.count.val < 2 ^ 22
/-- A field of a batch or a signing session for which the code has a field, so neither ciphertexts nor clear. Packed
fields stand in the rounds 2 to 11 of a packed batch and deals in a plain batch, senders are parties of the task, and
an echo goes from all parties to the signers. -/
def Formal (t : MoulinMajority.Task G) : MoulinMajority.Field G → Prop
  | .ciphertexts .. | .clear _ => False
  | .packed m => t.slots ≠ 0 ∧ 2 ≤ m ∧ m ≤ 11
  | .deal _ => t.slots = 0
  | .sum s _ | .toCoordinator s _ | .octets s => s ⊆ t.partyList
  | .echo _ a b .. => a = t.partyList ∧ b = Packed.holders t true
  | _ => True
/-- The code's field c stands for the game's field f, which is Formal, after n rounds, where kept says that values for the
coordinator are kept as a sum. An entry has at most four vectors, or five in an echo, each with fewer than 2^22 values
unless the field is packed. A batched opening is not empty. -/
structure Stands (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool) (c : wire.Field) (f : MoulinMajority.Field G) : Prop where
  (is : FieldIs t n kept c f) (entry : (∀ m, f ≠ .packed m) → Short 5 c.entry.val)
  (other : (∀ m, f ≠ .packed m) → f.senders t ≠ [] → Short 5 c.other_entry.val) (formal : Formal t f)
  (spread : ∀ w x, f = .batched w x → x.2 ≠ 0) (thin : ∀ m, f = .packed m → c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4)
  (few : (∀ w a b x y, f ≠ .echo w a b x y) → c.entry.val.length ≤ 4)
theorem Stands.four {t : MoulinMajority.Task G} {n kept c f} (e : Stands t n kept c f) (q : ∀ m, f ≠ .packed m := by nofun) (u : ∀ w a b x y, f ≠ .echo w a b x y := by nofun) :
    Short 4 c.entry.val := ⟨e.few u, (e.entry q).2⟩
/-- In a packed batch, all fields of a round go to the signers exactly in the round of the echo on which parties commit.
Nothing is asked of a plain batch. -/
def Read (t : MoulinMajority.Task G) (l : List wire.Field) (fs : List (MoulinMajority.Field G)) : Prop :=
  t.slots ≠ 0 → ((∀ c ∈ l, c.to = .Signers) ↔ fs.any (· matches .echo "locked" ..))
namespace Out
/-- The words l are the first x.2 values of v, mod q if x.1 is set and else mod P. -/
def WordsAre (l : List U64) (x : Bool × ℕ) (v : Vals) : Prop := Rust.nats l = (List.range x.2).map fun k => if x.1 then (v k).2.val else (v k).1.val
end Out
end Refine.MoulinMajorityFull.Coordinator
