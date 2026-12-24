import Rust.MoulinMajorityFull.Types.Quorum
import Rust.Std.SpecFuns
/-! # The parties of a run in the code and in the game

The code's Quorum (quorum.rs) holds the parties of a run as bytes and counts, and QuorumIs says that it holds those of
a task of the game. A party stands as its evaluation point. In a valid setup points lie in 1 to 128 and rise with the
parties of a committee, so the game's list of S rises as the code's does. A place counts the parties from 0, first
through S and then through the new parties. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

/-- The code's kind for a task of the game. A batch with slots is packed. -/
def kindOf : MoulinMajority.Task G → moulin_majority_full.task.Kind
  | .keygen _ => .KeyGeneration | .batch _ _ K => if K.slots = 0 then .Batch else .Packed | .reshare .. => .Resharing
/-- The bound f on corrupt parties of the new committee in a resharing, and else 0. -/
def newF : MoulinMajority.Task G → ℕ | .reshare _ _ ρ => G.f ρ | _ => 0
/-- The party at the place p, counted from 0: first the parties of the task in rising order, then the new parties. -/
def partyOfPlace (t : MoulinMajority.Task G) (p : ℕ) : Option (Party G) := (t.partyList ++ t.receiverList)[p]?

/-- The quorum c holds the parties of the task t: its kind, the points of S in order, the number of new parties, both
bounds f, zeros in the spare bytes, the number of slots (1 outside a packed batch) and the number of signers. -/
structure QuorumIs (c : moulin_majority_full.quorum.Quorum) (t : MoulinMajority.Task G) : Prop where
  (kind : c.kind = kindOf t)
  (old : c.old.val.map (·.val) = t.partyList.map G.point)
  (new : c.new.val = t.receivers.card)
  (f : c.f.val = t.f)
  (newF : c.new_f.val = newF t)
  (spare : c.spare.val = List.replicate 7 0#u8)
  (k : c.k.val = if t.slots = 0 then 1 else t.slots)
  (w : c.w.val = #t.signers)
  /-- The signers number at least 2 f + 1 or are all of S, as in a valid task. So the code, which takes the dealers among
  the signers, counts as many as the game. -/
  (base : min #t.signers (2 * t.f + 1) = min #t.parties (2 * t.f + 1))
end Refine.MoulinMajorityFull
