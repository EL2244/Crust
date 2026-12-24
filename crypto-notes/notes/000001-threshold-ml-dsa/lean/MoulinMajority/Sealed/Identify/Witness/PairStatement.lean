import MoulinMajority.Sealed.Identify.Witness.BesideStatement
/-! # A run that ends in a pair

Four parties hold a key, and one of them is corrupt. Beside the honest coordinator, the corrupt party and two honest parties run a plain
batch. After its message of round 3, one honest party is handed its tags and complains of the corrupt party, and the finding of the batch
is this pair alone. These cheaters make no move, so the tags come from the coordinator, which hands them for a message that stays shut.
The run lies within the premises of the claims.

The run exists at each table of the layer's oracle at which, on each hash, the first 48 bytes of this party's stream are not the same for
all sums of tags. H, ExpandA, the hash of the tie weights and the draws are chosen. The words of the corrupt party are chosen for the table
and these draws, and no program that computes them is written. In the proof its deal is empty and its hashes are 0. The claim bounds no chance
from below, beyond 0. The limits of BesideStatement hold too. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)

/-- The table agrees with g on H, ExpandA and the tie weights, and on each hash some two sums give party i streams that differ on the
first 48 bytes. -/
def Parts {G : Setup} (g : (z : Ora) → z.Ans) (i : Party G) (o : (z : Oracle G) → Oracle.Ans G z) : Prop := (∀ z, o (.inl z) = g z) ∧
  ∀ v, ∃ u u', ∃ k < 48, nth (o (.inr (.cover .view u v i))) k ≠ nth (o (.inr (.cover .view u' v i))) k
/-- In its third step of the session the honest party i complains of the corrupt party j on handed tags. The one finding is this pair, and
no honest party counts as late. -/
def Paired : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Ora) → z.Ans) (i j : Party G),
  G.n = 4 ∧ G.corrupt = {j} ∧ i ≠ j ∧ Premises D dec a ∧ (∃ o, Parts g i o) ∧
  ∀ o, Parts g i o → ∃ W, ∃ y ∈ (fixed o ((model D).play G.corrupt ((beside D a W).joined dec 1))).support,
    y.1.1.1 ∈ y.2.log.pub.1 ∧ Budget y.2.log ∧ y.1.1.2.2.2 ⊆ {j} ∧
    ∃ S, S.length = 3 ∧ i ∈ S ∧ j ∈ S ∧ y.1.1.2.2.1 = [(S, { disputes := [{i, j}] })] ∧ ∃ marks rid,
      .step i 0 (.inr (.give 0 (.handed marks))) (.complaint j, some (.batch S.toFinset y.1.1.1 4, rid, 2)) [] ∈ y.2.log.events
end MoulinMajority.Sealed.Identify
