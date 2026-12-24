import MoulinMajority.Sealed.Identify.Complete
import MoulinMajority.Sealed.Identify.Tight
/-! # Witnesses for identification under the sealed layer

Some code is read in each batch, plain or packed. The premises of the claims in Identify/Statement, Identify/Complete and Identify/Tight hold
together, with a kept and reported key beside as many corrupt parties as its committee bears and with room for 64 batches. A false view tag
leaves a pair with its sender, in one step of a party and one step of the coordinator.

Runs stand in the folder Witness: a batch and a phase among honest parties (RunStatement), a pair from handed tags (PairStatement), a blame by
replay and an empty finding (ReplayStatement), and a control in which the processes of the coordinator get other inputs (IntrudeStatement).

Limits. The witness on the premises chooses the oracles of the set-up, which keeps one key that is fixed in advance, so it bounds no chance from
below. Its committee has four parties. It does not bound the calls of the set-up, so it shows no bound below 1. No control drops the budget. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (Room)

/-- Among at most 128 machines some code is read. -/
def Readable : Prop := ∀ G : Setup, G.Ok → G.n ≤ 128 → ∃ (W : Wire G) (dec : Reader G), ∀ (V : Type) (D : Form G V), D.wire = W → Reads D dec
/-- The premises hold for 64 batches and all cheaters with at most 2^64 calls and 16 other moves for each answer, at 2^82 calls and 2^22 steps
in all, and the set-up can end with a key under which each honest party admits a batch. -/
def Met : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (n₀ M₀ S₀ : ℕ) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 4 ∧ Room D.driver n₀ M₀ S₀ (2 ^ 22) ∧ Reads D dec ∧ Reported D ∧
  (∀ B : Cheaters D, (∀ x s, Law.Calls Threshold.Move.isOracle (B.act x s) (2 ^ 64)) → (∀ x s, Law.Calls (!·.isOracle) (B.act x s) 16) →
    let v := Gains.counted (2 ^ 82)
    ((∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec 64 z) (2 ^ 82)) ∧ v.Bounds Threshold.Move.isOracle (B.joined dec 64) ∧
      Sends Threshold.Move.isOracle (B.joined dec 64) (2 ^ 22)) ∧
    ((∀ z, Law.Calls marked (B.opened dec 64 z) (2 ^ 82)) ∧ v.Bounds marked (B.opened dec 64) ∧ Sends marked (B.opened dec 64) (2 ^ 22)) ∧
    Bounded dec B 64 (2 ^ 22) v) ∧
  ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1, 0 < G.f key.committee ∧ #(G.members key.committee ∩ G.corrupt) = G.f key.committee ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, Admits j (y.2.1 j).1.1 (.batch (G.members key.committee) key 4)
/-- If the tag of j alone is false, party i complains of j and drops the batch, and the finding is the pair of i and j alone. -/
def Pairs : Prop := ∀ (G : Setup) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) (i j : Party G) keys hedge (marks : Party G → Mark) (S : Finset (Party G)),
  j ∈ (taggers a.t a.depth).erase i → j ∈ S → (∀ k, marks k = o (.inr (.keyed (keys k) (.mark .view k i a.th))) ↔ k ≠ j) →
  fixed o ((a.handed i marks).via (Want.real i keys hedge)) = .pure (some (.complaint j, { a with live := false })) ∧
    sorted {i} S (fun _ => .complaint j) (fun _ _ => False) = { disputes := [{i, j}] }
end MoulinMajority.Sealed.Identify
