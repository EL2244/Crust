import MoulinMajority.Sealed.Identify.Batch
import MoulinMajority.Sealed.Witness.CorruptStatement
/-! # A batch stands beside a corrupt party

At chosen oracles and draws, the network of `Sealed/Witness` carries a plain batch to its commit point within the budget, while it runs the code of one corrupt machine
itself. The processes of the honest signers stand, attempt 0 is not void, and the values have the form of `Identify/Batch`. In one run the corrupt party is a dealer, a rounding party and
a signer, so the clause on rounding is off. In the other it is a signer beside honest rounding parties, and the clause holds.

Limits. The corrupt party follows the code, on a share that the claim hands to it, and nothing is signed. In the proofs the hashes, tags and seals are constant, pair keys, hedges,
the streams with the corrupt party, this share, the key mask and the product of attempt 0 are 0, and all dithers of a run have one value, so the runs lie inside the events on collisions that the bounds pay for. No run shows false values. The network is not the coordinator of
`Identify/Coordinator`, so no log occurs, and the runs end at the commit point. No packed batch has a witness under the layer, so the packed branch of `shownBy` is not met by a run.
The caps do not meet the premise on room, and the proofs bound no chance from below, beyond 0. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (startsBatch)

/-- The network of Sealed/Witness carries a plain batch of all machines to its commit point. -/
def toCommit {G : Setup} (D : Form G Unit) (dec : Bytes → Inner G) (key : KeyInfo) (N : ℕ) (extra : ℕ → Broadcast G) : Net D Unit := do
  let t : Task G := .batch univ key 4
  let (th, u, h) ← greet D t
  let _ ← relays D dec t extra (N - 1) 1 (th, ← toAll D 0 fun _ => .first u fun _ => h)
/-- The network runs the code of the one corrupt machine c itself. Within the budget the batch stands, attempt 0 is not void, and the values have the form
that the program gives. P is a test on the task and on c. -/
def StandsBeside (n : ℕ) (P : (G : Setup) → Task G → Party G → Prop) : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (N : ℕ) (extra : _)
  (c : Party G) (given : Sessions.Shares G), let t : Task G := .batch univ key 4
  G.Ok ∧ G.n = n ∧ G.corrupt = {c} ∧ t.f = 1 ∧ c ∈ t.signers ∧ P G t c ∧ Law.Calls startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt fun x => (x.2 c).elim (pure ()) fun s => Prod.fst <$>
      (toCommit D dec key N extra).serve (acting D c (given, s.1.2)) ({}, []))).support, Budget y.2.log ∧ let q (i : Party G) := (y.2.state i).2
    Stands y.2.log.pub.1 q t (fun _ => 0) ∧ toldAt q t (fun _ => 0) 0 ≠ none ∧ Follows q t fun _ => 0
/-- Among three parties, the corrupt one is a dealer, a rounding party and a signer. -/
def StandsBesideDealer : Prop := StandsBeside 3 fun _ t c => c ∈ t.dealers ∧ c ∈ t.rounders
/-- Among four parties, the corrupt one is a signer beside honest rounding parties, so the clause on rounding is met. -/
def StandsBesideSigner : Prop := StandsBeside 4 fun _ t _ => Rounds t
end MoulinMajority.Sealed.Identify
