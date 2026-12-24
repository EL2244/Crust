import NilasRoot.Statement.Nilas
/-! # Approvers that hold lists of several thresholds

In `nilasUnder` an approver passes lists of the game's threshold only. Here it tests each list at the list's own threshold,
as the crate's approver does, so the root also signs for lists of other thresholds. A forgery counts at the game's
threshold. The claim is for the plain format.

**The claim alone protects no verifier.** In this game an honest identity key vouches on request for any key on a list of
another threshold, since such a vouch is one of its other signatures. The approver then passes that certificate, and the
certified fields hold no threshold. So a signature under the adversary's own key is accepted, with no corruption, and is
not counted (`NilasRoot.Witness.Thresholds`). On such lists `Learns` says nothing.

A deployment with several thresholds needs the sum of the second term over them, which no claim states. With `k` thresholds in
use, up to 127, that sum pays the terms of identity keys and MSIS `k` times, and the lattice terms too unless Offers are
numbered once for all: up to 7 bits. Its layer must play the honest runs of the other thresholds, whose rows have other
types of pads, and it is not written. A verifier that does not compare the list's hash relies on the smallest threshold that
approvers hold. -/
noncomputable section
namespace NilasRoot
open Classical Function Common
open Nilas (Params)
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- Nilas's game with two changes: a certificate is tested at the threshold of its own list, and signatures are unapproved
only under a list of the game's threshold. -/
abbrev mixedLeaf (n : ℕ) : Leaf (sharedH.sum (labelled I.PK P.b)) := { nilasLeaf P I n with
  check := fun c => (testVouches { P with T := c.L.t } I c).via place
  unapproved := fun c f s g => c.L.t = P.T ∧ (nilasLeaf P I n).unapproved c f s g }
/-- The bound and the counts of `UnderRoot` hold with such approvers, for forgeries on lists of the game's threshold. An approver
now tests up to 128 vouches. -/
def MixedUnderRoot : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) n Z₀ root holds,
  (∀ pk m s, NoDraw (I.verify pk m s)) →
  let Y := Join.plain sharedH Z₀ (labelled I.PK P.b) root (mixedLeaf P I n) holds certContext Fields.bytes
  Y.Ok ∧ (∀ all own w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
    Y.Costs all w₀ ((n + 1) * qI + P.T + 5) (1 + 128 * qI) own) ∧
  ∀ A : Y.game.Adversary (Output Y × Vouched I), let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n B ∧
    ∀ N U w w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
        Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
      Nilas.Moves P I B N U w ∧
      (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted P I B (q + (w₀ + (1 + 128 * qI)) * (N + 1)) N U w) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A →
        (v.under (max · 1) ((w₀ + (1 + 128 * qI)) * (N + 2))).Bounds Nilas.Move.isOracle B
end NilasRoot
