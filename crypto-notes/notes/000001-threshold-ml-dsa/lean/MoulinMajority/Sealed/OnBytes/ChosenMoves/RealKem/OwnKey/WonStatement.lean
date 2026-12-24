import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.Statement
/-! # The goal under the key's own approvals can be won, and what it excuses is trivial -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (holding)

/-- The chance of the goal is above 0, with no credit for a ciphertext with two secrets. In the proof three honest machines make a key and move none, H is constant on the path, the key is 0, and the set-up meets the premises on
counts for one step at most. -/
def WonHere : Prop := ∃ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (A : Threshold.Adversary (real K W) Claim), G.Ok ∧ Sized K ∧ K.fail = 0 ∧
  0 < (Model.static fun c => c.T - 1 : Model (real K W)).adv (.random (Oracle.law G)) G.corrupt (fun a g => forgedHere a (plain g)) A
/-- What the goal excuses is trivial at level 4 of the shared game, counted at approval, for some stored sharing with this public key, which may lie at another committee. The tie is to `Trivial` alone,
since steps of this scheme note no births. -/
def ExcusedIsTrivial : Prop := ∀ (G : Setup) (W : Wire G) (w : Log (layered W)) key msg, (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) → ExcusedHere w key msg →
  ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4
/-- A request names no sharing: two sharings of one key at one committee have one holding. -/
def NoSharing : Prop := ∀ (G : Setup) (W : Wire G) (k : KeyInfo) (r : ℕ),
  holding G Unit (formOf W).level [k] k = holding G Unit (formOf W).level [{ k with runNo := r }] { k with runNo := r }
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
