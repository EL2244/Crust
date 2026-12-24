import MoulinMajority.Sealed.OnBytes.Chosen.Game
import MoulinMajority.Sealed.OnBytes.Chosen.OwnKey.Statement
/-! # The goal under the key's own approvals can be won, and what it excuses is trivial -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (holding)

/-- The chance of the goal on bytes is above 0, with no credit for a ciphertext with two secrets. All machines are honest, H is constant on the path, and the key is 0. -/
def WonHere : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  0 < (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (forgedHere a (RealKem.plain (asRead g))).via (T.oracle fun _ => [])) A
/-- What the goal excuses is trivial at level 4 of the shared game, counted at approval, for some stored sharing with this public key. The tie is to `Trivial` alone, since steps of this scheme note no births. -/
def ExcusedIsTrivial : Prop := ∀ (G : Setup) (W : Wire G) (w : Log (layered W)) key msg, (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) → ExcusedHere w key msg →
  ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4
end MoulinMajority.Sealed.OnBytes.Chosen.Making
