import MoulinMajority.Sealed.OnBytes.ChosenMoves.Claims
import MoulinMajority.LateNames.Stored.Statement
/-! # Key runs on bytes: approvals excuse a message under their own public key alone

The goal of `Sealed/Keys/OwnKey`, for the machines of `ChosenMoves/Process`. The claims are in `RealKem/OwnKey`.

The same public key is not the same committee. A move needs no approval, so approvals of any committee to which the network moved the key excuse a message that no member of the first committee approved. One honest party
that stores is enough, those that approve need hold no share, and an old committee excuses for good. An excuse needs one request with equal set and attempts. It counts also if no machine acts on it, as for a
request with no attempt. A request names no sharing, where the specification names the stored sharing, so after a move back approvals for different sharings at one committee join into one excuse. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (holding)
variable {G : Setup} {W : Wire G}

/-- All honest parties of some signing set approved the message, for a stored sharing of the same key generation with the same public key. -/
def ExcusedHere (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) : Prop := ∃ key' S ts, Stored w key' ∧ key'.keyNo = key.keyNo ∧
  (key'.rho, key'.t) = (key.rho, key.t) ∧ S ⊆ G.members key'.committee ∧ G.threshold key'.committee ≤ #S ∧
  ∀ j ∈ S \ G.corrupt, w.Approved j ⟨holding G Unit (formOf W).level [key'] key', S, msg, .attempts ts⟩
def forgedHere (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Budget g.log ∧ Capped g.log)
end MoulinMajority.Sealed.OnBytes.ChosenMoves
