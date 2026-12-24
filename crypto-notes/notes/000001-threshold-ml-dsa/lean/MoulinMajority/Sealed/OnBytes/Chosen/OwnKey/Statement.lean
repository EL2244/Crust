import MoulinMajority.Sealed.OnBytes.Chosen.Claims
import MoulinMajority.LateNames.Stored.Statement
/-! # Key generation on bytes: approvals excuse a message under their own public key alone

The goal of `Sealed/Keys/OwnKey`, for the machines of `Chosen/Process`. The claims are in `RealKem/OwnKey` and `RealKem/Under` for the process, and in `Chosen/Statement` on bytes. The notes of that file on
resharing and its figures do not apply. With one committee the search over stored sharings adds nothing: the goal reads the approvals on the named key. An excuse needs one request, with the same
signing set and the same attempts at each honest party, where the approvals of the specification name no attempts. An approval excuses also if no machine acts on it, as for a string that
starts with 255 or an empty list of attempts. So no claim shows what the refusal of such requests protects. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (holding)
variable {G : Setup} {W : Wire G}

/-- All honest parties of some signing set approved the message with this set and one list of attempts, for a stored sharing of the same key generation with the same public key. -/
def ExcusedHere (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) : Prop := ∃ key' S ts, Stored w key' ∧ key'.keyNo = key.keyNo ∧
  (key'.rho, key'.t) = (key.rho, key.t) ∧ S ⊆ G.members key'.committee ∧ G.threshold key'.committee ≤ #S ∧
  ∀ j ∈ S \ G.corrupt, w.Approved j ⟨holding G Unit (formOf W).level [key'] key', S, msg, .attempts ts⟩
/-- The budget and the caps range over all keys, so one session with no good party, or one identifier past the cap, makes the goal false for each key. -/
def forgedHere (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Budget g.log ∧ Capped g.log)
end MoulinMajority.Sealed.OnBytes.Chosen
