import Refine.MoulinMajorityFull.Proof.ClaimCombined
import Refine.MoulinMajorityFull.Proof.CodeMath
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
/-! # A forgery on a message that no session signed

The combined game counts a forgery if no session under the key has signed the message, or if approvals are missing.
Proof.ClaimCombined carries the second case, and LostUnsigned adds the first. In the game a session has signed once
each honest signer has sent its first message on one transcript (MoulinMajority.State.Signed). On code open_signing gives the
handle with that message, so the ledger's list of sessions shows who has signed. The signers of a packed batch are its
first w parties. Sessions under another key on the same parties do not count.

*Narrower than the game's event.* SignedOn does not ask that all signers got one opening, with one run identifier and
one list of attempts, as the game's one transcript does. So it holds more often than the game's test, and Unsigned
holds less often. SignedOn also holds at once for a task with no honest signer. Main.Unsigned proves the claim for the
translated Signer, and the lists of Proof.ClaimCombined hold. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains)
open Shared.Gauss (selfTarget)
variable {G : Setup} {P : Program G} {g : Tables}

/-- For each honest signer that the task d names, a signing session on m has started at its host. It started on a run
whose task names the same signers, and whose stored share on that host has the seed rho and the vector T. -/
def World.SignedOn (k : Kit G) (w : World P g) (d m : Bytes) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : Prop :=
  ∀ j, w.SignsIn d j → j ∉ G.corrupt → ∃ x ∈ w.ledger.sessions, x.1 = k.host j ∧ x.2.2.2 = m ∧
    ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧ (∀ i, w.SignsIn dd i ↔ w.SignsIn d i) ∧
      ∃ a' rec, w.HoldsShare k x.1 a' rec ∧ rec.rho = rho ∧ rec.t = T ∧
        ∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []
/-- The named forgery verifies under a stored share, and SignedOn fails on its message for each run that a host started or
joined on a stored share of the same key. -/
def Unsigned (k : Kit G) (g : Tables) (o : Out G) (w : World P g) : Prop := match o with
  | .forged h a m σ => ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧
      ∀ x ∈ w.ledger.runs, (∃ a' rec, w.HoldsShare k x.1 a' rec ∧ rec.rho = r.rho ∧ rec.t = r.t ∧
        ∃ q ∈ decodeParts x.2.2.2, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) → ¬ w.SignedOn k x.2.2.2 m r.rho r.t
  | _ => False
/-- Lost holds, or Unsigned holds at the named output. -/
def LostUnsigned (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop :=
  Lost k g o w ∨ match o with | .inl o => Unsigned k g o w | _ => False

end Refine.MoulinMajorityFull
