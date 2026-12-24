import Stateless.Steps.Proof.Realizes.Ahead
import Stateless.Steps.Proof.Realizes.Bad
import Stateless.Steps.Proof.Realizes.Cells.Hit
import Stateless.Steps.Proof.Realizes.Cells.Passed
import Stateless.Steps.Proof.Realizes.Code
import Stateless.Steps.Proof.Realizes.Counted
import Stateless.Steps.Proof.Realizes.Few
import Stateless.Steps.Proof.Realizes.Hop
import Stateless.Steps.Proof.Realizes.Reads
import Stateless.Steps.Proof.Realizes.Top
import Stateless.Steps.Proof.Realizes.Lock.Round
import Stateless.Steps.Proof.Realizes.Lock.Send
import Stateless.Steps.Proof.Realizes.Lock.Proofs
import Stateless.Steps.Proof.Realizes.Lock.Stream
import Stateless.Steps.Proof.Realizes.Lock.Match
import Stateless.Steps.Proof.Realizes.Lock.Keep
import Stateless.Steps.Proof.Realizes.Lock.Car
import Stateless.Steps.Proof.Realizes.Lock.Open
import Stateless.Steps.Proof.Realizes.Lock.Dealer
import Stateless.Steps.Proof.Realizes.Lock.Shares
import Stateless.Steps.Proof.Realizes.Lock.Unmask
import Stateless.Steps.Proof.Realizes.Lock.Rounder
import Stateless.Steps.Proof.Realizes.Lock.SignSpec
import Stateless.Steps.Proof.Realizes.Lock.Signer
import Stateless.Steps.Proof.Realizes.Lock.Opener
import Stateless.Steps.Proof.Realizes.Lock.Verifier
/-! # `Realizes`, from its steps -/
namespace Stateless.Steps
namespace Ops
theorem lockstep : Lockstep := lockstep_of fun _ X hX =>
  have ops := X.opSpecs
  have hi : X.InvSpec := Fix.invSpec X.matchGrows
  ⟨ops, hi, Fix.openSpec ops, Fix.roundSpec hX (fun _ _ _ _ _ _ _ _ _ _ inbox z v b => early_congr v b inbox z) ops X.streamSpec hi
    Fix.carSpec (Fix.dealerSpec hX ops X.proofSpecs Fix.carSpec) (Fix.openerSpec hX X.proofSpecs Fix.carSpec)
    (Fix.verifierSpec hX ops X.proofSpecs Fix.carSpec) (Fix.unmaskSpec hX Fix.carSpec (Fix.signSpec hX))
    (Fix.rounderSpec ops hi (Fix.signSpec hX)) (Fix.signerSpec hX hi)⟩
theorem onFixed : OnFixed := onFixed_of ahead_eq idealizes reads lockstep counted fewTests badBound hit_bound passed_bound
end Ops
/-- **Steps 1 to 5 show the roundings alone.** -/
theorem realizes : Realizes := Ops.realizes_of Ops.sameCode Ops.onFixed
end Stateless.Steps
