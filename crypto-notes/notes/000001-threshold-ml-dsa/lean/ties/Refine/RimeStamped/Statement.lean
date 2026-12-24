import Refine.RimeStamped.Statement.Bound
import Refine.Rime87.Statement.Bodies
/-! # The crate rime computes the model of Rime's stamped form

The claims cover suite 10, which signs in one round after the message under a context that a stamp of 66 bytes heads, at its
nine rows and with no option. Statement/World evaluates the model at fixed functions, Statement/Bytes and Statement/Blame add
encodings and reasons, Statement/Coordinator adds the honest coordinator, and Statement/Calls holds the claims on calls.
The model has a signer and an inner game alone, so Statement/Outer writes the forgery game, Statement/OuterBound carries the
inner bound to it, Statement/Game plays it with the translated calls, and Statement/Bound holds the bound for the code and
its limits. What hash.rs and the calls of ML-DSA-87 compute is the claim of Refine/Rime87/Statement/Bodies. -/
namespace Rime.Mldsa87.StampedTie
def Claim : Prop := Refines ∧ Assembles ∧ Carries ∧ Unique ∧ Judged ∧ Lifts ∧ Bounded ∧ Small ∧ Model.Claims ∧ MaskedForm.Tie.Bodies
end Rime.Mldsa87.StampedTie
