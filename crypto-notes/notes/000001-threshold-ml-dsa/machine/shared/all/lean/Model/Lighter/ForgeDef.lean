import Model.Lighter.Fun
import Model.Sign.MLDSA
/-! The hash for forgery under the verifier of ML-DSA on decoded signatures. -/
namespace Lighter
open Skel Sig E2E Classical
open Sig.Assemble (coef toq ofInts)
def hashC (x : Bytes) : Prog Call Ans Y := .ask (.hash x) fun a => match a with | .y y => .ret y | _ => .fail
end Lighter
