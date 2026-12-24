import Faest.Spec.Instances
/-! # Key generation by rejection (spec Fig. 8.1). The proof is in `Faest/Proof/KeyLoop.lean`. -/
namespace Faest
open Prog hiding pure bind

/-- The specification's loop, cut off after `n` draws of `k`. -/
def Ctx.keyLoop (C : Ctx) : (n : Nat) → Prog Sig.empty (Option (C.Key × PK C.P))
  | 0 => .pure none
  | n + 1 => (bits C.P.lam).bind fun k =>
    if k.getLsbD 0 && k.getLsbD 1 then keyLoop C n
    else (bits C.P.nx).bind fun x => .pure (some (k, ⟨x, C.owf x k⟩))

/-- After `n` draws the loop has no key with probability `4^-n`, and otherwise its output is that of `keyGen`. -/
def KeyLoop : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n : Nat),
    let C := faest s T skWithX
    ∀ f : Option (C.Key × PK C.P) → Rat,
      (C.keyLoop n).expect f = 1 / 4 ^ n * f none + (1 - 1 / 4 ^ n) * C.keyGen.expect fun kp => f (some kp)

end Faest
