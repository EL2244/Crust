import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Spec.Final.QClaimsAim
/-! The weight of the calls that can hit a hidden input. -/
namespace Sylvanite.Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- One on H2 and CHECK, typed or as strings. -/
def wAim : TQ C N → ℕ
  | .inl b => if Aimed b then 1 else 0
  | .inr (.inl (.inl (.h2 ..))) | .inr (.inl (.inl (.hc ..))) => 1
  | _ => 0

end Sylvanite.Final
