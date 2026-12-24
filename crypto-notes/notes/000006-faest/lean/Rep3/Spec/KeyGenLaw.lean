import Rep3.Spec.RealGame
import Faest.Spec.Instances
/-! # The output of key generation in the box. The proof is in `Rep3/EndToEnd/KeyGenLaw.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

/-- On uniform coins, no party gets a key with probability `4^-(retries + 1)`. Otherwise the parties hold a `pk` from `keyGen` and
their shares from `deal`. -/
def KeyGenLaw : Prop := ∀ (s : ParamSet) (T : Tables s.params) (sk : Bool) (retries : Nat), s.params.lam = 128 →
  let C := faest s T sk
  let P := keyGenProgram C retries
  let ε : Rat := 1 / 4 ^ (retries + 1)
  ∀ input (f : (Party → Option (Holding C)) → Rat),
    ((bits P.coins).expect fun coins => f fun i => readKey C ((P.run input coins).to i)) =
      ε * f (fun _ => none) + (1 - ε) * C.keyGen.expect fun kp =>
        ((trio C).deal ⟨kp.1⟩).expect fun share => f fun i => some (kp.2, share i)

end Faest.Rep3.E2E
