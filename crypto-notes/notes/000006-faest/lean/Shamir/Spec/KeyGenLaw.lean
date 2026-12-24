import Shamir.Spec.RealGame
import Faest.Spec.Instances
/-! # The output of key generation in the box, for t of n members. The proof is in Shamir/EndToEnd/KeyGenLaw.lean. -/
namespace Faest.Shamir.E2E
open Prog hiding pure bind
open Rep3.E2E (Holding)

/-- On uniform coins, no member gets a key with probability 4^-(retries + 1). Otherwise the members hold a pk from keyGen and their
shares from deal. Each member reads only the bits that keyGenRoles gives it. -/
def KeyGenLaw : Prop := ∀ (s : ParamSet) (T : Tables s.params) (sk : Bool) (n t f : Nat) (records : Bool) (retries : Nat),
  s.params.lam = 128 →
  let G : Group := ⟨faest s T sk, n, t, f, records⟩
  let P := keyGenProgram G retries
  let ε : Rat := 1 / 4 ^ (retries + 1)
  ∀ (z : G.Party) input (g : (G.Party → Option (Holding G.C)) → Rat),
    ((bits P.coins).expect fun coins => g fun i => readKey i ((keyGenRoles z).only (· = i) (P.run input coins))) =
      ε * g (fun _ => none) + (1 - ε) * G.C.keyGen.expect fun kp =>
        (G.deal ⟨kp.1⟩).expect fun share => g fun i => some (kp.2, share i)

end Faest.Shamir.E2E
