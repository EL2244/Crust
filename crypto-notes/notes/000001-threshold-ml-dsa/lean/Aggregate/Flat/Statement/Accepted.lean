import Aggregate.Flat.Statement.DigestComplete
import Aggregate.Flat.Statement.Prover

/-! # Valid signatures give an accepted proof, at 142 bits a round -/

noncomputable section
namespace Aggregate.Flat
open Common Aggregate.Hashed

/-- **Completeness on the hash, with no digest.** For signatures that the standard's verifier accepts, with SampleInBall
reading 264 bytes at most, some prover makes at most 2^32 calls, and the check accepts its proof with chance at least
`1 - 2^-35`. Lean counts the prover's calls and not its time. The prover is shown to exist and is not tied to the
code's, and `Completes` states the limits. -/
def Accepted : Prop := ∀ (x : Claim) (sig : ℕ → Bytes), x.Sized → x.Signs sig → Completes system x (2 ^ 32) (1 / 2 ^ 35)
/-- **The same with a digest,** if the signers' addresses differ. -/
def DigestAccepted : Prop := Honestly fun T x => Set.InjOn (fun i => addr (x.key i)) x.signers →
  Completes digestSystem (T, x) (2 ^ 32) (1 / 2 ^ 35)

end Aggregate.Flat
