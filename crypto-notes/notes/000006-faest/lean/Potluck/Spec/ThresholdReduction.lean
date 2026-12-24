import Potluck.Spec.ThresholdSimulator
/-! # From a threshold forger to a forger with presignatures, or to a collision

Both programs run the threshold forger once. -/
namespace Faest
open Prog hiding pure bind
namespace Group
variable (G : Group)

/-- The signature, if any, in an answer of the single signer. -/
def issued : (q : G.C.PreQ) → G.C.PreSig.R q → G.C.Signed
  | .ro _, _ => []
  | .sign msg _, σ => [(msg, σ)]
  | .pre, _ => []
  | .fin _ msg, r => Option.elim r [] fun x => [(msg, x.2)]

def recordIssued (q : G.C.PreQ) (l : G.C.Signed) : Prog G.C.PreSig (G.C.PreSig.R q × G.C.Signed) := do
  let r ← ask (S := G.C.PreSig) q
  pure (r, G.issued q r ++ l)

/-- Run the forger against the simulator, and output the first of its signatures that the single signer did not issue. -/
def reduction (A : G.Forger) : G.C.PreForger := fun pk => do
  let ((msg, σs), l) ← (G.simulated pk (A pk)).simulate G.recordIssued []
  pure (msg, (σs.find? (G.C.isFresh true l msg)).getD [])

/-- Play the threshold game with a key of one's own, and look for a message on which a signer answered Round 1 and
which has the same digest as the forged message. -/
def collisionFinder (A : G.Forger) : Prog G.C.O (Bits × Bits) := do
  let (pk, (msg, _), s) ← G.play A
  let mu ← G.C.digest pk msg
  let other := s.votes.find? fun v => v.msg ≠ msg ∧ v.req.mu = mu
  pure (G.C.z0 pk msg, G.C.z0 pk ((other.map (·.msg)).getD msg))

end Group
end Faest
