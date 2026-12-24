import Graupel.Proof.Top.KeyWorld
import Graupel.Statement.Reductions.SignAttempts
open Graupel.Proof.Sign
/-! # Graupel: the key-only forger against ML-DSA-65 -/
noncomputable section
namespace Graupel
open Common
open Common (Layer)
open Graupel.Proof.Sign
/-- The forger gets the seed ρ, the matrix A and t of a stock key. It draws one Gaussian vector r in place of the
rounding error of Γ, and answers all requests by `simulated`, with no signing key. It draws fresh blocks in the clear.
At an opening with a message it draws the challenge and the outcome first, shows A Z₁ + Z₂ - c t as w for an accepted
response Z and a uniform w otherwise, and writes the hash at the 16 inputs that μ and w give. A call of the hash at an
input with no written value goes to the challenger's oracle, and the other oracles are its own. A step makes at most
18 oracle calls. It reads two public functions on the P ^ 4 values of v. It outputs the adversary's forgery unchanged,
or, if there is none, a fixed pair with an empty commitment hash, which the verifier refuses. -/
def toForger (C : Caps) (E : Engine) :
    Layer Given InReply Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := Proof.Sign.Plain × Tries E.Block × Cover
  Z := Proof.Sign.Inner
  V := Inner.Ans
  ν := Inner.dist
  first i := (fun r => ((i.1.1, i.1.2, i.2), ⟨PK.of i.1 i.2, i.2, r⟩, .start, fun _ => none)) <$> sample (Rejection.gridGaussian C.bits)
  host := hosting C (simulated C E outer) (·.pk)
  last o _ := pure (o.getD ([], ⟨[], 0, fun _ => false⟩))
end Graupel
