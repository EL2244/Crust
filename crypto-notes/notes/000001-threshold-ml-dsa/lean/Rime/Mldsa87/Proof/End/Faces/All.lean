import Rime.Mldsa87.Proof.End.Faces.Count
import Rime.Mldsa87.Proof.End.Faces.Small
import Rime.Mldsa87.Proof.End.Faces.Usual
import Rime.Mldsa87.Proof.End.Faces.Wide
/-! # Rime at ML-DSA-87: the end at key-only forgery, on typed oracles and on both hashes

The four solvers of this end (the forger on a message, the same on a fresh low part of t, and the two distinguishers
of MLWE that judge them) as quantum programs with counted calls. On typed oracles alone, the inner game has the bound
2^-68 at one counted run, within stated caps, if the lattice advantages are at most 2^-75, the others at most 2^-102,
and a piece is kept at a rate of at least 1/2. No claim shows this rate at the seven Gaussian rows with T = N. -/
open Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Costs
namespace Rime.Mldsa87.End
def Faces : Prop := (Weights ∧ EndRows ∧ EndFlat) ∧ (Joined.EndRows ∧ Usual.Claims) ∧
  EndClaims ∧ (SizedEnd ∧ IdleEnd) ∧ ForgeRows
theorem faces : Faces :=
  ⟨⟨weights, endRows, endFlat⟩, ⟨Joined.endRows, Usual.claims⟩, endClaims,
    ⟨sizedEnd, idleEnd⟩, forgeRows_of_end⟩
end Rime.Mldsa87.End
