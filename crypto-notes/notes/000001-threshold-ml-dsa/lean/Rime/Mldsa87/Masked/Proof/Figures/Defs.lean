import Rime.Mldsa87.Masked.Model.Functions
import Rime.Mldsa87.Proof.Figures.Defs
/-! # The masked form at ML-DSA-87: the laws of challenges, picks and flags

Challenges have weight 60 and come from commitment hashes c̃ of 64 bytes. Gaussians, cosets, Good and centres are
those of Rime.Mldsa87.Proof.Figures.Defs. -/
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Constants
open Classical Finset Shared.Games
export Rime.Constants (moment chance avg Within coin after)
export Rime.Mldsa87.Constants (RealPair gaussAt wide onCoset Smooth Good centre)
/-- The answers of FIPS 204's hash at the inputs of 64 bytes, which SampleInBall reads. -/
abbrev Table := B 64 → Out
/-- The law of the challenge at a uniform commitment hash. -/
def drawn (g : Table) : PMF Challenge := (unif (B 64)).map fun x => sampleInBall (g x)
/-- The table is even: no challenge of weight 60 has more than 1 + 2^-74 times its uniform probability, and a challenge of
another weight, which a stream that runs out gives, has probability at most 2^-74. -/
def EvenTable (g : Table) : Prop := (∀ c : Challenge, #{k | c k ≠ 0} = 60 → drawn g c ≤ .ofReal ((1 + 2 ^ (-74 : ℤ)) / (Nat.choose 256 60 * 2 ^ 60))) ∧
  chance (drawn g) (fun c => #{k | c k ≠ 0} ≠ 60) ≤ .ofReal (2 ^ (-74 : ℤ))
/-- A challenge that Steer can pick: SampleInBall can give it, and it passes the filter. -/
def Picked (c : Challenge) : Prop := (∃ o, c = sampleInBall o) ∧ admissible c
/-- The challenge at the pick among eight uniform commitment hashes, or none if no challenge passes the filter. -/
def pickLaw (g : Table) (hidden : ℕ) (t : Vec 8 Fq) (C : Cells) : PMF (Option Challenge) :=
  (unif (Fin 8 → B 64)).map fun x => (choose hidden t C fun j => sampleInBall (g (x j))).map fun j => sampleInBall (g (x j))
/-- The accept test of the row, which here also fails once its integer e reaches 2^58. The field cut of
Core.Figures.HoldsMasked says that this changes nothing on nonces that the sampler gives, shares that pass the key
check and challenges that Steer can pick. -/
def acceptCut (ρ : Row) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : Bool :=
  accept ρ.Z ρ.L ρ.lnMZ c N x u && decide (2 * ρ.L * cross c N x + energy c N + ρ.lnMZ < 2 ^ 58)
/-- The law of the flag on uniform coins. -/
def flagLaw (ρ : Row) (c : Challenge) (N x : Pair) : PMF Bool := (unif (Fin 64 → B 8)).map (acceptCut ρ c N x)
end Rime.Mldsa87.MaskedForm.Constants
