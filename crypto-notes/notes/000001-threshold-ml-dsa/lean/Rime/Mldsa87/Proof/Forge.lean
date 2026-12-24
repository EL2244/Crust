import Rime.Mldsa87.Model.Functions
import Rime.Proof.EndProblems
/-! # ML-DSA-87: the laws of pieces, MLWE at a law, and key-only forgery

These are the problems at the end of the bounds. Each advantage is that of one given program. In the two games of
forgery the hash of FIPS 204 is a random oracle, ρ and A are uniform and independent, and the forger has no signing
oracle. A signature is handed in decoded, with at most 75 hints. -/
open Common
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Shared.Games
/-- The law of a secret key of ML-DSA-87: each coefficient of s₁ and s₂ is uniform in [-2, 2]. -/
def stockKey : PMF Pair := do pure (← boxInt 7 (-2) 4, ← boxInt 8 (-2) 4)
/-- The law of a piece in the MLWE term: exact discrete Gaussians with the variance parameters v₁/256 and v₂/256, or the
key law of ML-DSA-87. -/
def PieceDist.exact : PieceDist → PMF Pair
  | gauss v₁ v₂ => gauss₂ √(v₁ / 256) √(v₂ / 256)
  | uniform => stockKey
/-- The advantage of D in decision MLWE with eight by seven polynomials. D gets a uniform A, and either A s₁ + s₂ for (s₁,
s₂) drawn from χ or a uniform vector. -/
def mlweAt (χ : PMF Pair) (D : Mat × Vec 8 Fq → Closed Bool) : ℝ :=
  |odds (do let A ← sample (unif Mat); D (A, image A (← sample χ))) - odds (do D (← sample (unif _)))|
/-- The test of Verify on a given μ of 64 bytes in place of a message: the norm of z, the challenge hash of μ ‖ w₁, and at
most 75 hints. -/
def verifyMu {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (mu : Bytes) (s : Sig) : M Prop := do
  let c := sampleInBall (← hash s.ct)
  let w1 : Vec 8 (ZMod 16) := fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
  pure (mu.length = 64 ∧ size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (← hash (mu ++ w1Encode w1)) ∧ #{i | s.h i} ≤ 75)
/-- Key-only forgery on a μ that the forger chooses. The vector t is uniform, the forger sees ρ, A and all of t, and the
signature must verify under the high part of t. -/
def forgeMu (B : (Key × Mat) × Vec 8 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let t ← sample (unif (Vec 8 Fq)); let (mu, s) ← B (a, t)
  verifyMu call ⟨a.1, a.2, high t⟩ mu s
/-- Key-only forgery on a message, for a vector t drawn from key A. The forger sees ρ, A and all of t, so it also sees the
low part t₀ unless key clears it. The message is the string that Verify hashes after tr, and the game does not test
its format. With a uniform t this is not key-only forgery of stock ML-DSA-87. End.Hides leads there, at the price of
one more term of MLWE. -/
def forge (key : Mat → PMF (Vec 8 Fq)) (B : (Key × Mat) × Vec 8 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let t ← sample (key a.2); let (m, s) ← B (a, t)
  pure ((← verify call ⟨a.1, a.2, high t⟩ m s) ∧ #{i | s.h i} ≤ 75)
end Rime.Mldsa87
