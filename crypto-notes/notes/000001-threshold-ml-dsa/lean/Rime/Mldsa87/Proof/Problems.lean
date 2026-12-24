import Rime.Mldsa87.Model.Protocol
/-! # Rime at ML-DSA-87: the problems as the proof writes them

Each advantage is that of one named program. The bounds take these advantages as terms or premises, and no claim
proves a problem hard. The advantages euf (forgery under an identity key, with rnd named by the forger) and cca
(IND-CCA of the KEM) do not depend on the sizes of ML-DSA and stand in Rime.Proof.Problems. MLWE at a given law of the
key (mlweAt) stands in Rime.Mldsa87.Proof.Forge, and MSIS in Rime.Mldsa87.Masked.Proof.MsisSpec. No running time is
counted here. -/
noncomputable section
namespace Rime.Mldsa87
open Classical Function Shared.Games Common
/-- Decision MLWE on a uniform 8 by 7 matrix A: tell A s₁ + s₂ from a uniform vector. The coefficients of s₁ and s₂ are
exact discrete Gaussians with the standard deviation parameters √V₁ and √V₂. -/
def mlwe (V₁ V₂ : ℝ) (D : Mat × Vec 8 Fq → Closed Bool) : ℝ :=
  |odds (do let A ← sample (unif Mat); D (A, image A (← sample (gauss₂ √V₁ √V₂)))) - odds (do D (← sample (unif _)))|
/-- SelfTargetMSIS of ML-DSA-87 for a uniform matrix A and a uniform target t, with the hash as a random oracle that is
called twice, as Verify calls it. The solver outputs μ of 64 bytes, w₁ and z. With c drawn from the first 64 bytes of
the hash of μ ‖ w1Encode(w₁), it wins if z and 2 γ₂ w₁ - (A z - c t) have no centred coefficient above 769,537 in
absolute value, which is 2 γ₂ + 1 + 60 · 2^12. -/
def selfTarget (B : Mat × Vec 8 Fq → P (Bytes × Vec 8 (ZMod 16) × Vec 7 Fq)) : ℝ := Pr do
  let (A, t) ← sample (unif (Mat × Vec 8 Fq)); let (mu, w1, z) ← B (A, t)
  let c := sampleInBall (← call (take 64 (← call (mu ++ w1Encode w1))))
  pure (mu.length = 64 ∧ size (centred z) ≤ 769537 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t))) ≤ 769537)
/-- The answer of a random function at a use of F is uniform. -/
def Use.law : (u : Use) → PMF u.Ans
  | id .. | nonce _ | mask .. | abort _ | seed _ | coins _ | piece _ => unif _
/-- F as a PRF: tell F under one uniform 32-byte key from a random function. The distinguisher calls it by uses, and one
use may read many blocks of F. -/
def prf (F : Prf) (D : Prog Use Use.Ans Bool) : ℝ :=
  |odds (do let K ← sample (unif Key); D.via fun u => pure (F.use K u)) - (lazy Use.law D (fun _ => none) true).toReal|
end Rime.Mldsa87
