import Common.Hops.Game
import Rime.Model.Functions
/-! # Rime: the laws of pieces, MLWE at a law, and forgery at the end of the chain -/
open Common
noncomputable section
namespace Rime
open Classical Finset
/-- A vector with coefficients uniform on the integers from lo to lo + w. -/
def boxInt (n : ℕ) (lo : ℤ) (w : ℕ) : PMF (Vec n ℤ) := (fun v i => lo + (v i).val) <$> unif (Vec n (Fin (w + 1)))
/-- The key law of ML-DSA-65: all coefficients uniform in [-4, 4]. -/
def stockKey : PMF Pair := do pure (← boxInt 5 (-4) 8, ← boxInt 6 (-4) 8)
/-- The law of a piece in the MLWE term: exact discrete Gaussians, or the key law of ML-DSA-65. -/
def PieceDist.exact : PieceDist → PMF Pair
  | gauss v₁ v₂ => gauss₂ √(v₁ / 256) √(v₂ / 256)
  | uniform => stockKey
/-- Decision MLWE on a uniform 6 by 5 matrix, with secret and error drawn from χ. -/
def mlweAt (χ : PMF Pair) (D : Mat × Vec 6 Fq → Closed Bool) : ℝ :=
  |odds (do let A ← sample (unif Mat); D (A, Common.image A (← sample χ))) - odds (do D (← sample (unif _)))|
def verifyMu {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (mu : Bytes) (s : Sig) : M Prop := do
  let c := sampleInBall (← hash s.ct)
  let w1 : Vec 6 (ZMod 16) := fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
  pure (mu.length = 64 ∧ size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (← hash (mu ++ w1Encode w1)) ∧ #{i | s.h i} ≤ 55)
def forgeMu (B : (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let t ← sample (unif (Vec 6 Fq)); let (mu, s) ← B (a, t)
  verifyMu call ⟨a.1, a.2, high t⟩ mu s
/-- Key-only forgery with at most 55 hints, under the key of a vector t drawn from key A. The forger sees all of t. Its
string stands for the formatted message and may be any string. -/
def forge (key : Mat → PMF (Vec 6 Fq)) (B : (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let t ← sample (key a.2); let (m, s) ← B (a, t)
  pure ((← verify call ⟨a.1, a.2, high t⟩ m s) ∧ #{i | s.h i} ≤ 55)
end Rime
