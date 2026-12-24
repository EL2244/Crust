import Common.LowBits.Statement
/-! # A recovered key forges

Some proofs let the adversary win with any short preimage of `t`. Such a preimage signs as the true key does: the chance
that an attempt of the stock signer passes depends on the secret through `t` alone. -/
noncomputable section
namespace Common.KeyOnly
open Classical
variable (W : World)
/-- Key recovery: from the seed, the matrix and `t`, find `(s₁, s₂)` with coefficients in `[-4, 4]` and `A s₁ + s₂ = t`. -/
def recovery (χ : PMF Pair) (B : (Rho × Mat) × Vec 6 Fq → W.Prog Pair) : ℝ := W.Pr do
  let a ← W.matrix; let t := image a.2 (← sample χ); let s ← B (a, t)
  pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image a.2 s = t)
/-- The forger that signs a random message with the recovered key. -/
def signWith (pre : Bytes) (L : ℕ) (B : (Rho × Mat) × Vec 6 Fq → W.Prog Pair) (k : (Rho × Mat) × Vec 6 Fq) :
    W.Prog (Bytes × Sig) := do
  let s ← B k; let m ← sample (LowBits.message pre)
  pure (m, (← Stock.sign W.hash 55 L k.1 s m).getD ⟨[], 0, fun _ => false⟩)
/-- For keys with coefficients in `[-4, 4]`, recovery is at most key-only forgery plus the stock signer's own rate of failure, with a random oracle and with
fixed functions. -/
def Recovery : Prop :=
  let Holds (W : World) := ∀ χ pre L B, LowBits.Short χ →
    recovery W χ B ≤ W.nma true χ 55 (signWith W pre L B) + LowBits.fail W pre χ L
  Holds .rom ∧ ∀ H expandA, Holds (.plain H expandA)
/-- For stock keys the rate of failure is small. The reduction picks the number of passes, and `2^17` give `2^-171`. -/
def Fails : Prop := (∀ pre (L : ℕ), L ≤ 2 ^ 64 → LowBits.fail .rom pre Stock.key L ≤ 0.999 ^ L + L / 2 ^ 189 + 1 / 2 ^ 204) ∧
  ∀ pre, LowBits.fail .rom pre Stock.key (2 ^ 17) ≤ 1 / 2 ^ 171
end Common.KeyOnly
