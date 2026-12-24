import LowerBounds.Rounds.Statement.Balance
/-! # Good tables

From 300 bytes on, SampleInBall runs out of a uniform row with chance below $2^{-531}$, so none of the $2^{384}$ hash
values runs out, but for a chance $2^{-147}$. On such a table `ballFmt` and the standard's verifier agree on every
signature, with no side condition. At 256 bytes, the cap of the code, the same union gives $2^{-41}$. At 221 bytes it
gives nothing, so there the one-sided ties of `Statement/Balance` are the ones to use. -/
noncomputable section
namespace LowerBounds.Rounds
open Common Fips204 LowerBounds.Oracle

/-- A table is *good* if the format that it gives is balanced, and no hash value runs out of its row. -/
def GoodTable (X : Xof) (b : Bound) (c₀ : Chal) {n : ℕ} (G : Str 48 → Fin n → Fin 256) : Prop :=
  (∀ pk, (ballFmt (withStream X G) b c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)) ∧
    ∀ y : Str 48, sampleInBall ml65 (withStream X G) b y.1 ≠ none

/-- **Good tables.** If SampleInBall reads at most `b.ball` bytes, with $300 \le$ `b.ball` $\le n$, all tables but a
share $2^{-146}$ are good. -/
def GoodTables : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal), 300 ≤ b.ball → b.ball ≤ n →
    1 - 1 / 2 ^ 146 ≤ pr fun G : Str 48 → Fin n → Fin 256 => GoodTable X b c₀ G

/-- **On a good table the formats agree.** Algorithm 8 accepts a signature on `μ` exactly when it is valid in
`ballFmt` on the row `H μ`, and an output lands at a point in `stockFin` exactly when it does in `ballFmt`. -/
def GoodTies : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal) (G : Str 48 → Fin n → Fin 256), GoodTable X b c₀ G → ∀ pk : Bytes,
    (∀ (rest : Bytes) (H : Str 64 → Str (w1Len ml65) → Str 48) (mu : Str 64) (ct : Str 48),
      verifyMu ml65 (patch ml65 (withStream X G) H) b pk mu.1 (ct.1 ++ rest) = some true ↔
        (ballFmt (withStream X G) b c₀ pk).Valid (H mu) (some (ct, rest))) ∧
    ∀ (R : Str (w1Len ml65) → Str 48) (o : Option (Str 48 × Bytes)),
      ((stockFin ml65 (withStream X G) b pk).Valid R o ↔ (ballFmt (withStream X G) b c₀ pk).Valid R o) ∧
      ∀ w, (stockFin ml65 (withStream X G) b pk).Lands R o w ↔ (ballFmt (withStream X G) b c₀ pk).Lands R o w

/-- **Good tables at the code's cap.** From 256 bytes on, all tables but a share $2^{-40}$ are good. -/
def GoodAtCap : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal), 256 ≤ b.ball → b.ball ≤ n →
    1 - 1 / 2 ^ 40 ≤ pr fun G : Str 48 → Fin n → Fin 256 => GoodTable X b c₀ G

end LowerBounds.Rounds
