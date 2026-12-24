import LowerBounds.Aggregate.Lasting.Statement
/-! # The histories of the witness for `Size65Lasting` -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000

namespace MLDSA
/-- A program of set-up. -/
abbrev Past (N L : ℕ) (O : Type) :=
  Alg3 (Dig × W1) Seed ((Rho ⊕ Rho × Rho × Dig) ⊕ Fin N × Dig) ((KeyPart × Rho) × Dig) (Dig × Fin L) Nonce O

variable {N L : ℕ} {M Ω₀ : Type} (hist : World N M × Ω₀ → Past N L (Fin N → M))
/-- The input of the message digest of signer `j` on `m`. -/
def World.place (w : World N M) (j : Fin N) (m : M) : Dig × M := (w.tr (w.rho j, (w.key j).pub.t1), m)

/-- The history returns the list. It makes at most `Q` calls of the challenge hash and `R` others. The program `trail` reads the table
of message digests by at most `n` calls and in no other way, and it meets each message that is listed or signed. No signer is asked
for the message listed for it. -/
structure Within (trail : World N M × Ω₀ → (Dig × W1 → Seed) → Served Nonce Dig KeyPart Rho Rho Dig N L → Alg (Dig × M) Dig Unit)
    (Q R n : ℕ) : Prop where
  calls : ∀ ω H T, (asked H ((hist ω).fix T id)).length ≤ Q
  reads : ∀ ω H T, ((hist ω).reads H T).length ≤ R
  blind : ∀ w o mu, trail ({ w with mu := mu }, o) = trail (w, o)
  short : ∀ ω H T, (asked ω.1.mu (trail ω H T)).length ≤ n
  listed : ∀ ω H T j, ω.1.place j ((hist ω).eval H T j) ∈ asked ω.1.mu (trail ω H T)
  asks : ∀ ω H T j d, .inl (.inr (j, d)) ∈ (hist ω).reads H T →
    ∃ m, m ≠ (hist ω).eval H T j ∧ d = ω.1.digest j m ∧ ω.1.place j m ∈ asked ω.1.mu (trail ω H T)
end MLDSA
end LowerBounds.Aggregate
