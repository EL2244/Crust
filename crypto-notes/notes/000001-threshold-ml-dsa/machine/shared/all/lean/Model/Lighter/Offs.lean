import Model.Lighter.Fun
/-! The offsets of Pick in the lighter layer. -/
namespace Lighter
open Sig E2E
open Sig.Assemble (coef)
def Level.rd (Λ : Level) (w : Nat) : Nat := (2 * 1024 * Λ.m * w + 𝐪ₙ) / (2 * 𝐪ₙ) % (1024 * Λ.m)
/-- Offset ν at place n: the rounded X^ν₀ a₀ and X^ν₁ a₁ for the first two columns. -/
def Level.offs (Λ : Level) (A : Mat) (ν n : Nat) : Nat := (Λ.rd (coef (NP.X ^ (ν % 512) * A (n / 256) 0) (n % 256)).toNat
  + Λ.rd (coef (NP.X ^ (ν / 512) * A (n / 256) 1) (n % 256)).toNat) % (1024 * Λ.m)
/-- The layer uses these offsets and hashes 32 distinct ones. -/
def Layer.Full (K : Layer) : Prop := K.off = K.toLevel.offs ∧ ∀ A w, (K.rank A w).length = 32 ∧ (K.rank A w).Nodup
end Lighter
