import Rime.Mldsa87.Statement.Adaptive
import Rime.Mldsa87.Statement.Closed
/-! # Rime at ML-DSA-87: the bound with numbers under adaptive corruption

The adversary is classical, calls both hashes, makes at most q calls and N moves, corruptions among them, and corrupts
fewer than T parties. Its chance is at most the sum, over the guesses of the corrupt set and of the party whose runs
are counted, of the sides of Rime.Mldsa87.Statement.Closed for the reductions behind each guess. The reduction takes
whole streams and runs honest code for the guessed parties, so ε is that for whole streams at q + ownCalls calls, with
2^24 calls a move up to five parties and 2^31 above. Terms gives the number of guesses. The identity keys stand in the
game where the forger names rnd. The caps, the oracles and the limits are those of Rime.Mldsa87.Statement.Numbers, but
for static corruption. The sum over the guesses takes the place of the sum over the honest parties. The distinguisher
of ML-KEM-1024 is the one that draws up to 2^64 seeds at its start. No claim shows that the sum can lie under 1. -/
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
variable {ρ : Row} {W : World ρ.n}

/-- The adversary on whole streams. -/
def toWhole {w : Wire (setting ρ W)} :
    {whole : Bool} → Player (both (code w) whole) (Output ρ W) → Player (both (code w) true) (Output ρ W)
  | true, A => A | false, A => wholeOf (code w) A
/-- The static adversary for the guess cs, as an adversary of the inner game. -/
def guessedInner {w : Wire (setting ρ W)} {whole : Bool} (x : Tests) (cs : Guess ρ) (A : Player (both (code w) whole) (Output ρ W)) :
    Inner ρ (recast W cs) := direct (w := Moves.wire cs w) (whole := true) ((streams w).reduce x cs (toWhole A))
/-- A cap on the reduction's own calls for N moves. -/
def ownCalls (ρ : Row) (N : ℕ) : ℕ := moves ρ / 2 ^ 11 * (N + 1)
def Closed : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Capped W →
  ∀ (x : Tests) (k : Counts) least weak q N w whole (A : Player (both (code w) whole) (Output ρ W))
    (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), x.Ok ρ → k.Under W → Wired w →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N →
    let ε := eps (Closed.size ρ W true (q + ownCalls ρ N) N)
    ∀ a : Guess ρ → Advantages, (∀ cs ∈ pairs W ρ.t least weak, Covers (C' cs) (ld cs) weak (guessedInner x cs A) ε (a cs)) →
      chance (both (code w) whole) x ρ.t k least weak A ≤ ∑ cs ∈ pairs W ρ.t least weak, Closed.side ρ W weak ε (a cs)
/-- The number of guesses, where some honest party keeps the count of runs. -/
def Terms : Prop := ∀ (ρ : Row) (W : World ρ.n) (c : ℕ), #(pairs W c True true) = ρ.n.choose (c - 1) * (ρ.n - (c - 1)) ∧
  #(pairs W c True false) = ∑ f ∈ range c, ρ.n.choose f * (ρ.n - f)
end Rime.Mldsa87.MaskedForm.Model.Adaptive
