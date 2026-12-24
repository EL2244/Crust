import Graupel.Statement.LastMessage.Claim
import Graupel.Turns.Crew.Statement.Wrapper
/-! # Graupel by turns: the claims

The claims are for classical adversaries in the random oracle model, a dealt key and static corruption of at most f
parties. Any f + 1 records give the key, whatever T is. The claims reduce the scheme by turns to Graupel at threshold
f + 1, counted at its last message, so they carry all terms, premises and limits of Graupel/Statement/LastMessage/Claim.
An evaluator that passes no block meets the premise on the evaluator, so no rate of signing follows.

In the bound the PRF enters four times, collisions
of the hash enter twice, the term on openers is doubled, and the terms do not drop when no approver is allowed. Take
2 ^ 128 oracle calls, at most 2 ^ 100 messages, ε at most 2 ^ (-130.9) and all advantages at zero. Then the bound is under
2 ^ (-125.5) (computed), and Graupel's term n / 2 ^ 255 leads it. The PRF is a fixed function, so a search for
a key of 32 bytes shows in the four terms on the PRF alone. If each is 2 ^ (-128), as for a search with 2 ^ 128
evaluations, the bound is under 2 ^ (-124.7). These terms are for many keys (Costs). The dealer here draws ρ and s directly. Graupel/KeySeed prices a dealer
that expands them from a seed of 32 bytes at 2 ^ (-127.5) more for 2 ^ 128 calls, which moves
the figure here from 2 ^ (-125.5) to 2 ^ (-125.2) (computed). Quantum calls, the strong and one-more forms, key generation
and resharing are not covered. Pass/Claim has the count at a pass, by a reduction to Graupel at a true release. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α : Type}

/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (A : Adversary F Z α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The price of a search for the keys of a mask or for an opener. -/
def search (qH M : ℕ) : ℝ := qH / 2 ^ 256 + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- The adversary against Graupel at threshold f + 1. -/
def wrapped (A : Adversary F Z (Forgery types)) : Graupel.Adversary F.toPrimitives (Z.f + 1) Z.N := (toGraupel F Z C).run A

/-- Approvals: an honest member goes on past its openers, while the approval of an honest approver is missing, only if
the PRF is broken or a search succeeds. -/
def Approvals : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z Unit) (qH M : ℕ),
  Bounded F Z A qH M → chance F Z (barred F Z) C A ≤ advPrfs F Z C (barred F Z) A + search qH M
/-- Each forger gives a forger of Graupel at its last message, with 2 ^ 15 more oracle calls for each message. -/
def FromGraupel : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.f + 1 ≤ Z.T → Bounded F Z A qH M → let B := wrapped F Z C A
  Graupel.Bounded F.toPrimitives (Z.f + 1) Z.N B (qH + 2 ^ 15 * (M + 1)) M ∧
  chance F Z (goal F Z moment) C A ≤ advPrfs F Z C (goal F Z moment) A + advCollision F Z C A + search qH M +
    advPrf F.toPrimitives (Z.f + 1) Z.N C B .answered + forge F.toPrimitives (Z.f + 1) Z.N .answered C B
/-- Unforgeability at both counts, with Graupel's terms read at the wrapped adversary. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  Bounded F Z A qH M → let B := wrapped F Z C A; let G := F.toPrimitives; let t := Z.f + 1
  chance F Z (goal F Z moment) C A ≤ bound (calls (qH + 2 ^ 15 * (M + 1)) M) ε
    (advPrfs F Z C (goal F Z moment) A + advCollision F Z C A + search qH M + 2 * advPrf G t Z.N C B .answered +
      Graupel.advCollision G t Z.N C B)
    (LastMessage.machinery G t Z.N C B) (2 ^ (1.21 : ℝ) * LastMessage.advForgery G t Z.N C B)
end Graupel.Turns.Crew
