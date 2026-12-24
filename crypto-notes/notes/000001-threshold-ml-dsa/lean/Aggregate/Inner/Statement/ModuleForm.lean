import Aggregate.Inner.Statement.Errors
import Aggregate.Outer.Statement.MessageClaim

/-!
# The table of errors of the inner proof, and the claim on messages in the fold

The lines are those of section 11 of specs/aggregate-inner-proof.md, for the digest over a module. The fold's statements hold for any tables of
words, so for the table of messages with 64 spare rows.
-/

namespace Aggregate.Rounds
open Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Pins Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Circuit.Rounds

/-- The 18 lines of a size class, with challenges from a field of `Q` elements. The first is the batching of the ring
rows, of degrees 113 and 107 behind 18 bits of grinding. The eighth has 86 poles beside two for each slot. The last is
the point that links the digest's words. -/
def lines (P : Pins) (Q : ℕ) : List ℚ :=
  [max (113 * eps 0) (107 * eps 1) / 2 ^ 18, P.phi, P.slotRound, P.keyTableRound, P.ring, P.query, P.sampleLine Q,
    ((P.width + 2 ^ 23 + 2 * 2 ^ P.n + 86 + 2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) / Q / 2 ^ P.gR0,
    P.twist Q, P.linkTwist Q, P.other Q, P.batch Q, P.switch Q, (P.folds Q).foldr max 0, (P.outside Q).foldr max 0,
    (P.index Q).foldr max 0, finalRound Q, 2 ^ 15 / Q]
/-- **Errors.** Each line is at most 2^-218 in each class, and the first line misses it with one bit less. -/
def Errors : Prop := (∀ P ∈ [pins8, pins10, pins12], P.Ok ∧ ∀ x ∈ lines P (2 ^ 256), x ≤ 1 / 2 ^ 218) ∧
  1 / 2 ^ 218 < max (113 * eps 0) (107 * eps 1) / 2 ^ 17

/-- **The claim on messages joins the fold.** Take one or four inner proofs, each with five claims on the fixed tables and
one on its table of messages. If one claim is false, each round of the fold errs with at most 2^-218. If all are true,
some prover hands on a true claim at each draw. -/
def Joins : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (MU M Cz ln k mu sl cut : ℕ) (key : List (Entry E))
    (tab : ℕ → ℕ → ℕ → W) (L : ℕ → InnerClaims E) (S : Finset (Fin (MU + M + 6))),
    k ∈ [1, 4] → ln + 2 ≤ Cz → Cz ≤ MU → 18 ≤ M → KeyOk MU ln mu sl cut key → (∀ x, zOf MU M Cz x = none → x ∈ S) →
    let g := table MU M ln k key tab
    let P := fun j : Fin (6 * k) => (claim MU M Cz ln (j / 6) (L (j / 6)) (j % 6)).1
    let v := fun j : Fin (6 * k) => (claim MU M Cz ln (j / 6) (L (j / 6)) (j % 6)).2
    let fold := foldTree S (zOf MU M Cz) (order MU M Cz) P v
    let true' := ∀ c < k, (L c).Mv = MM ln (tab c) (L c).zo (L c).zc ∧
      ∀ i < 5, Holds (entrySum MU M key) (claim MU M Cz ln c (L c) i)
    (¬ true' → Fintype.card E = 2 ^ 256 → Prot.Doomed ((1 : ENNReal) / 2 ^ 218) (Holds g) fold) ∧
      (true' → Wins (Holds g) fold)

end Aggregate.Rounds
