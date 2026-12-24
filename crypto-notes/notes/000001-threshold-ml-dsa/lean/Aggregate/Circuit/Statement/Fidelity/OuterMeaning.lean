import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Circuit.Statement.Fidelity.Outer
import Aggregate.Outer.Statement.MessageClaim
/-! # The outer circuit with a message for each index: statements

This module names the statement words of each inner proof in the outer circuit, following section 8 of specs/moraine-two-layer.md: the binary digits of its
shard, its bitmap and its message digest `md_c`. It defines `Hold`, which says
that linear forms take given words as their values. `LeafAt` in Circuit/Proof/Fidelity/ShownOuter.lean says what the circuit forces for one inner
proof: the inner verifier's own condition on its forms, and the climb of its shard's descriptor to `top` when the
digit words are 0 or 1. The theorem `outer_at` there proves, given what the rows of the inner verifier and of the fold force, that every assignment that meets the rows of `outerRows` gives
one inner proof per entry with `LeafAt` and a fitting point, and a fold run at level 65535 on
the system's key followed by the message digests, with the claims `foldClaims`.
`PointStmt` claims that the point built for an inner proof's claim on its message table evaluates to the point that
section 8 of specs/aggregate-proof-system.md fixes. -/
open Aggregate.Iop.MessageClaim

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K)

/-- `Hold σ forms words` says that the linear forms `forms` evaluate under the assignment `σ` to the words `words`, in
order. Each word of K is taken into R by `algebraMap`, and the two lists must have equal length. -/
def Hold (forms : List (Lc R)) (words : List K) : Prop :=
  forms.map (ev σ) = words.map (algebraMap K R)

/-- The list of the `n` statement words that start at index `a`, in order. Entry `i` is the value `σ (stmt (a + i))`. -/
def said (a n : ℕ) : List K := (List.range n).map fun i => σ (stmt (a + i))

/-- The `D.height` statement words that hold the binary digits of the shard of inner proof `c`, lowest first. They start
at word `D.payload + c * D.shown`, where `D.payload` is 36 + 4 NV and `D.shown` is the count of statement words for
one inner proof. -/
def digitsOf (D : Dims) (c : ℕ) : List K := said σ (D.payload + c * D.shown) D.height
/-- The `D.words` statement words that hold the bitmap of inner proof `c`. They follow that inner proof's shard digits. -/
def bitsOf (D : Dims) (c : ℕ) : List K := said σ (D.payload + c * D.shown + D.height) D.words
/-- The 7 statement words that hold the message digest `md_c` of inner proof `c`. They follow that inner proof's bitmap. -/
def digestOf (D : Dims) (c : ℕ) : List K := said σ (D.payload + c * D.shown + D.height + D.words) 7

/-- This statement claims that the point `stackPoint` builds for the message-table claim of inner proof `c` evaluates
under `σ` to the point that `MessageClaim.claim` gives for claim 5. That point has the column part (the two bits of
`c`, `zo`, zeros), the row part and selector of the inner proof's first claim, and table 14. The hypotheses are that
statement word 0 is 1, `row` has 20 forms, and `pointFits` holds on the stack with `MU` column and `M` row
coordinates. They also require that `L.zo` holds the values of the `slot` forms and `L.zc` the values of the `row`
forms. -/
def PointStmt : Prop :=
  ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K) (MU M Cz c : ℕ)
    (slot row : List (Lc R)) (L : InnerClaims R), σ (stmt 0) = 1 → row.length = 20 →
    pointFits ⟨MU, M, 4⟩ slot row c = true →
    (∀ i < slot.length, L.zo i = ev σ (slot.getD i [])) → (∀ i < 20, L.zc i = ev σ (row.getD i [])) →
    (stackPoint X.O ⟨MU, M, 4⟩ slot row c).map (ev σ) =
      List.ofFn (claim MU M Cz slot.length c L 5).1

end Aggregate.Iop.Fidelity
