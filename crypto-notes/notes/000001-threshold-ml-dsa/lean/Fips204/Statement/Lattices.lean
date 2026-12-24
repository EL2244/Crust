import Fips204.Statement.Derived
import Fips204.Statement.Samplers
import Common.Ladder.Statement.Stock
/-! # The standard's ML-DSA-65 from the lattice problems

This joins two claims: the standard's own key generation, hedged signer and verifier on bytes are no easier to forge
than the signer on ideal draws (`DerivedBack`), and that signer is no easier to forge than MLWE, SelfTargetMSIS and MSIS
are to solve (`Common.Ladder.AnyMatrix`). `H` is a random oracle and forgers are classical. ExpandA reads a fixed function
`G`, such as SHAKE128, so the three problems are on the matrices that ExpandA gives. -/
noncomputable section
namespace Fips204
open Common Common.Ladder

/-- The probability that ExpandA of a uniform seed is an irregular matrix or passes its bound, where `matrixOf` gives the zero matrix, which is irregular. A
uniform matrix is irregular with probability under `2^-395`. -/
def irregular (G : Bytes → ℕ → Fin 256) (b : Bound) : ℝ :=
  ((matrixLaw G b).toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal
/-- The second oracle, which holds the last 768 bytes of each answer of `H`. -/
def tails : Bytes → PMF Tail := fun _ => unif Tail
/-- The forger of the game on ideal draws, with all of `t` shown. -/
def ideal (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) : Chosen (V := fun _ : Bytes => Tail) :=
  toIdeal (G := G) (b := b) (L := b.tries) true B
/-- The key-only forger that runs it under the simulator. -/
def keyOnly (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) : KeyOnly (world G b) :=
  id (α := _ → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Tail) _) (toKeyOnly tails b.tries (ideal G b B))
/-- The solver for MSIS. -/
def shortVector (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) : Rho × Mat → (world G b).Prog (Vec 5 Fq × Vec 6 Fq) :=
  id (α := _ → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Tail) _) (toMsisStrong tails Stock.key b.tries (ideal G b B))
/-- **ML-DSA-65 as FIPS 204 writes it,** with `t₀` shown to the forger: the internal functions with hedged signing, bounded
loops and answers of `H` of 1,024 bytes, under the bounds that `Derived` explains. The three problems are assumptions on `G`
too, and are not carried to uniform matrices here. At the least bounds, `2^128` calls and `2^64` requests the loss, beside the two terms on `G`, is ruled by
the `2^-126` of `LossSize`. The scope is that of `Derived`: Sign_internal and Verify_internal on messages `M'` of whole
bytes, loops bounded by `b`, classical forgers with counted calls, and `t₀` shown. It follows from `DerivedBack` and is proved
(`Fips204.Main.fromLattices`). Its `stmsis65` is the form with two calls of `H` that the verifier makes; its step to the
published one-oracle form holds for uniform matrices and costs about `(n + 2)^2/2^384` in `n` calls. `irregular G b` cannot be
evaluated at SHAKE128 itself; `TypicalExpand` bounds its mean over a random `G`. Forgers are classical. -/
def FromLattices : Prop := ∀ (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ) (B : RealForger),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → (∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) →
  let W := world G b; let F := keyOnly G b B
  let core := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F) +
    (stockLoss b.tries qH qS - 1 / 2 ^ 395 + irregular G b) + loss G b qH qS b.tries
  realChance false true G b B ≤ core ∧ realChance true true G b B ≤ core + W.msis65 (shortVector G b B)
/-- **The two terms on `G` are small for a random `G`.** Let `G` answer each input of ExpandA with independent uniform bytes,
and let RejNTTPoly have at least the 298 turns of Appendix C. Then an irregular matrix and a passed bound together have a
mean probability under `2^-250`. For SHAKE128 itself this is a heuristic. -/
def TypicalExpand : Prop := ∀ (b : Bound) (D : Finset Bytes) (n : ℕ), 298 ≤ b.ntt → 3 * b.ntt ≤ n →
  (∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D) →
  mean (onTable D n (·.G)) (fun G => .ofReal (irregular G b + matrixFails G b)) ≤ 1 / 2 ^ 395 + 60 / 2 ^ 256
end Fips204
