import Aggregate.Circuit.Statement.Fidelity.BoolTop
import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Circuit.Statement.Fidelity.Joint
/-! # The transcript steps of the inner proof's Boolean half

This module lists, as a sequence of transcript steps, the reads and draws that the inner verifier makes in its Boolean
half (section 8 of specs/aggregate-inner-proof.md). Message steps and draw steps give elements of `E` through the map
`φ` from `R`, and one step skips the words that the links absorb. `HalfStmt` claims that the circuit's rows for the
Boolean half force the checks of section 8, and that a claim on the message table leaves exactly when `each` is true.
It assumes `Top.Tied`, that `Y.boolean` is the recorded `boolean`, that lr0 is at most 13, and that group 0 has n +
lr0 row bits and 13 - lr0 column bits, where n is `Z.pins.n` and lr0 is `Z.pins.lr0`. `HalfStepsStmt` claims that the
listing of the Boolean half follows these steps, under the hypothesis `Named X φ`. -/
open Aggregate.Iop.Fields

open Finset Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]

variable (X : Model K R) (φ : R →ₐ[K] E)

/-- Returns the first three values of the sequence `v` as a triple. -/
def triple (v : ℕ → E) : E × E × E := (v 0, v 1, v 2)
/-- Returns the first four values of the sequence `v` as the pair `(v 0, v 1)`, followed by `v 2` and `v 3`. -/
def pairs (v : ℕ → E) : (E × E) × E × E := ((v 0, v 1), v 2, v 3)
/-- Returns `v 0` together with the next three values `v 1`, `v 2` and `v 3` as a function on `Fin 3`. -/
def headed (v : ℕ → E) : E × (Fin 3 → E) := (v 0, fun i => v (i + 1))

/-- Gives element `i` of a list of `n` elements that is read limb-major, as `ReadList(n)` reads it. Limb `l` of element
`i` is word `n * l + i` of `ws`, and a missing word counts as zero. The four limbs form an element of R, which `φ`
maps into E. -/
def listed (n : ℕ) (ws : List K) (i : Fin n) : E :=
  φ (elem X ((List.range 4).map fun l => ws.getD (n * l + i) 0))

/-- Builds `n` identical rounds. In each round, the verifier reads a message of `w` elements, which `parse` shapes, and
then draws one challenge. -/
def roundSteps {M : Type} (w : ℕ) (parse : (ℕ → E) → M) (n : ℕ) : List (Step K) :=
  (List.range n).flatMap fun _ => [msgE X φ w false parse, drawE X φ 1 first]

/-- Builds the steps of the linear check and the closing rounds of section 8. First come the eight draws `a` and `lw`,
then 19 rounds of two elements for the point `p`, then the value `v`. Then come 20 rounds of two elements for `zc`,
the pair `Tv`, `Kv`, and the final draw `lb`. -/
def closingSteps : List (Step K) :=
  drawE X φ 8 (vec 8) :: (roundSteps X φ 2 pair 19 ++ msgE X φ 1 false first ::
    (roundSteps X φ 2 pair 20 ++ [msgE X φ 2 false pair, drawE X φ 1 first]))

/-- Lists all steps of the Boolean half for `n` slot bits, starting with a skip over the `2 * (6 + 4 * n)` words that the
two links absorb. Next come `n + 7` draws (ro and the seven coordinates of rt after the constant r0), the list gs of
63 elements, the four draws z and ub, `n` slot rounds of four elements, and cb with mv_0..mv_2. Then come 8 rounds of
two elements for zt, 5 rounds of three elements for zy, the four values p_0..p_3, and `closingSteps`. -/
def steps (n : ℕ) : List (Step K) :=
  .skip [.k (2 * (6 + 4 * n))] :: drawE X φ (n + 7) (vec (n + 7)) ::
  .msg [.list 63] (listed X φ 63) :: drawE X φ 4 headed ::
  (roundSteps X φ 4 pairs n ++ msgE X φ 4 false headed :: (roundSteps X φ 2 pair 8 ++
    (roundSteps X φ 3 triple 5 ++ msgE X φ 4 false (vec 4) :: closingSteps X φ)))

/-- Claims that the circuit's rows for the Boolean half force the steps `steps X φ n` and their checks, in the form that
`Top.BooleanOk` asks. The hypotheses are that `X` and `φ` are tied, that `lr0 ≤ 13`, and that the first group has `13
- lr0` column bits and `n + lr0` row bits. They also require the recorded Boolean half `Y.boolean` to be the circuit's
`boolean` with the flag `each`. Under these hypotheses, when `each` is true the recording also leaves the claim on the
message table (`Top.LeavesMessage`). A run of `Y.boolean` yields a message claim exactly when `each` is true, for any
row weights `w` that meet their specification. -/
def HalfStmt : Prop :=
  ∀ (R P G : Type) [Field R] [Algebra Fields.K R] (X : Model Fields.K R) (lb : R → ℕ → R)
    (φ : R →ₐ[Fields.K] E4) (σ : ℕ → Fields.K) (Y : Top.Parts R P G) (Z : Statement) (each : Bool),
    Top.Tied X φ lb → Z.pins.lr0 ≤ 13 → Z.pins.g₀.kappa = 13 - Z.pins.lr0 →
    Z.pins.g₀.logMsg = Z.pins.n + Z.pins.lr0 →
    Y.boolean = boolean X.O lb (words X.O) Z.pins.n Z.pins.lr0 each →
    Top.BooleanOk X φ σ Y Z (steps X φ Z.pins.n) ∧ (each = true → Top.LeavesMessage X σ Y Z) ∧
      ∀ s links cnt w, (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) →
        SpecT X σ (Y.boolean s links cnt w) fun _ r _ => r.message.isSome = each

/-- Claims that every plain listing `B` of the Boolean half runs through the steps `steps X φ n`, for all parameters `n`,
`lr0`, the two links, `p₁` and `v₁`. The hypothesis is `Named X φ`: words of the transcript name the elements of `E`,
so that each draw has its stated distribution. `K` and `E` are finite fields here. -/
def HalfStepsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Fintype K] [Field R] [Field E] [Algebra K R] [Algebra K E] [Fintype E]
    (X : Model K R) (φ : R →ₐ[K] E), Named X φ →
    ∀ (B : Bool8 K E) n lr0 l₀ l₁ p₁ v₁, Follows (B.boolean n lr0 l₀ l₁ p₁ v₁) (steps X φ n)

end Aggregate.Iop.Fidelity.BoolHalf
