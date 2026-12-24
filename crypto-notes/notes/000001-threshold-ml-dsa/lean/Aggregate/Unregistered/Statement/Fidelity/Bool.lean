import Aggregate.Circuit.Statement.Fidelity.BoolMeaning
import Aggregate.Unregistered.Statement.Fidelity.BoolTop
import Aggregate.Unregistered.Statement.Fidelity.Joint
/-! # The Boolean half of the inner verifier for unregistered keys: what the circuit's rows force

This module lists the transcript steps of the Boolean half of the inner verifier for unregistered keys. The steps
follow the paragraph on the Boolean half in section 5 of specs/unregistered-keys.md, which amends section
8 of specs/aggregate-inner-proof.md. `HalfStmt` claims that the circuit's rows for this half force the verifier's run
along these steps. `HalfStepsStmt` claims that the verifier itself takes these steps. A name declared in this
namespace takes the place of the same name in the enclosing namespace, which treats registered keys. -/
open Aggregate.Iop.Fields

open Finset Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner (Bool8)

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]

variable (X : Model K R) (φ : R →ₐ[K] E)

/-- `headed v` splits the first six elements of `v` into element 0 and the vector of elements 1 to 5. `four v` is the
tuple of elements 0 to 3. -/
def headed (v : ℕ → E) : E × (Fin 5 → E) := (v 0, fun i => v (i + 1))
@[inherit_doc headed] def four (v : ℕ → E) : E × E × E × E := (v 0, v 1, v 2, v 3)

/-- The steps of the linear check and the closing rounds. A draw of ten elements (six for a, four for lw) comes first,
then 23 rounds of two elements each and a message of one element, v. Then come 20 rounds of two elements each, a
message of four elements (Tb, Kb, Ts, Ks) and a draw of one element, lb. -/
def closingSteps : List (Step K) :=
  drawE X φ 10 (vec 10) :: (roundSteps X φ 2 pair 23 ++ msgE X φ 1 false first ::
    (roundSteps X φ 2 pair 20 ++ [msgE X φ 4 false four, drawE X φ 1 first]))

/-- All steps of the Boolean half for `n` slot bits. The first step skips the 4 (6 + 4 n) absorbed words that hold the
base, count of word coordinates, value and slot point of the four links; then come a draw of n + 11 elements (ro and
the drawn coordinates of rt), the list gs of 63 elements and a draw of six elements (z and five for ub). After these
come `n` slot rounds of four elements, a message of six elements (cb and five for mv), 12 rounds of two elements, 5
rounds of three elements, a message of four elements (p_0 to p_3) and `closingSteps`. -/
def steps (n : ℕ) : List (Step K) :=
  .skip [.k (4 * (6 + 4 * n))] :: drawE X φ (n + 11) (vec (n + 11)) ::
  .msg [.list 63] (listed X φ 63) :: drawE X φ 6 headed ::
  (roundSteps X φ 4 pairs n ++ msgE X φ 6 false headed :: (roundSteps X φ 2 pair 12 ++
    (roundSteps X φ 3 triple 5 ++ msgE X φ 4 false (vec 4) :: closingSteps X φ)))

/-- The circuit's rows for the Boolean half force the verifier's run along `steps`. The claim is for every model `X`, map
`φ` into `Fields.E4`, limb function `lb`, sequence of words `σ`, family of circuit parts `Y` and parameter data `Z`.
It assumes `Top.Tied X φ lb`, that `Z.pins.lr0` is at most 17, and that group 0 of the opening has 17 - lr0 column
bits (`kappa`) and n + lr0 row bits (`logMsg`). It also assumes that `Y.boolean` is the circuit part `boolean` with
the constants `words X.O` and with the `n` and `lr0` of `Z.pins`. It concludes `Top.Any.BooleanOk` for the steps
`steps X φ Z.pins.n`, and `Top.Any.LeavesTwo`. -/
def HalfStmt : Prop :=
  ∀ (R P G : Type) [Field R] [Algebra Fields.K R] (X : Model Fields.K R) (lb : R → ℕ → R)
    (φ : R →ₐ[Fields.K] E4) (σ : ℕ → Fields.K) (Y : Top.Any.Parts R P G) (Z : Inner.Any.Digested),
    Top.Tied X φ lb → Z.pins.lr0 ≤ 17 → Z.pins.g₀.kappa = 17 - Z.pins.lr0 →
    Z.pins.g₀.logMsg = Z.pins.n + Z.pins.lr0 →
    Y.boolean = boolean X.O lb (words X.O) Z.pins.n Z.pins.lr0 →
    Top.Any.BooleanOk X φ σ Y Z (steps X φ Z.pins.n) ∧ Top.Any.LeavesTwo X σ Y

/-- The verifier of the Boolean half, `Inner.Any.boolean`, follows `steps X φ n`: it takes these steps, and each draw has
its distribution. The claim is for all fields `K`, `R` and `E` with `K` and `E` finite, every model `X` and every map
`φ`. The one hypothesis is `Named X φ`, which says that words name the elements of `E`. The claim holds for every `B`,
`n`, `lr0`, `l`, `p₁` and `v₁`. -/
def HalfStepsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Fintype K] [Field R] [Field E] [Algebra K R] [Algebra K E] [Fintype E]
    (X : Model K R) (φ : R →ₐ[K] E), Named X φ →
    ∀ (B : Bool8 K E) n lr0 l p₁ v₁, Follows (Inner.Any.boolean B n lr0 l p₁ v₁) (steps X φ n)

end Aggregate.Iop.Fidelity.BoolHalf.Any
