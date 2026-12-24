import Aggregate.Circuit.Statement.Fidelity.Join
import Aggregate.Circuit.Statement.Fidelity.LimbsField
/-! # The circuit's run on four-limb words

This module defines the model `limbs`, whose coefficients lie in the field `Q` of four 64-bit limbs, so that the
circuit's run is computed on machine words and only the finished recording is mapped to `E4`.
`WordStmt` states that four limbs in `K` recompose an element on the
powers of Y, and that words, XOR and AND behave as on 64-bit integers. `MapStmt` states that, for a model with the AND
and the permutation calls of `pinned`, a `K`-algebra map to `E4` carries each linear form's value to its image, and an
assignment meets a recording exactly if it meets the mapped one. `MeetsStmt` states that a witness of the constraint
system of section 5 of specs/aggregate-proof-system.md meets the run on limbs, if `S.β = β`, statement word 0 is 1,
and the mapped run lies within a recording placed
in the
matrices. -/

open Finset

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Aggregate.Iop.Placement

/-- The model of the circuit's arithmetic over `K` with coefficients in the field `Q`, whose elements are four 64-bit
limbs that `emb` maps into `E4`. It takes its operations on coefficients from `ops`, reads words by `word`, and takes
the AND of words and the calls of the permutation from `pinned`. The other fields prove the model's laws for these
choices. -/
noncomputable def limbs : Model K Q where
  O := ops
  wd := word
  band := pinned.band
  U := pinned.U
  two := CharTwo.two_eq_zero
  zero c h := (emb_eq_zero c).1 ((limbs_ops.1 c).1 h)
  isK c h := ((low_iff c).1 h).imp fun k e => emb_injective (by rw [e, emb_algebraMap])
  ck n := emb_injective (by rw [emb_algebraMap]; exact limbs_ops.2.2.1 n)
  one := pinned.one
  free f h := powers_free f (by
    have := congrArg embAlg h
    rw [map_sum, map_zero] at this
    simpa only [embAlg_apply, emb_mul, emb_algebraMap, ops, emb_yPow] using this)
  roots := roots_K

/-- This statement claims that each limb of an element of `Q` is the image of an element of K, and that an element equals
the sum over `l` < 4 of its limb `l` times `limbs.O.y l`, where `limbs.O.y i` is the `i`-th power of `limbs.O.y 1`. It
also claims that `limbs.wd` sends the XOR of two numbers to the sum of their words, is injective on numbers below
2^64, and reaches every element of K from some number below 2^64. Finally, `limbs.band` applied to two words gives the
word of the bitwise AND of their numbers. -/
def WordStmt : Prop :=
  (∀ (c : Q) l, ∃ k, c.limb l = algebraMap K Q k) ∧
  (∀ c : Q, ∑ l ∈ range 4, c.limb l * limbs.O.y l = c) ∧ (∀ i, limbs.O.y i = limbs.O.y 1 ^ i) ∧
  (∀ a b, limbs.wd (a ^^^ b) = limbs.wd a + limbs.wd b) ∧ Set.InjOn limbs.wd (Set.Iio (2 ^ 64)) ∧
  (∀ k, ∃ n < 2 ^ 64, limbs.wd n = k) ∧
  ∀ a b, limbs.band (limbs.wd a) (limbs.wd b) = limbs.wd (a &&& b)

/-- This statement concerns any field `R` that is a K-algebra, any model `X` over `R` whose `band` and `U` equal those of
`pinned`, any K-algebra map `φ` from `R` to E4, and any assignment `σ`. It claims that evaluating a linear form after
mapping it by `φ` gives `φ` of its value, and that `vk` is unchanged by the map. It also claims that a recording `s`
is `Good` under `X` exactly when its image under `φ` is `Good` under `pinned`. -/
def MapStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K),
    X.band = pinned.band → X.U = pinned.U →
    (∀ l : Lc R, ev σ (l.map φ) = φ (ev σ l) ∧ vk σ (l.map φ) = vk σ l) ∧
    ∀ s : Sh R, Good pinned σ (s.map φ) ↔ Good X σ s

/-- This statement concerns a system `S` with `S.β = β` whose statement begins with the word 1, a recording `R` over E4, a
placement `p`, a word assignment `W` and a recording `s` over `Q`. Assume that `S`, `R` and `p` are `Placed`, that the
image of `s` under `emb` lies `Within` `R`, and that `W` is a witness of the constraint system of section 5 of specs/aggregate-proof-system.md. Then the
assignment `asg S p W` makes `s` `Good` under the model `limbs`. -/
def MeetsStmt : Prop :=
  ∀ (S : Sys K E2 E4) (R : Recorded E4) (p : Placement) (W : ℕ → K) (s : Sh Q),
    S.β = β → S.stmt.head? = some 1 → Placed S R p → Within (s.map emb) R → S.Witness W →
    Good limbs (asg S p W) s

end Aggregate.Iop.Fidelity
