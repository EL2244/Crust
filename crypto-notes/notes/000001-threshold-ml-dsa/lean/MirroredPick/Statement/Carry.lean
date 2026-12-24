import Mathlib
/-! # Products by carries: honest products are exact

In `proofs/engine-carries.md` each of `T` parties keeps its term `pf` of a product modulo `Q₁` as its share and sends the top
digit of each coefficient in base `T`. The coordinator reads from the digits how often the terms wrap. Lemma 1 there says
that this carry is the true one.

* `Carry` is the lemma on exact representatives.
* `CarryInFractions` is its clause on a build that forms the digit from fractions in fixed point, for one coefficient.

**Model.** The ring is any commutative ring with integer coefficients, and a slot is any ring homomorphism to the integers
modulo a number `p`. That the terms add up to `sp` modulo `Q₁` is a premise: the proof of Lemma 1 in `proofs/engine-carries.md` takes it from Lemma 2 (g) of
`proofs/moulin-unaided-engine.md` and the rounding of JointKey.

**Left out.** That premise, the step from sums of fractions in 64 bits to a bound `ε` (a witness takes `2^-60`), the packing
of digits, pads, and the last sentence of the lemma, which bounds `sp` at the constants of the two engines. -/
noncomputable section
namespace MirroredPick
open Finset

/-- The offset `of`: `⌊Q₁/2T⌋` at rank 0 and zero elsewhere. -/
def offset (T Q : ℕ) (i : Fin T) : ℤ := if i.val = 0 then (Q / (2 * T) : ℕ) else 0

/-- The representative of `x` modulo `Q₁` in `[-of, Q₁ - of)`. -/
def rep (Q : ℕ) (off x : ℤ) : ℤ := (x + off) % Q - off

/-- The digit `cy = ⌊T (X + of)/Q₁⌋`. -/
def digit (T Q : ℕ) (off X : ℤ) : ℤ := ⌊(T * (X + off) : ℚ) / Q⌋

/-- The carry `κ = ⌈C/T⌉` for the sum `C` of the digits. -/
def carry (T : ℕ) (C : ℤ) : ℤ := ⌈(C : ℚ) / T⌉

/-- **Lemma 1.** Let the terms `pf` add up to `sp = ph ph' - Σ ow + Σ pm` modulo `Q₁`, and let `sp` lie within `Q₁/4T`.
Then digits and carries lie in `[0, T)`. The shares `ps` of a slot add up to the product of the two slots once the slot of
`Q₁ κ` is taken off, by the party that holds the carry (a hidden slot) or from the sum (an opened slot). -/
def Carry : Prop := ∀ (T Q p : ℕ), 0 < T → 0 < Q →
  ∀ (O ι : Type) [CommRing O] (coeff : O ≃+ (ι → ℤ)) (slot : O →+* ZMod p) (ph ph' : O) (ow pm pf : Fin T → O),
    let sp := ph * ph' - ∑ i, ow i + ∑ i, pm i
    (∀ c, ∑ i, coeff (pf i) c ≡ coeff sp c [ZMOD Q]) → (∀ c, 4 * T * |coeff sp c| ≤ Q) →
    let X i := coeff.symm fun c => rep Q (offset T Q i) (coeff (pf i) c)
    let cy i c := digit T Q (offset T Q i) (coeff (X i) c)
    let κ := coeff.symm fun c => carry T (∑ i, cy i c)
    let ps i := slot (X i - pm i + ow i)
    (∀ i c, 0 ≤ cy i c ∧ cy i c < T) ∧ (∀ c, 0 ≤ coeff κ c ∧ coeff κ c < T) ∧
    (∀ holder, ∑ i, (ps i - if i = holder then slot (Q * κ) else 0) = slot ph * slot ph') ∧
    ∑ i, ps i - slot (Q * κ) = slot ph * slot ph'

/-- **With fractions.** Let each party hold an integer `X` and a fraction `f` in `[0, 1)` within `ε` of `(X + of)/Q₁`, and send
`⌊T f⌋`. If `T² ε + T/Q₁ ≤ 1/4`, the carry lies in `[0, T)` and the `X` add up to `sp + κ Q₁`. -/
def CarryInFractions : Prop := ∀ (T Q : ℕ), 0 < T → 0 < Q → ∀ (ε : ℚ) (sp : ℤ) (X : Fin T → ℤ) (f : Fin T → ℚ),
  (T : ℚ) ^ 2 * ε + T / Q ≤ 1 / 4 → (∀ i, 0 ≤ f i ∧ f i < 1 ∧ |f i - (X i + offset T Q i) / Q| ≤ ε) →
  ∑ i, X i ≡ sp [ZMOD Q] → 4 * T * |sp| ≤ Q →
  let κ := carry T (∑ i, ⌊T * f i⌋)
  0 ≤ κ ∧ κ < T ∧ ∑ i, X i = sp + κ * Q

end MirroredPick
