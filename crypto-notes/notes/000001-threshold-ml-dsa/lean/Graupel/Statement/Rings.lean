import Mathlib
import Common.MLDSA
/-! # Graupel: the rings of the two keys, and closeness modulo 1

Two rings carry Graupel's ciphertexts. The opening key ok and the ciphertexts that parties decrypt live in
`RingOk = ℤ[X, ζ₇, ζ₁₁]`, the subring of ℂ that a primitive root of unity X of order 512 and primitive roots ζ₇ and ζ₁₁ of
orders 7 and 11 generate. It has degree 15,360 over ℤ, and `RQ` is `RingOk` modulo `Q`, a product of six primes of
about 28 bits. The evaluation key sk and 48 of the public table's 72 rows live in `RingSk = ℤ[ζ₅, X, ζ₇, ζ₁₁]`, of degree 61,440,
modulo products of primes of one chain.

An element of `RingOk` is written on the basis `X^i ζ₇^(3^a) ζ₁₁^(2^b)`, and an element of `RingSk` as four such vectors,
the parts that `ζ₅^(2^a)` multiplies. The last part of this file says when a value modulo `Q`, read as a fraction of `Q`,
is close to a real number modulo 1. Finiteness and the coefficient map of `RQ` need proofs, so they stand in
`Graupel.Proof.Ring`. -/
noncomputable section
namespace Graupel
open Classical Finset Common

/-! ## The moduli -/
/-- The six lowest primes of the chain of moduli. -/
def primes : Fin 6 → ℕ := ![232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
/-- The modulus of ciphertexts under the opening key: the product of the six primes, about 2^166.8. -/
def Q : ℕ := ∏ i, primes i
instance instNeZeroQ : NeZero Q := ⟨by decide +kernel⟩
/-- `Q` as a real number: the product of the same six primes, taken in ℝ. -/
def realQ : ℝ := 232798721 * 234572801 * 232207361 * 231024641 * 236346881 * 236938241
/-- The integers modulo `Q`. -/
abbrev ZQ := ZMod Q
/-- The chain of moduli of the evaluation key: 29 primes, from the bottom, and then five special primes. -/
def chainPrimes : List ℕ := [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401,
  378273281, 1001566721, 268477441, 269660161, 1002355201, 95208961, 94026241, 1000975361,
  536166401, 537349121, 266506241, 19909121, 20697601, 21091841, 16360961, 21880321,
  14784001, 24640001, 24837121, 13009921, 47308801, 935925761, 931392001, 939079681, 939671041, 929420801]
/-- Prime `i` of the chain, or 1 past its end. -/
def chainPrime (i : ℕ) : ℕ := chainPrimes.getD i 1

/-! ## The ring of the opening key -/
/-- The root of unity `exp(2πi/m)`. -/
def unitRoot (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
/-- The ring `ℤ[X, ζ₇, ζ₁₁]`, where X is a primitive root of unity of order 512: the subring of ℂ that the three roots
generate. It equals `ℤ[ζ]` for a primitive root ζ of order 39,424, and has degree 15,360 over ℤ. -/
def RingOk : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {unitRoot 512, unitRoot 7, unitRoot 11}
/-- The root X of order 512. -/
def RingOk.X : RingOk := ⟨unitRoot 512, Algebra.subset_adjoin (by simp)⟩
/-- The root ζ₇ of order 7. -/
def RingOk.zeta7 : RingOk := ⟨unitRoot 7, Algebra.subset_adjoin (by simp)⟩
/-- The root ζ₁₁ of order 11. -/
def RingOk.zeta11 : RingOk := ⟨unitRoot 11, Algebra.subset_adjoin (by simp)⟩
/-- The basis of `RingOk` over ℤ. Place `256 (10 a + b) + i` holds `X^i ζ₇^(3^a) ζ₁₁^(2^b)`, for `i < 256`, `b < 10`
and `a < 6`. -/
def RingOk.basis (k : Fin 15360) : RingOk :=
  RingOk.X ^ (k.val % 256) * RingOk.zeta7 ^ 3 ^ (k.val / 2560) * RingOk.zeta11 ^ 2 ^ (k.val / 256 % 10)
/-- Integer coefficients on the basis of `RingOk`. -/
abbrev Coefficients := Fin 15360 → ℤ
/-- The element of `RingOk` with integer coefficients `v`. -/
def RingOk.element (v : Coefficients) : RingOk := ∑ k, v k • RingOk.basis k
/-- `RingOk` modulo `Q`: the ring of ciphertexts under the opening key. -/
abbrev RQ := RingOk ⧸ Ideal.span {(Q : RingOk)}
/-- The element of `RQ` with integer coefficients `v`. -/
def ringElement (v : Coefficients) : RQ := Ideal.Quotient.mk _ (RingOk.element v)
/-- The element of `RQ` with coefficients `c` modulo `Q`, each read on `[-Q/2, Q/2]`. -/
def RQ.ofCoefficients (c : Fin 15360 → ZMod Q) : RQ := ringElement fun k => (c k).valMinAbs
/-- `RingOk` modulo any modulus `M`. -/
abbrev RingOk.Mod (M : ℕ) := RingOk ⧸ Ideal.span {(M : RingOk)}

/-! ## The ring of the evaluation key -/
/-- The ring `ℤ[ζ₅, X, ζ₇, ζ₁₁]`: the subring of ℂ that the four roots generate. It has degree 61,440 over ℤ. -/
def RingSk : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {unitRoot 5, unitRoot 512, unitRoot 7, unitRoot 11}
/-- The root ζ₅ of order 5. -/
def RingSk.zeta5 : RingSk := ⟨unitRoot 5, Algebra.subset_adjoin (by simp)⟩
/-- `RingOk` lies in `RingSk`. -/
def RingSk.ofOk : RingOk →+* RingSk :=
  (Subalgebra.inclusion (show RingOk ≤ RingSk from Algebra.adjoin_mono (Set.subset_insert ..))).toRingHom
/-- The coefficients of an element of `RingSk`: part `a` holds, on the basis of `RingOk`, what `ζ₅^(2^a)` multiplies. -/
abbrev Parts := Fin 4 → Coefficients
/-- The value of the parts `v` where ζ₅, X, ζ₇ and ζ₁₁ take the values `y`, `x`, `z` and `u`. -/
def partsValue {B : Type} [CommRing B] (y x z u : B) (v : Parts) : B :=
  ∑ a, ∑ k, v a k • (y ^ 2 ^ a.val * (x ^ (k.val % 256) * z ^ 3 ^ (k.val / 2560) * u ^ 2 ^ (k.val / 256 % 10)))
/-- The element of `RingSk` with the parts `v`. -/
def RingSk.element : Parts → RingSk :=
  partsValue RingSk.zeta5 (RingSk.ofOk RingOk.X) (RingSk.ofOk RingOk.zeta7) (RingSk.ofOk RingOk.zeta11)
/-- An automorphism of `RingSk`, named `(m, a, b, c)`: it sends X to `X^m`, ζ₅ to `ζ₅^(2^a)`, ζ₇ to `ζ₇^(3^b)` and ζ₁₁
to `ζ₁₁^(2^c)`. -/
abbrev Automorphism := ℕ × ℕ × ℕ × ℕ
/-- The image of the element with the parts `v` under the automorphism `m`. -/
def RingSk.image (m : Automorphism) : Parts → RingSk :=
  partsValue (RingSk.zeta5 ^ 2 ^ m.2.1) (RingSk.ofOk RingOk.X ^ m.1) (RingSk.ofOk RingOk.zeta7 ^ 3 ^ m.2.2.1)
    (RingSk.ofOk RingOk.zeta11 ^ 2 ^ m.2.2.2)
/-- `RingSk` modulo `M`. -/
abbrev RingSk.Mod (M : ℕ) := RingSk ⧸ Ideal.span {(M : RingSk)}
/-- The reduction modulo `M`. -/
def RingSk.reduce (M : ℕ) : RingSk →+* RingSk.Mod M := Ideal.Quotient.mk _

/-! ## Closeness modulo 1 -/
/-- The value `x`, read as a fraction of `Q`, equals `r` modulo 1. -/
def EqModOne (x : ZQ) (r : ℝ) : Prop := ZMod.toAddCircle x = (r : UnitAddCircle)
/-- The values `x`, read as fractions of `Q`, are `r` plus an error of Euclidean norm at most `cap`, modulo 1. -/
def Within {n : ℕ} (x : Fin n → ZQ) (r : Fin n → ℝ) (cap : ℝ) : Prop :=
  ∃ e : Fin n → ℝ, ∑ i, e i ^ 2 ≤ cap ^ 2 ∧ ∀ i, EqModOne (x i) (r i + e i)
/-- `RQ` is an algebra over the integers modulo `Q`. -/
instance instAlgebraZQRQ : Algebra ZQ RQ := ZMod.algebra' RQ (ringChar RQ) (ringChar.dvd (by
  rw [← map_natCast (Ideal.Quotient.mk _)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))
/-- The element of `RQ` with coefficients `c` modulo `Q`, as a linear map over `ZQ`. -/
def coefficientElement : Vec 60 ZQ →ₗ[ZQ] RQ := Fintype.linearCombination ZQ fun k => Ideal.Quotient.mk _ (RingOk.basis k)
/-- Junk on the coefficients of `X^16, X^32, …, X^240`, which the evaluator may leave in a phase. -/
def junk (J : Fin 15 → ℤ) : RQ := Ideal.Quotient.mk _ (∑ n, J n • RingOk.X ^ (16 * (n.val + 1)))
/-- The phase `y` holds the constant `r` within `cap`: it is a value `v` modulo `Q` that is `r` within `cap` modulo 1, plus
junk, plus an error `e` whose squared sizes at the 15,360 embeddings of `RingOk` into ℂ add up to at most `(B Q)²`, with
`Q` read as the real number `realQ`.

The bound is on the Euclidean norm over the embeddings, not over the coefficients of `e` on the basis. On this
basis the first norm lies between 16 and `16 √77` times the second (by hand, from the traces of the three roots;
not proved here). `Graupel.Model.Embeddings` proves the case of one coefficient, where the factor is `16 √60`, and
for `B = 2 ^ -118.55` shows an error of norm at most `B Q / 16` over the coefficients that fails the bound here. So
this bound implies the bound `B Q / 16` over the coefficients, while that one gives only `√77 B Q` here. -/
def HoldsConstant (y : RQ) (r cap B : ℝ) : Prop :=
  ∃ (v : ZQ) (J : Fin 15 → ℤ) (e : Coefficients), y = algebraMap ZQ RQ v + junk J + ringElement e ∧
    Within (fun _ : Fin 1 => v) (fun _ => r) cap ∧ ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 ≤ (B * realQ) ^ 2
end Graupel
