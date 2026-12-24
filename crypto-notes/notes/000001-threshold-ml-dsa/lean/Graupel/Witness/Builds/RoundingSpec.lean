import Graupel.Witness.CorrectSpec
/-! # Graupel: builds that round in other ways meet the premise

The premise on the evaluator asks that each party's encryptions of v and of 1 - b hold the right values, and it compares
each party's product with the specification's. The proof in proofs/graupel.md compares it with the true product, the lock secret times
the phase of the input. The first claim leads from the circuit and that form to the premise. The second gives a build
that takes other digits and another rounding in the products, and the third joins both. In the last
three claims builds differ in their encryptions of v. In the last stage of the circuit, on common wires, other roundings
arise at near ties alone, and no example is shown. The divisions that form u and the heads may round in any way that the
block's bounds cover (shown for u, and read from the steps for the heads). All norms are Euclidean, over the coefficients, as a fraction of Q. -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Common

/-- At each party, the encryptions of v and of 1 - b are those of some run of the circuit. The runs may differ. -/
def EachRuns (E : Evaluator) : Prop :=
  ∀ i, ({ E with ctValue := E.valueAt i, ctReject := E.rejectAt i } : Evaluator).RunsCircuit
/-- On the key κ, the phase of each party's product lies within cap of the true product, for each ciphertext. -/
def Multiplies (E : Evaluator) (cap : ℝ) (κ : Keys) : Prop := ∀ i j ct,
  Within (coefficients (phase κ.ok (E.switch i κ.table j ct) - ringElement (lockInRows (κ.g j)) * phase κ.ok ct)) 0 cap
/-- An evaluator whose builds run the circuit, with products within 2 ^ (-108) of the true ones on all keys but a set of chance δ,
meets the premise. The proof in proofs/graupel.md asks for 2 ^ (-110.09). The term 2 ^ (-1248) covers long errors in the lock's rows. -/
def Near : Prop := ∀ (E : Evaluator) (δ : ℝ), EachRuns E → 0 ≤ δ →
  keyGenDist.toOuterMeasure {κ | ¬ Multiplies E (2 ^ (-108 : ℝ)) κ} ≤ .ofReal δ →
  E.Correct (2 ^ (-130.91 : ℝ) + 2 ^ (-1248 : ℝ) + δ)

/-- Digit g of a half, read from 0 upward, where the specification centres it. -/
def plainDigit (c : Vec 60 ZQ) (g : ℕ) : Coefficients := fun i => ((c i).val % (digitPrimes g).prod : ℕ)
/-- The division by the special product, rounded down, where the specification rounds to the nearest integer. -/
def floorSpecial (y : LockRing) : Vec 60 ZQ := fun i => (LockRing.centred y i / lockSpecial : ℤ)
/-- gswGather on these digits. -/
def plainGather (side : Fin 20 → LockRing) (k : Fin 5) (ct : CiphertextCoefficients) : LockRing :=
  ∑ j : Fin 4, LockRing.element (plainDigit (if j.val / 2 = 0 then ct.1 else ct.2) (j % 2)) * side ⟨4 * k + j, by omega⟩
/-- The product with a lock secret, with these digits and this division. -/
def roughProduct (T : Table) (k : Fin 5) (ct : Ciphertext) : Ciphertext :=
  let half (side : rowsOk.R) := coefficients.symm (floorSpecial (plainGather side.2.2.2 k (coefficients ct.1, coefficients ct.2)))
  (half T.bodiesOk, half T.halvesOk)
/-- E, where the parties of D form this product and all others that of the specification. -/
def rough (E : Evaluator) (D : Set Party) : Evaluator :=
  { E with switch := fun i => if i ∈ D then roughProduct else Table.timesLockSecret }
/-- Both products lie within 2 ^ (-109) of the true one, on all keys but a set of chance 2 ^ (-1248). -/
def Rough : Prop := ∀ E D, keyGenDist.toOuterMeasure {κ | ¬ Multiplies (rough E D) (2 ^ (-109 : ℝ)) κ} ≤ .ofReal (2 ^ (-1248 : ℝ))
/-- So an evaluator whose builds run the circuit meets the premise, whichever parties take the other product. -/
def Mixed : Prop := ∀ (E : Evaluator) D, EachRuns E → (rough E D).Correct (2 ^ (-130.9 : ℝ))
/-- The two products differ in the half c1 for some table and ciphertext, which the proof makes up. -/
def Other : Prop := ∃ T k ct, (roughProduct T k ct).2 ≠ (T.timesLockSecret k ct).2
/-- Control: the circuit alone does not give the premise. Some evaluator runs it, passes a block on each table, and is
wrong on each key, since its products are far from the specification's. -/
def Far : Prop := ∃ E : Evaluator, EachRuns E ∧ E.Passes ∧ ∀ κ, ¬ E.Right κ
/-- E, where party 1 leaves other junk in its encryptions of v and of 1 - b. -/
def junked (E : Evaluator) : Evaluator := let extra (i : Party) : Ciphertext := if i = 1 then (junk (Pi.single 0 1), 0) else 0
  { E with valueAt := fun i T b k c => E.valueAt i T b k c + extra i, rejectAt := fun i T b k g => E.rejectAt i T b k g + extra i }
/-- This change keeps an evaluator correct, at the same ε, and parties 0 and 1 then differ on each input. It moves the half
c0 alone, where the hash on the pads of v has nothing to guard. -/
def Junked : Prop := ∀ (E : Evaluator) ε, E.Alike → E.Correct ε → (junked E).Correct ε ∧
  ∀ T b k c, (junked E).valueAt 0 T b k c ≠ (junked E).valueAt 1 T b k c
/-- Some evaluator, which is no program, passes all blocks and meets the premise, and its builds differ by 1 in the halves c1. -/
def Halves : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Correct (2 ^ (-990 : ℝ)) ∧
  (∀ T b k c, (E.valueAt 1 T b k c).2 = (E.valueAt 0 T b k c).2 + 1) ∧ ∀ T b k g, (E.rejectAt 1 T b k g).2 = (E.rejectAt 0 T b k g).2 + 1
/-- Two builds can each run the circuit and differ on a block that passes. For some evaluator inside the premise, which is
no program, the phases of their encryptions of v for one attempt and one good challenge lie 2 ^ 51 to 2 ^ 53 apart at X ^ 0, on all keys but a set of chance
2 ^ (-130.91). In the proof the two runs differ in the division that forms u. -/
def TwoRuns : Prop := ∃ E : Evaluator, EachRuns E ∧ E.Correct (2 ^ (-130.9 : ℝ)) ∧ ∃ α c, GoodChallenge c ∧
  (∀ T, E.passes (E.eval T α)) ∧ let at' (κ : Keys) i := phase κ.ok (E.valueAt i κ.table (E.eval κ.table α) 0 c)
  keyGenDist.toOuterMeasure {κ | ¬ ∃ z : ℤ, 2 ^ 51 ≤ |z| ∧ |z| ≤ 2 ^ 53 ∧ coefficients (at' κ 1 - at' κ 0) 0 = z} ≤
    .ofReal (2 ^ (-130.91 : ℝ))
def Rounding : Prop := Near ∧ Rough ∧ Mixed ∧ Other ∧ Far ∧ Junked ∧ Halves
end Graupel.Builds
