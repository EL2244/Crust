import Graupel.Reshare.Statement.ZeroRows
import Graupel.Reshare.Witness.Element
/-! # Graupel's resharing: witnesses and controls for the three zero rows

The examples have the threshold 2 and the honest parties 1, 2 and 4. The witnesses show that the premises can be met
and that false shares can pass. Each control leaves out one premise or one part of the test, or moves one constant. -/
open Graupel.Proof
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Function Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each)
open scoped ENNReal

/-- The bound at which halves must not be bad. -/
abbrev bound : ℕ := 2 ^ 92 + 2 ^ 22
/-- Q over its primes 2 r and 2 r + 1, a product of four primes. -/
def four (r : Fin 3) : ℕ := Q / (primes ⟨2 * r, by omega⟩ * primes ⟨2 * r + 1, by omega⟩)
/-- Half r is zero at all slots but those of the primes 2 r and 2 r + 1. -/
def split (r : Fin 3) : RQ := four r
/-- An element that is zero at all slots but those of the first prime. -/
def lone : RQ := (Q / primes 0 : ℕ) * first
/-- Errors at the largest norm, with one coefficient 42,200. -/
def errors (_ : Fin 3) : Coefficients := Pi.single 0 42200
/-- The honest parties of the examples. -/
def parties : Finset ℕ := {1, 2, 4}
/-- Shares on a line with the value `a` at 0. -/
def line (a : RQ) (i : ℕ) : RQ := a + i * first
/-- Blinds on lines with the value 2^84 at 0. -/
def blinds (i : ℕ) (l : Fin 40) : ZMod Q := 2 ^ 84 + i * (l.val + 1)
/-- The lists of the parties of `H` pass, and the shares of the three honest parties are not a sharing of `key`. -/
def Fooled (accept : ZMod Q → Prop) (H : Finset ℕ) (key : RQ) (c1 : Fin 3 → RQ) (e : Fin 3 → Coefficients) (F : ℕ → RQ)
    (b : ℕ → Fin 40 → ZMod Q) (rho : Fin 40 → Fin 46080 → ℤ) : Prop :=
  Tested accept 2 H (fun r => -c1 r * key + ringElement (e r)) c1 F b rho ∧ ¬ Shares 2 parties F key
/-- The test of the protocol on the value at 0. -/
abbrev ranged : ZMod Q → Prop := Under (2 ^ 85)
/-- True shares, but for party 4, whose share is off by `y`. -/
def off (key y : RQ) (i : ℕ) : RQ := line key i + if i = 4 then y else 0

/-- Halves with no unit among them and errors at the largest norm meet all premises, and true shares that differ from each
other pass all tests. -/
def ListsMet : Prop := Fits 2 parties split errors ∧ (∀ r, ¬ IsUnit (split r)) ∧ (∀ r, Bind.norm (errors r) = 42200) ∧
  (2 : ℝ≥0∞) ^ (-233.5 : ℝ) < 1 ∧ ∀ key, Shares 2 parties (line key) key ∧ line key 1 ≠ line key 2 ∧
    chance (vectors 46080) (Tested ranged 2 parties (fun r => -split r * key + ringElement (errors r)) split (line key) blinds) = 1
/-- More than half of all halves meet the premises. -/
def FitsOften : Prop := 1 / 2 < chance halves fun c1 => Fits 2 parties c1 errors
/-- Under all premises, a false value at 0 passes with chance at least 2^-320, and so does a share off the line. -/
def ListsReached : Prop := ∀ key, 2 ^ (-320 : ℝ) ≤ chance (vectors 46080) (Fooled ranged parties key split errors (line (key + lone)) blinds) ∧
  2 ^ (-320 : ℝ) ≤ chance (vectors 46080) (Fooled ranged parties key split errors (off key lone) blinds)
/-- Uniform halves fail the spread test with chance at least 2^-84, and halves that pass it may be bad. -/
def HalvesReached : Prop := 2 ^ (-84 : ℝ) ≤ chance halves (fun c1 => ¬ Spread c1) ∧
  0 < chance halves fun c1 => Spread c1 ∧ Bad bound c1
/-- An element with a value at each of its 960 places has products that are not zero. -/
def MissesMet : Prop := ∃ D, Low D ∧ (∀ k, k.val % 256 < 16 → D k = 1) ∧ ∀ n, ∃ u, u ≠ 0 ∧ RingOk.element u = RingOk.element D * RingOk.X ^ (16 * n)

/-- Control: with no test on the value at 0, shares of another key pass. -/
def NoRange : Prop := (∀ key, chance (vectors 46080) (Fooled (fun _ => True) parties key split errors (line (key + first)) blinds) = 1) ∧
  ¬ BindsAt fun _ => True
/-- Control: if the list of party 4 is not tested, its false share passes. -/
def PartyLeftOut : Prop := ∀ key, chance (vectors 46080) (Fooled ranged {1, 2} key split errors (off key first) blinds) = 1
/-- Control: halves that are not bad and not spread let shares of another key pass. -/
def NoSpread : Prop := let c1 := ![split 1, split 1, split 2]
  ¬ Spread c1 ∧ ¬ Bad bound c1 ∧ (lone ≠ 0 ∧ ∀ r, c1 r * lone = 0) ∧
  ∀ key, chance (vectors 46080) (Fooled ranged parties key c1 errors (line (key + lone)) blinds) = 1
/-- Control: some bad halves that are spread (all three equal to 1) let shares of another key pass. -/
def NoGood : Prop := let c1 : Fin 3 → RQ := fun _ => 1
  Spread c1 ∧ Bad bound c1 ∧ ∀ key, chance (vectors 46080) (Fooled ranged parties key c1 errors (line (key + first)) blinds) = 1
/-- Control: with some long errors, shares of another key pass. -/
def NoShort : Prop := let e (r : Fin 3) : Coefficients := errors r - Pi.single 0 (four r : ℤ)
  (∀ r, 42200 < Bind.norm (e r)) ∧ ∀ key, chance (vectors 46080) (Fooled ranged parties key split e (line (key + first)) blinds) = 1
/-- Control: if the three rows share one vector of 15,360 weights, shares of another key pass. -/
def SharedWeights : Prop := ∃ x, (∑ r, split r) * x = first ∧ ∀ key, chance (vectors 15360) (fun rho =>
  Fooled ranged parties key split errors (line (key + x)) blinds fun l k => rho l ⟨k % 15360, by omega⟩) = 1
/-- Control: if the lists weigh two of the three rows alone, shares of another key pass. -/
def RowLeftOut : Prop := ∀ key, chance (vectors 46080) (fun rho =>
  Fooled ranged parties key split errors (line (key + lone)) blinds fun l k => if k.val < 15360 then 0 else rho l k) = 1
/-- Control: blinds or shares that are chosen after the weights let shares of another key pass. -/
def Late : Prop := ∀ key, chance (vectors 46080) (fun rho => ∃ b, Fooled ranged parties key split errors (line (key + first)) b rho) = 1 ∧
  chance (vectors 46080) (fun rho => ∃ x, Fooled ranged parties key split errors (line (key + x)) blinds rho) = 1

/-- Control: with two rows, all spread halves are bad, and so are more than half of all pairs. No bound such as `Rare`
holds there. This does not show that false shares pass. -/
def TwoRows : Prop := let bad (c1 : Fin 2 → RQ) := ∃ y : RQ, (∀ r, Bind.Small bound (c1 r * y)) ∧ ∃ r, c1 r * y ≠ 0
  (∀ c1, (∀ i (φ : Slot i), ∃ r, φ (c1 r) ≠ 0) → bad c1) ∧ 1 / 2 < chance (each 2 fun _ => half) bad
/-- Control: at the bound 2^112, all spread halves are bad. -/
def LargerBound : Prop := ∀ c1, Spread c1 → Bad (2 ^ 112) c1
/-- Control: the weighted sum of the errors can exceed 2^30.9. -/
def SmallerInner : Prop := ∃ e rho : Fin 3 → Coefficients, (∀ r, Bind.norm (e r) ≤ 42200) ∧ (∀ r k, -128 ≤ rho r k ∧ rho r k < 128) ∧
  2 ^ (30.9 : ℝ) < |((∑ r, ∑ k, rho r k * e r k : ℤ) : ℝ)|
/-- Control: an element with a term at X^16 has a product with X^240 that reaches X^0. -/
def HighTerm : Prop := ∃ D u : Coefficients, (∀ k, 17 ≤ k.val % 256 → D k = 0) ∧ RingOk.element u = RingOk.element D * RingOk.X ^ (16 * 15) ∧ u 0 ≠ 0
/-- Control: the products with X^0 and with X^256 reach X^0. -/
def OtherPowers : Prop := ∀ n ∈ ({0, 16} : Finset ℕ), ∃ D u : Coefficients, Low D ∧ RingOk.element u = RingOk.element D * RingOk.X ^ (16 * n) ∧ u 0 ≠ 0
/-- All witnesses and controls of this file. -/
def Witnesses : Prop := (ListsMet ∧ FitsOften ∧ ListsReached ∧ HalvesReached ∧ MissesMet) ∧
  (NoRange ∧ PartyLeftOut ∧ NoSpread ∧ NoGood ∧ NoShort ∧ SharedWeights ∧ RowLeftOut ∧ Late) ∧
  TwoRows ∧ LargerBound ∧ SmallerInner ∧ HighTerm ∧ OtherPowers
end Graupel.Reshare.ZeroRows
