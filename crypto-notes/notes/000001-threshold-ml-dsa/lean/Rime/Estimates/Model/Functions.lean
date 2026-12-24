import Rime.Model.Functions
/-! # Suites 7 and 11: rows and functions

The functions that estimates of the share add to those of Rime.Model.Functions. Inside this namespace Row, Wrap,
encodeHigh and dec hide the definitions of the same names one level up: encodeHigh is cellOf of that module, and dec
is its openSum. A row has no side condition, so each claim ranges over the list of Model.Rows. -/
namespace Rime.Estimates
open Finset
open Common (q Fq Vec Pair part)

/-- A row of the masked form with the further integers of the specification: u1 and u2 are ve1 and ve2, the variances of a
pair's noise, outside and inside are the weights wout and win, and own holds vo1, vo2 and wown of a party's own
estimate. -/
structure Row extends Rime.Row where (u1 u2 outside inside : ℕ) (own : Option (ℕ × ℕ × ℕ))
instance : Coe Row Rime.Row := ⟨Row.toRow⟩

/-- One attempt's part of a padded commitment, a pad or a sum: ten bits a coefficient, whatever the number of signers. -/
abbrev Wrap (_ : ℕ) := Rime.Wrap 1
theorem bits_one : bits 1 = 10 := by decide
/-- The cell of each coefficient, one of 1,024. This is cellOf of Rime.Model.Functions. -/
def encodeHigh (w : Vec 6 Fq) : High := fun i => .ofNat _ (((w i).val + (w i).val / 2 ^ 10) / 2 ^ 13)
/-- The opened sum for t signers. This is openSum of Rime.Model.Functions. -/
def dec (t : ℕ) (x : Wrap t) : Vec 6 Fq := fun i => ((2 * (x i).val + t) * q / 2 ^ 11 : ℕ)

variable (ρ : Row)
/-- The variances of the noise in the estimate that party i computes with party j, if the row has one. At j = i it is the
party's own estimate. -/
def Row.noise (i j : Fin ρ.n) : Option (ℕ × ℕ) :=
  if j = i then ρ.own.map fun o => (o.1, o.2.1) else if ρ.u1 = 0 ∧ ρ.u2 = 0 then none else some (ρ.u1, ρ.u2)
/-- The weight of that estimate for the signer set S, in units of 2^-16. -/
def Row.weight (i j : Fin ρ.n) (S : Finset (Fin ρ.n)) : ℕ :=
  if j = i then ρ.own.elim 0 (·.2.2) else if j ∈ S then ρ.inside else ρ.outside
/-- The noise of an estimate, drawn by the Gaussian sampler from the blocks X. It is none if the draw fails. -/
def noiseOf (v : ℕ × ℕ) (X : Strings) : Option Pair := gaussianSample (v.1, 1) (v.2, 1) X
/-- The weighted sum of the estimates h of party i, shifted right by 16 bits. A signer subtracts it from its share. -/
def Row.guess (i : Fin ρ.n) (S : Finset (Fin ρ.n)) (h : Fin ρ.n → Pair) : Pair :=
  let g : Pair := ∑ j, ρ.weight i j S • h j
  (fun p => g.1 p / 2 ^ 16, fun p => g.2 p / 2 ^ 16)
/-- The variances of the estimates that hold the piece of one set of T - 1 parties under noise that this set does not
know: one for each pair of parties outside the set, then one for each such party if the row has own estimates. -/
def Row.family : List (ℕ × ℕ) :=
  (if ρ.u1 = 0 ∧ ρ.u2 = 0 then [] else .replicate ((ρ.n - ρ.t + 1).choose 2) (ρ.u1, ρ.u2)) ++
    ρ.own.elim [] fun o => .replicate (ρ.n - ρ.t + 1) (o.1, o.2.1)
end Rime.Estimates
